"""A small build engine with receipts and a gate that cannot be skipped.

A point is a named piece of work with a check.  When the check passes, the
point is shut and a receipt is kept.  A point may be moved only when every
point it stands on is shut for the current editions.  Every attempt is
charged to the level of the point, a refused attempt too.

Standard library only.
"""

import ast
import copy
import hashlib
from collections import namedtuple

DOOR_NAMES = {1: "wraps", 2: "fresh editions", 3: "comes down", 4: "by value"}

# name      the point
# stood_on  tuple of (name, edition), one for each thing the point stands on
# value     what the check produced
# price     what the attempt cost
# digest    sha256 over the four fields before it
Receipt = namedtuple("Receipt", "name stood_on value price digest")

# open: names of the points that are not shut.  reason: plain text.
Refused = namedtuple("Refused", "name open reason")

# value: what the check returned next to ok=False.
Failed = namedtuple("Failed", "name value")


def _handed_out(receipt):
    """A copy of a receipt for whoever asked.  The engine's own receipt is never handed out, so nothing outside the
    engine can change what it holds."""
    return Receipt(receipt.name, copy.deepcopy(receipt.stood_on), copy.deepcopy(receipt.value), receipt.price, receipt.digest)


class Unsettled(Exception):
    """What was asked for is not shut for the current editions."""

    def __init__(self, name, open_names, result=None):
        self.name = name
        self.open = list(open_names)
        self.result = result  # the Refused or Failed that stopped a settle
        text = "%s is not settled; not shut: %s" % (name, ", ".join(self.open))
        Exception.__init__(self, text)


def _is_array(thing):
    return hasattr(thing, "tobytes") and hasattr(thing, "shape")


def _holds_an_array(thing):
    if _is_array(thing):
        return True
    if isinstance(thing, (tuple, list)):
        return any(_holds_an_array(x) for x in thing)
    if isinstance(thing, dict):
        return any(_holds_an_array(x) for x in thing.values())
    return False


def _feed(h, thing):
    if _is_array(thing):
        h.update(("array %s %s " % (getattr(thing, "dtype", ""), thing.shape)).encode("utf-8")); h.update(thing.tobytes())
    elif isinstance(thing, (tuple, list)):
        h.update(("%s of %d " % (type(thing).__name__, len(thing))).encode("utf-8"))
        for x in thing:
            _feed(h, x)
    elif isinstance(thing, dict):
        h.update(("dict of %d " % len(thing)).encode("utf-8"))
        for k in sorted(thing, key=repr):
            h.update(repr(k).encode("utf-8")); _feed(h, thing[k])
    else:
        h.update(("plain %d " % len(repr(thing))).encode("utf-8")); h.update(repr(thing).encode("utf-8"))


def digest_of(thing):
    """sha256 of a value.

    A value with no array in it: of its repr (which must be stable and complete). A value that is, or holds, an
    array: piece by piece, with every array taken by its exact bytes, because the repr of an array rounds and may
    leave numbers out.
    """
    if not _holds_an_array(thing):
        return hashlib.sha256(repr(thing).encode("utf-8")).hexdigest()
    h = hashlib.sha256()
    _feed(h, thing)
    return h.hexdigest()


class _Point(object):
    def __init__(self, name, level, stands_on, check, door, price, budget, modulus, under, bucket=None):
        self.name = name
        self.level = level
        self.stands_on = tuple(stands_on)
        self.check = check
        self.door = door
        self.price = price
        self.budget = budget
        self.modulus = modulus
        self.under = frozenset(under)  # every input and point underneath
        self.bucket = bucket           # if set: inputs are seen by their bucket's edition, not their content
        self.kept = {}                 # tuple of (name, edition) -> Receipt
        self.writes_under = 0          # writes underneath since the point was made
        self.runs = 0                  # times the check has run


class Engine(object):
    def __init__(self, trust_claims=False):
        self.trust_claims = trust_claims  # True: a move's claim to keep a bucket is believed with no guard
        self._buckets = {}   # (input name, bucket name) -> edition; goes up when a move does not keep the bucket
        self._inputs = {}    # name -> [value, number of writes, digest of value]
        self._points = {}    # name -> _Point
        self._receipts = []  # every receipt ever issued, oldest first; append only
        self._bill = {}      # level -> counts
        self.log = []        # (event, name, detail), oldest first

    # ---- building the tower

    def _new_name(self, name):
        if name in self._inputs or name in self._points:
            raise ValueError("the name %r is already used" % (name,))

    def input(self, name, value):
        """Make an input with its first value."""
        self._new_name(name)
        self._inputs[name] = [copy.deepcopy(value), 0, None]   # the content digest is worked out when first asked for

    def move(self, name, value, keeps=None):
        """Give an input a value by a move that claims to keep some buckets.

        keeps maps a bucket name to a guard, a function (old value, new value) -> bool that checks the claim for
        this move, or to None for a bare claim.  A bucket's edition stays where it is only if the move claims it and
        the guard passes (a bare claim counts only when the engine was made with trust_claims=True).  Every other
        bucket of this input gets a new edition.  Points keyed by content see the new content as always.
        """
        keeps = keeps or {}
        old = self._inputs[name][0]
        kept = set()
        for bucket, guard in keeps.items():
            if (guard is None and self.trust_claims) or (guard is not None and guard(old, value)):
                kept.add(bucket)
        self.write(name, value, _kept=kept)
        return kept

    def write(self, name, value, _kept=()):
        """Give an input a value.  Every write makes a new edition (of the content, and of every bucket not kept)."""
        for point in self._points.values():
            if point.bucket and name in point.stands_on and point.bucket not in _kept:
                self._buckets[(name, point.bucket)] = self._buckets.get((name, point.bucket), 0) + 1
        entry = self._inputs[name]
        entry[0] = copy.deepcopy(value)
        entry[1] += 1
        entry[2] = None
        for point in self._points.values():
            if name in point.under:
                point.writes_under += 1
                if point.door == 3:
                    # The one slot is emptied.  The receipt itself stays in
                    # the list of all receipts.
                    point.kept = {}
        self.log.append(("write", name, entry[2]))

    def point(self, name, level, stands_on=(), *, check, door=4, price=1,
              budget=None, modulus=None, allow_wrong_answers=False, bucket=None):
        """Declare a point.  Everything after stands_on must be passed by name."""
        self._new_name(name)
        if not isinstance(level, int) or level < 0:
            raise ValueError("level must be an integer >= 0")
        if not callable(check):
            raise ValueError("check must be a function")
        if not isinstance(price, int) or price < 1:
            raise ValueError("price must be an integer >= 1")
        if door not in DOOR_NAMES:
            raise ValueError("door must be 1, 2, 3 or 4")
        if door == 1 and allow_wrong_answers is not True:
            raise ValueError("door 1 (wraps) can give wrong answers; it is "
                             "refused unless allow_wrong_answers=True")
        if (door == 1) != (modulus is not None):
            raise ValueError("modulus goes with door 1 and only with door 1")
        if (door == 2) != (budget is not None):
            raise ValueError("budget goes with door 2 and only with door 2")
        for number in (modulus, budget):
            if number is not None and (not isinstance(number, int) or number < 1):
                raise ValueError("modulus and budget must be integers >= 1")
        stands_on = list(stands_on)
        if len(set(stands_on)) != len(stands_on):
            raise ValueError("stands_on names something twice")
        under = set()
        for thing in stands_on:
            if thing in self._points:
                lower = self._points[thing]
                if lower.level >= level:
                    raise ValueError("%r is not at a lower level than %r" % (thing, name))
                under |= lower.under
            elif thing not in self._inputs:
                raise ValueError("%r is not an input or a point" % (thing,))
            under.add(thing)
        if bucket is not None and door != 4:
            raise ValueError("a bucket goes with the default door only")
        self._points[name] = _Point(name, level, stands_on, check, door, price,
                                    budget, modulus, under, bucket)
        self._bill.setdefault(level, {"attempts": 0, "raises": 0, "refusals": 0,
                                      "fails": 0, "charged": 0})

    # ---- editions and what is current

    def _spent(self, point):
        return point.door == 2 and point.writes_under >= point.budget

    def _edition(self, point, thing, memo):
        """Edition of one thing the point stands on, as that point's door sees it."""
        if thing in self._inputs:
            value, writes, value_digest = self._inputs[thing]
            if point.bucket:
                return ("bucket", point.bucket, self._buckets.get((thing, point.bucket), 0))
            if point.door == 4:
                if value_digest is None:
                    value_digest = self._inputs[thing][2] = digest_of(value)
                return value_digest
            if point.door == 1:
                return writes % point.modulus
            return writes
        receipt = self._current(self._points[thing], memo)
        return None if receipt is None else receipt.digest

    def _key(self, point, memo):
        """Tuple of (name, edition) for what the point stands on, or None."""
        key = []
        for thing in point.stands_on:
            edition = self._edition(point, thing, memo)
            if edition is None:
                return None
            key.append((thing, edition))
        return tuple(key)

    def _kept_under(self, point, key):
        """Where a receipt for this key is kept in point.kept.

        Door 3 does not compare editions of inputs: a write empties its slot
        instead.  So its slot is found by the points in the key alone.
        """
        if point.door == 3:
            return tuple(pair for pair in key if pair[0] in self._points)
        return key

    def _current(self, point, memo=None):
        """The receipt if the point is shut for the current editions, else None."""
        memo = {} if memo is None else memo
        if point.name not in memo:
            key = None if self._spent(point) else self._key(point, memo)
            memo[point.name] = None if key is None else point.kept.get(self._kept_under(point, key))
        return memo[point.name]

    def _open_under(self, point, memo=None):
        """Names of the points underneath that are not shut, lowest level first."""
        memo = {} if memo is None else memo
        lower = [self._points[n] for n in point.under if n in self._points]
        lower.sort(key=lambda p: (p.level, p.name))
        return [p.name for p in lower if self._current(p, memo) is None]

    # ---- moving points

    def attempt(self, name):
        """One move of one point.  Never moves another point.  Always charged."""
        point = self._points[name]
        row = self._bill[point.level]
        row["attempts"] += 1
        row["charged"] += point.price
        memo = {}
        refused = None
        if self._spent(point):
            refused = Refused(name, [name], "the budget of editions is spent")
        else:
            open_names = self._open_under(point, memo)
            if open_names:
                refused = Refused(name, open_names, "not shut underneath")
        if refused is not None:
            row["refusals"] += 1
            self.log.append(("refused", name, refused.reason))
            return refused
        key = self._key(point, memo)
        place = self._kept_under(point, key)
        if place in point.kept:
            self.log.append(("already shut", name, point.kept[place].digest))
            return _handed_out(point.kept[place])
        values = []
        for thing in point.stands_on:
            if thing in self._inputs:
                values.append(copy.deepcopy(self._inputs[thing][0]))
            else:
                values.append(copy.deepcopy(memo[thing].value))
        point.runs += 1
        ok, value = point.check(*values)
        if not ok:
            row["fails"] += 1
            self.log.append(("failed", name, repr(value)))
            return Failed(name, value)
        value = copy.deepcopy(value)
        receipt = Receipt(name, key, value, point.price,
                          digest_of((name, key, value, point.price)))
        if point.door == 3:
            point.kept = {}  # one slot
        point.kept[place] = receipt
        self._receipts.append(receipt)
        row["raises"] += 1
        self.log.append(("shut", name, receipt.digest))
        return _handed_out(receipt)

    def settle(self, name):
        """Shut what is underneath, lowest level first, then the point itself.

        A point already shut for the current editions is left alone and is
        not charged.  Raises Unsettled if an attempt is refused or fails.
        """
        top = self._points[name]
        order = [self._points[n] for n in top.under if n in self._points]
        order.sort(key=lambda p: (p.level, p.name))
        for point in order + [top]:
            if self._current(point) is None:
                result = self.attempt(point.name)
                if not isinstance(result, Receipt):
                    raise Unsettled(name, self._open_under(top) + [name], result)
        receipt = self._current(top)
        return None if receipt is None else _handed_out(receipt)

    # ---- asking

    def claim(self, name):
        """The receipt of a point that is shut for the current editions.

        Raises Unsettled, naming every point that is not shut, otherwise.
        """
        point = self._points[name]
        memo = {}
        receipt = self._current(point, memo)
        if receipt is None:
            raise Unsettled(name, self._open_under(point, memo) + [name])
        return _handed_out(receipt)

    def report(self):
        """List of (name, level, status) for every point, lowest level first."""
        memo = {}
        rows = []
        for point in sorted(self._points.values(), key=lambda p: (p.level, p.name)):
            if self._spent(point):
                status = "SPENT"
            elif self._current(point, memo) is not None:
                status = "SHUT"
            elif point.kept:
                status = "STALE"
            else:
                status = "OPEN"
            rows.append((point.name, point.level, status))
        return rows

    def all_shut(self):
        """True only when every point is shut for the current editions."""
        return all(status == "SHUT" for name, level, status in self.report())

    def bill(self):
        """Copy of the counts: level -> attempts, raises, refusals, fails, charged."""
        return dict((level, dict(row)) for level, row in self._bill.items())

    def total_charged(self):
        return sum(row["charged"] for row in self._bill.values())

    def receipts(self):
        """Every receipt ever issued, oldest first."""
        return tuple(_handed_out(r) for r in self._receipts)

    def runs(self, name):
        """How many times the check of a point has run."""
        return self._points[name].runs

    def report_text(self):
        lines = ["level  status  point"]
        for name, level, status in self.report():
            lines.append("%5d  %-6s  %s" % (level, status, name))
        return "\n".join(lines)

    def bill_text(self):
        lines = ["level  attempts  raises  refusals  fails  charged"]
        for level in sorted(self._bill):
            row = self._bill[level]
            lines.append("%5d  %8d  %6d  %8d  %5d  %7d" % (
                level, row["attempts"], row["raises"], row["refusals"],
                row["fails"], row["charged"]))
        lines.append("total charged: %d" % self.total_charged())
        return "\n".join(lines)

    # ---- keeping receipts between runs (door 4 "by value" points only)

    def save(self, path):
        """Write the kept receipts of the by-value points to a text file.

        One receipt per line, as a Python literal.  Values must be plain
        (text, numbers, tuples, lists, dicts, True/False/None).
        """
        lines = []
        for point in sorted(self._points.values(), key=lambda p: p.name):
            if point.door == 4 and not point.bucket:   # bucket editions live in this run only
                for key in sorted(point.kept):
                    r = point.kept[key]
                    lines.append(repr((r.name, r.stood_on, r.value, r.price, r.digest)))
        with open(path, "w", encoding="utf-8") as out:
            out.write("".join(line + "\n" for line in lines))
        return len(lines)

    def load(self, path):
        """Take back receipts written by save.  Returns (taken, dropped).

        A receipt is taken only if its point is declared here with door 4,
        stands on the same names in the same order at the same price, and
        the digest in the file is the digest of the rest of the line.
        Taking a receipt runs no check and is not charged.  It does not make
        a point shut: a point is shut only if a kept receipt is for the
        current editions, exactly as before.
        """
        taken = dropped = 0
        with open(path, encoding="utf-8") as lines:
            for line in lines:
                if not line.strip():
                    continue
                try:
                    name, stood_on, value, price, digest = ast.literal_eval(line)
                    point = self._points.get(name)
                    good = (point is not None and point.door == 4 and not point.bucket
                            and tuple(n for n, _ in stood_on) == point.stands_on
                            and price == point.price
                            and digest_of((name, stood_on, value, price)) == digest)
                except (ValueError, SyntaxError, TypeError):
                    good = False
                if not good:
                    dropped += 1
                    continue
                if stood_on not in point.kept:
                    receipt = Receipt(name, stood_on, value, price, digest)
                    point.kept[stood_on] = receipt
                    self._receipts.append(receipt)
                taken += 1
        self.log.append(("load", path, "%d taken, %d dropped" % (taken, dropped)))
        return taken, dropped
