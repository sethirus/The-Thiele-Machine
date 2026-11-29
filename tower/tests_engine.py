"""Tests for engine.py.  T1 to T11 are the acceptance tests of the six rules."""

import random
import unittest

from engine import digest_of, Engine, Receipt, Refused, Failed, Unsettled

CASES = 300  # random cases in each random test


class Tower(object):
    """A random tower, with the test's own copy of it to recompute from scratch."""

    def __init__(self, rng, doors=(4,), always_pass=False):
        self.rng = rng
        self.always_pass = always_pass
        self.engine = Engine()
        self.inputs = {}          # input name -> current value (the test's copy)
        self.spec = {}            # point name -> (stands_on, multiplier)
        self.passed = {}          # point name -> input values at which its check passed
        self.before_check = None  # optional function called at the start of each check
        for i in range(rng.randint(1, 4)):
            self.inputs["in%d" % i] = rng.randint(0, 9)
            self.engine.input("in%d" % i, self.inputs["in%d" % i])
        below, previous = sorted(self.inputs), []
        for level in range(rng.randint(2, 5)):
            made = []
            for j in range(rng.randint(1, 3)):
                name = "p%d_%d" % (level, j)
                stands_on = rng.sample(below, rng.randint(1, min(3, len(below))))
                if previous and not set(stands_on) & set(previous):
                    stands_on.append(rng.choice(previous))
                door = rng.choice(doors)
                budget = rng.choice([2, 6, 1000]) if door == 2 else None
                self.spec[name] = (stands_on, rng.randint(1, 9))
                self.passed[name] = set()
                self.engine.point(name, level, stands_on, check=self.make_check(name),
                                  door=door, budget=budget)
                made.append(name)
            below, previous = below + made, made
        self.points = sorted(self.spec)

    def rule(self, name, values):
        total = sum(values) * self.spec[name][1] + 1
        return (self.always_pass or total % 11 != 0, total % 97)

    def make_check(self, name):
        def check(*values):
            if self.before_check:
                self.before_check(name, values)
            ok, value = self.rule(name, values)
            if ok:
                self.passed[name].add(self.snapshot(name))
            return (ok, value)
        return check

    def under(self, name):
        """Every input and point underneath, found from the test's own copy."""
        found = set()
        for lower in self.spec.get(name, ((), 0))[0]:
            found |= set([lower]) | self.under(lower)
        return found

    def snapshot(self, name):
        """Current values of the inputs underneath a point."""
        return tuple((n, self.inputs[n]) for n in sorted(self.under(name)) if n in self.inputs)

    def from_scratch(self, name):
        """Value recomputed from the inputs alone; None if a check underneath fails."""
        if name in self.inputs:
            return self.inputs[name]
        values = [self.from_scratch(lower) for lower in self.spec[name][0]]
        if None in values:
            return None
        ok, value = self.rule(name, values)
        return value if ok else None

    def write(self, name=None, value=None):
        name = name or self.rng.choice(sorted(self.inputs))
        self.inputs[name] = self.rng.randint(0, 3) if value is None else value
        self.engine.write(name, self.inputs[name])


def chain(k, price=1):
    """k+1 levels, one point per level, each standing on the one below."""
    engine = Engine()
    engine.input("x", 1)
    below = "x"
    for level in range(k + 1):
        engine.point("c%d" % level, level, [below], check=lambda v: (True, v + 1), price=price)
        below = "c%d" % level
    return engine, below


def passes(value):
    return (True, value)


def claim_or_none(engine, name):
    try:
        return engine.claim(name)
    except Unsettled:
        return None


class EngineTests(unittest.TestCase):

    def test_T01_gate(self):
        rng = random.Random(1)
        upper_runs = refusals = 0
        for case in range(CASES):
            tower = Tower(rng, doors=(2, 3, 4))
            engine, moving = tower.engine, []

            def before_check(name, values):
                self.assertEqual(moving, [name])  # an attempt moves only its own point
                for lower, value in zip(tower.spec[name][0], values):
                    if lower in tower.spec:  # the lower point passed its check at these inputs
                        self.assertIn(tower.snapshot(lower), tower.passed[lower])
                    self.assertEqual(value, tower.from_scratch(lower))
            tower.before_check = before_check
            for step in range(60):
                if rng.random() < 0.1:
                    tower.write()
                    continue
                name = rng.choice(tower.points)
                moving[:] = [name]
                level = int(name[1])
                before = (engine.receipts(), engine.report(), engine.runs(name))
                charged = engine.bill()[level]["charged"]
                result = engine.attempt(name)
                self.assertEqual(engine.bill()[level]["charged"], charged + 1)
                if isinstance(result, Refused):  # T5 again, at random
                    refusals += 1
                    self.assertEqual((engine.receipts(), engine.report(), engine.runs(name)), before)
            upper_runs += sum(engine.runs(n) for n in tower.points if n[1] != "0")
        self.assertGreater(upper_runs, CASES)  # the gate was passed often
        self.assertGreater(refusals, CASES)    # and it refused often

    def test_T02_a_point_stays_shut(self):
        rng = random.Random(2)
        for case in range(CASES):
            tower = Tower(rng, doors=(2, 3, 4))
            engine = tower.engine
            for name in tower.points:
                if rng.random() < 0.7:
                    engine.attempt(name)
            kept, text = engine.receipts(), repr(engine.receipts())
            shut = dict((name, claim_or_none(engine, name)) for name in tower.points)
            for step in range(30):
                name = rng.choice(tower.points)
                if rng.random() < 0.6:
                    engine.attempt(name)
                else:
                    claim_or_none(engine, name)
                now = engine.receipts()[:len(kept)]
                self.assertTrue(all(a == b for a, b in zip(now, kept)) and len(now) == len(kept))
                for name in tower.points:  # what was shut is shut with the same receipt
                    if shut[name] is not None:
                        self.assertEqual(engine.claim(name), shut[name])
            self.assertEqual(repr(engine.receipts()[:len(kept)]), text)

    def test_T03_exactly_what_stood_on_it(self):
        rng = random.Random(3)
        for case in range(CASES):
            tower = Tower(rng, always_pass=True)
            engine = tower.engine
            for name in tower.points:
                engine.settle(name)
            self.assertTrue(engine.all_shut())
            before = dict((name, engine.claim(name)) for name in tower.points)
            written = rng.choice(sorted(tower.inputs))
            tower.write(written, tower.inputs[written] + 10)  # a value not seen before
            above = set(n for n in tower.points if written in tower.under(n))
            status = dict((name, s) for name, level, s in engine.report())
            self.assertEqual(set(n for n in status if status[n] == "STALE"), above)
            for name in set(tower.points) - above:
                self.assertEqual(status[name], "SHUT")
                self.assertEqual(engine.claim(name), before[name])
            runs = dict((name, engine.runs(name)) for name in tower.points)
            top = tower.points[-1]  # a point at the highest level
            engine.settle(top)
            for name in tower.points:
                again = name in above and name in tower.under(top) | set([top])
                self.assertEqual(engine.runs(name), runs[name] + (1 if again else 0))
                if name not in above:
                    self.assertEqual(engine.claim(name), before[name])

    def test_T04_the_bill(self):
        for k in range(8):
            engine, top = chain(k)
            engine.settle(top)
            bill = engine.bill()
            self.assertEqual(sorted(bill), list(range(k + 1)))
            self.assertTrue(all(bill[level]["raises"] == 1 for level in bill))
            self.assertEqual(engine.total_charged(), k + 1)
            self.assertIn("total charged: %d" % (k + 1), engine.bill_text())
            engine, top = chain(k, price=2)  # dearer points and one move made too early
            engine.attempt(top)
            engine.settle(top)
            self.assertTrue(all(row["raises"] >= 1 for row in engine.bill().values()))
            self.assertGreaterEqual(engine.total_charged(), k + 1)

    def test_T05_refused_and_charged(self):
        engine, ran = Engine(), []
        engine.input("x", 1)
        engine.point("low", 0, ["x"], check=passes)
        engine.point("high", 1, ["low"], check=lambda v: (ran.append(v), (True, v))[1], price=3)
        before = (engine.report(), engine.receipts(), engine.bill()[0])
        result = engine.attempt("high")
        self.assertEqual(result, Refused("high", ["low"], "not shut underneath"))
        self.assertEqual((engine.report(), engine.receipts(), engine.bill()[0]), before)
        self.assertEqual(ran, [])
        self.assertEqual(engine.bill()[1], {"attempts": 1, "raises": 0, "refusals": 1,
                                            "fails": 0, "charged": 3})
        self.assertEqual(engine.log[-1][:2], ("refused", "high"))

    def test_T06_no_stale_answers(self):
        for doors in [(2,), (3,), (4,), (2, 3, 4)]:
            rng = random.Random(60 + sum(doors))
            claims = 0
            for case in range(CASES):
                tower = Tower(rng, doors=doors)
                engine = tower.engine
                for step in range(30):
                    if rng.random() < 0.4:
                        tower.write()
                    else:
                        name = rng.choice(tower.points)
                        try:
                            self.assertEqual(engine.settle(name).value, tower.from_scratch(name))
                        except Unsettled:
                            spent = "SPENT" in [s for n, level, s in engine.report()]
                            self.assertTrue(spent or tower.from_scratch(name) is None)
                    for name in tower.points:
                        receipt = claim_or_none(engine, name)
                        if receipt is not None:
                            claims += 1
                            self.assertEqual(receipt.value, tower.from_scratch(name))
            self.assertGreater(claims, CASES)

    def test_T06_door_1_gives_a_wrong_answer(self):
        engine = Engine()
        engine.input("x", "A")
        engine.point("p", 0, ["x"], check=passes, door=1, modulus=2, allow_wrong_answers=True)
        self.assertEqual(engine.attempt("p").value, "A")  # move 1: check value A, counter 0
        engine.write("x", "B")                            # move 2: counter 1
        engine.write("x", "C")                            # move 3: counter 2 wraps to 0
        self.assertEqual(engine.claim("p").value, "A")    # move 4: the claim answers A
        fresh = Engine()                                  # from scratch the answer is C
        fresh.input("x", "C")
        fresh.point("p", 0, ["x"], check=passes)
        self.assertEqual(fresh.settle("p").value, "C")

    def test_T07_door_1_is_refused_by_default(self):
        engine = Engine()
        engine.input("x", 0)
        self.assertRaises(ValueError, engine.point, "p", 0, ["x"], check=passes, door=1, modulus=2)
        self.assertRaises(ValueError, engine.point, "p", 0, ["x"], check=passes, door=1,
                          modulus=2, allow_wrong_answers=1)
        self.assertRaises(TypeError, engine.point, "p", 0, ["x"], passes, 1, 1, None, 2, True)
        self.assertEqual(engine.report(), [])
        engine.point("p", 1, ["x"], check=passes, door=1, modulus=2, allow_wrong_answers=True)
        for args, extra in [(("p", 2, ["x"]), {}),            # other things refused: name used twice
                            (("q", 1, ["p"]), {}),            # not a lower level
                            (("q", 2, ["nothing"]), {}),      # unknown name
                            (("q", 2, ["x"]), {"door": 2}),   # door 2 without a budget
                            (("q", 2, ["x"]), {"price": 0})]:  # price under 1
            self.assertRaises(ValueError, engine.point, *args, check=passes, **extra)
        self.assertEqual(engine.report(), [("p", 1, "OPEN")])

    def test_T08_door_4_reuses(self):
        engine = Engine()
        engine.input("x", "start")
        engine.point("low", 0, ["x"], check=lambda v: (True, v.upper()))
        engine.point("high", 1, ["low"], check=lambda v: (True, v + "!"))
        engine.write("x", "a")
        first = engine.settle("high")
        engine.write("x", "b")
        second = engine.settle("high")
        self.assertEqual((first.value, second.value), ("A!", "B!"))
        counts = (engine.runs("low"), engine.runs("high"), engine.total_charged())
        engine.write("x", "a")
        self.assertEqual(engine.settle("high"), first)
        self.assertEqual((engine.runs("low"), engine.runs("high"), engine.total_charged()), counts)
        self.assertEqual(counts, (2, 2, 4))
        engine.point("slot", 0, ["x"], check=passes, door=3)  # door 3 for comparison
        kept = engine.settle("slot")
        engine.write("x", "a")  # any write underneath empties the slot, the same value too
        self.assertIn(("slot", 0, "OPEN"), engine.report())
        self.assertIn(kept, engine.receipts())  # the receipt itself is not deleted
        self.assertIsNot(engine.settle("slot"), kept)
        self.assertEqual(engine.runs("slot"), 2)

    def test_T09_door_2_budget(self):
        engine = Engine()
        engine.input("x", 0)
        engine.point("p", 0, ["x"], check=passes, door=2, budget=3)
        self.assertEqual(engine.settle("p").value, 0)  # edition 0
        engine.write("x", 0)                           # edition 1: same value, still new
        self.assertEqual(engine.report(), [("p", 0, "STALE")])
        engine.settle("p")
        self.assertEqual(engine.runs("p"), 2)
        engine.write("x", 5)                           # edition 2, the last one
        self.assertEqual(engine.settle("p").value, 5)
        for value in (6, 0):                           # the budget of 3 editions is spent
            engine.write("x", value)
            self.assertEqual(engine.report(), [("p", 0, "SPENT")])
            self.assertFalse(engine.all_shut())
            self.assertRaises(Unsettled, engine.claim, "p")
            self.assertRaises(Unsettled, engine.settle, "p")
            self.assertIsInstance(engine.attempt("p"), Refused)
        self.assertEqual(engine.runs("p"), 3)

    def test_T10_seen_from_above(self):
        engine, seen = Engine(), []
        engine.input("secret_name", "secret value")
        engine.input("other_input", 41)
        engine.point("low_a", 0, ["secret_name"], check=lambda text: (True, len(text)))
        engine.point("low_b", 0, ["other_input"], check=lambda n: (True, n + 1))
        engine.point("upper", 1, ["low_a", "low_b"],
                     check=lambda *values: (seen.append(values), (True, sum(values)))[1])
        top = engine.settle("upper")
        self.assertEqual(seen, [(12, 42)])  # the two lower values and nothing else
        hidden = ["secret_name", "other_input", "secret value", 41]
        for lower in (engine.claim("low_a"), engine.claim("low_b")):
            hidden += [lower, lower.digest, lower.stood_on, lower.stood_on[0][1]]
        for value in seen[0]:
            self.assertNotIsInstance(value, (Receipt, tuple, str))
            self.assertNotIn(value, hidden)
        self.assertEqual(top.stood_on, (("low_a", engine.claim("low_a").digest),
                                        ("low_b", engine.claim("low_b").digest)))

    def test_T11_report_honesty(self):
        rng = random.Random(11)
        seen = set()
        for case in range(CASES):
            tower = Tower(rng, doors=(2, 3, 4))
            engine = tower.engine
            for step in range(25):
                roll, name = rng.random(), rng.choice(tower.points)
                if roll < 0.3:
                    tower.write()
                elif roll < 0.6:
                    engine.attempt(name)
                else:
                    try:
                        engine.settle(name)
                    except Unsettled:
                        pass
                status = dict((n, s) for n, level, s in engine.report())
                self.assertEqual(sorted(status), tower.points)
                seen |= set(status.values())
                for name in tower.points:
                    not_shut = set(n for n in tower.under(name) | set([name])
                                   if n in status and status[n] != "SHUT")
                    if status[name] == "SHUT":
                        self.assertEqual(not_shut, set())
                        self.assertIn(tower.snapshot(name), tower.passed[name])
                        self.assertEqual(engine.claim(name).value, tower.from_scratch(name))
                    else:
                        with self.assertRaises(Unsettled) as caught:
                            engine.claim(name)
                        self.assertEqual(set(caught.exception.open), not_shut)
                self.assertEqual(engine.all_shut(), set(status.values()) == set(["SHUT"]))
        self.assertEqual(seen, set(["SHUT", "OPEN", "STALE", "SPENT"]))

    def test_a_failed_check_shuts_nothing(self):
        engine = Engine()
        engine.input("x", 1)
        engine.point("low", 0, ["x"], check=lambda v: (v > 5, "x must be over 5"))
        engine.point("high", 1, ["low"], check=passes)
        self.assertEqual(engine.attempt("low"), Failed("low", "x must be over 5"))
        with self.assertRaises(Unsettled) as caught:
            engine.settle("high")
        self.assertEqual(caught.exception.open, ["low", "high"])
        self.assertIsInstance(caught.exception.result, Failed)
        self.assertEqual((engine.receipts(), engine.runs("high")), ((), 0))
        self.assertEqual(engine.bill()[0]["fails"], 2)


    def test_T12_receipts_kept_between_runs(self):
        """Saved receipts are reused by a new engine only for the same values,
        a damaged line is dropped, and a loaded receipt never makes a stale
        point claimable."""
        import os, tempfile
        runs = []

        def build(a_value):
            e = Engine()
            e.input("a", a_value)
            e.point("low", 0, ["a"], check=lambda a: (runs.append("low") or True, a * 2))
            e.point("high", 1, ["low"], check=lambda low: (runs.append("high") or True, low + 1))
            return e

        first = build(5)
        self.assertEqual(first.settle("high").value, 11)
        self.assertEqual(runs, ["low", "high"])
        folder = tempfile.mkdtemp()
        path = os.path.join(folder, "receipts")
        self.assertEqual(first.save(path), 2)

        # same values: nothing runs, nothing is charged, the same receipt comes back
        del runs[:]
        second = build(5)
        self.assertEqual(second.load(path), (2, 0))
        self.assertEqual(second.settle("high").digest, first.claim("high").digest)
        self.assertEqual(runs, [])
        self.assertEqual(second.total_charged(), 0)

        # a different value: the loaded receipts do not make anything shut
        third = build(6)
        third.load(path)
        with self.assertRaises(Unsettled):
            third.claim("high")
        self.assertEqual(third.settle("high").value, 13)
        self.assertEqual(runs, ["low", "high"])

        # a line changed by hand is dropped, and its point runs again
        with open(path, encoding="utf-8") as kept:
            text = kept.read()
        self.assertEqual(text.count(", 11, "), 1)
        with open(path, "w", encoding="utf-8") as kept:
            kept.write(text.replace(", 11, ", ", 12, "))
        del runs[:]
        fourth = build(5)
        self.assertEqual(fourth.load(path), (1, 1))
        self.assertEqual(fourth.settle("high").value, 11)
        self.assertEqual(runs, ["high"])

    def test_T13_a_cup_on_a_bucket(self):
        """A point keyed by a bucket stays shut through moves whose guard confirms they keep the bucket, comes down
        on any other move, and is never stale; a bare claim is believed only by an engine told to trust claims."""
        import random
        def build(trust):
            runs = []
            e = Engine(trust_claims=trust)
            e.input("n", 4)
            e.point("even", 0, ["n"], bucket="parity", check=lambda n: (runs.append(n) or True, n % 2 == 0))
            e.point("word", 1, ["even"], check=lambda ev: (True, "even" if ev else "odd"))
            return e, runs
        keeps_parity = lambda old, new: (new - old) % 2 == 0      # the guard: checks the claim for this very move
        rng = random.Random(5)
        e, runs = build(False)
        n = 4
        for _ in range(400):
            step = rng.choice([2, 4, 1, 3, 6])
            n += step
            claim = rng.random() < 0.7                             # sometimes the move claims parity when it is false
            if claim:
                e.move("n", n, keeps={"parity": keeps_parity})
            else:
                e.write("n", n)
            self.assertEqual(e.settle("word").value, "even" if n % 2 == 0 else "odd")
        self.assertLess(len(runs), 400)                            # the cup really was stood on, not re-checked each time
        # a bare claim: ignored by default, believed (and wrong) when the engine trusts claims
        e, runs = build(False); e.settle("word"); e.move("n", 5, keeps={"parity": None})
        self.assertEqual(e.settle("word").value, "odd")
        e, runs = build(True); e.settle("word"); e.move("n", 5, keeps={"parity": None})
        self.assertEqual(e.settle("word").value, "even")           # stale: this is what trusting a bare claim costs

    def test_T15_a_receipt_cannot_be_changed_from_outside(self):
        e = Engine(); e.input("x", 1)
        e.point("p", 1, ["x"], check=lambda x: (True, {"answer": x}))
        handed = e.settle("p"); handed.value["answer"] = 999
        for r in e.receipts(): r.value["answer"] = 777
        kept = e.claim("p")
        self.assertEqual(kept.value, {"answer": 1})
        self.assertEqual(kept.digest, digest_of((kept.name, kept.stood_on, kept.value, kept.price)))

    def test_T14_arrays_are_told_apart_by_their_exact_numbers(self):
        """Two arrays that print alike but differ far down must not share an edition, alone or inside a receipt."""
        try:
            import numpy as np
        except ImportError:
            self.skipTest("numpy not installed")
        from engine import digest_of
        a = np.linspace(0, 1, 2000); b = a.copy(); b[1000] += 1e-12
        self.assertEqual(repr(a), repr(b))                           # the printed forms cannot tell them apart
        self.assertNotEqual(digest_of(a), digest_of(b))
        self.assertNotEqual(digest_of(("x", (a,), 1)), digest_of(("x", (b,), 1)))
        self.assertEqual(digest_of(("x", "y", 1)), __import__("hashlib").sha256(repr(("x", "y", 1)).encode()).hexdigest())
        e = Engine(); e.input("v", a)
        e.point("copy", 0, ["v"], check=lambda v: (True, v * 1.0))
        e.point("sum", 1, ["copy"], check=lambda v: (True, float(v[1000])))
        first = e.settle("sum").value
        e.write("v", b)
        self.assertNotEqual(e.settle("sum").value, first)            # the change far down reached the point above

if __name__ == "__main__":
    unittest.main()
