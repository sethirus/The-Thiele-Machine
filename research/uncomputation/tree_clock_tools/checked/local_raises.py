"""Reconstruct the exact assumptions left by the sparse height-six proof."""
from collections import defaultdict
from pathlib import Path

HERE = Path(__file__).resolve().parent


def picture(board, i=0):
    if board < 0 or board >= 1 << 63:
        raise ValueError("Not a 63-place heap")
    bit = "true" if board >> i & 1 else "false"
    if i >= 31:
        return "(tip " + bit + ")"
    return f"(fork {bit} {picture(board, 2*i+1)} {picture(board, 2*i+2)})"


def shape(w, i=0):
    bit = (w >> i) & 1
    if i >= 31:
        return (bit,)
    return bit, *sorted((shape(w, 2*i+1), shape(w, 2*i+2)))


def moves(w, i=0):
    if i >= 31 or (w >> (2*i+1)) & 3 == 3:
        yield w ^ (1 << i)
    if i < 31:
        yield from moves(w, 2*i+1)
        yield from moves(w, 2*i+2)


def parse(text):
    lifts = defaultdict(lambda: defaultdict(list))
    facts = defaultdict(dict)
    for line in text.splitlines():
        kind, key, k, x, *fields = line.split()
        k, x = int(k), int(x, 16)
        if k < 0 or not 0 <= x < 2**63:
            raise ValueError(line)
        if kind == "lift":
            d, = map(int, fields)
            if not 0 < d < 1000:
                raise ValueError(line)
            lifts[key][k].append((x, d))
        elif kind == "base":
            i, d = map(int, fields)
            if not 0 < i <= 111788 or not 0 <= d <= 1000:
                raise ValueError(line)
            if facts[key].setdefault((k, x), (i, d)) != (i, d):
                raise ValueError("Conflicting predecessor prices")
        else:
            raise ValueError(line)
    if lifts.keys() != facts.keys():
        raise ValueError("Missing correction or price table")
    return lifts, facts


def stages(p, stock=12):
    # k counts remaining changes. The first free change at load zero
    # enters the first cap, as in CheckedPrices.limits.
    steps = [(i, t) for i, t in enumerate(p) if not i or t != p[i-1]]
    return [(0, stock), *steps][::-1]


def quotes(p, rows, facts, *, stock=12, orbit=shape):
    caps = stages(p, stock)
    costs = {(k, orbit(x)): d for k, items in rows.items() for x, d in items}
    if len(costs) != sum(map(len, rows.values())):
        raise ValueError("Duplicated orbit")
    needed = []
    seen = set()
    counts = [0, 0]

    def request(k, w, bound, change):
        counts[change] += 1
        seen.add((k, w))
        label, d = facts[k, w]
        if bound > costs.get((k, orbit(w)), 0):
            if d < bound:
                raise ValueError("Predecessor too cheap")
            needed.append((label, d))

    for k in reversed(range(len(caps))):
        _, cap = caps[k]
        for w, price in rows.get(k, []):
            if not 0 < w.bit_count() <= cap:
                raise ValueError("Invalid correction")
            for v in moves(w):
                if v.bit_count() <= cap:
                    request(k, v, price-1, 0)
        if k:
            for w, price in rows.get(k-1, []):
                if w.bit_count() <= caps[k-1][0]:
                    request(k, w, price, 1)
    if facts.keys() != seen or not set(rows) <= set(range(len(caps)-1)):
        raise ValueError("Unaccounted correction or card")
    return needed, counts


def array(entries):
    return "[" + ";".join(entries) + "]"


def generate(text):
    lifts, facts = parse(text)
    keys = {line.split()[2] for line in (HERE/"visit12.txt").read_text().splitlines()
            if line.startswith("price ")}
    if not lifts.keys() <= keys:
        raise ValueError("Not in the price comparison")
    parts = []
    total = [len(lifts), 0, 0, 0, 0]
    for key, rows in lifts.items():
        p = [int(c, 16) for c in reversed(key)]
        bills, (nt, nc) = quotes(p, rows, facts[key])
        data = [array(f"({picture(x)},{d})" for x, d in rows.get(k, []))
                for k in range(len(stages(p))-1)]
        parts.append(f"({array(map(str,p))},{array(data)}," +
                     array(f"({i}%positive,{d})" for i, d in bills) + ")")
        total[1] += sum(map(len, rows.values()))
        total[2] += nt
        total[3] += nc
        total[4] += len(bills)
    return array(parts), tuple(total)


def source():
    rows, total = generate((HERE/"raises12.txt").read_text())
    if total != (40, 184, 4076, 6, 3106):
        raise ValueError(total)
    return f"""From Coq Require Import List PArith.
Require Import TreeView BoardSwap LocalRaises Raised.
Import ListNotations Bundle.
Definition cases : list row := {rows}.
Example enough : forallb pass cases=true.
Proof. vm_compute. reflexivity. Qed.
Theorem twelve : forall r,In r cases -> forall code base present rank,
 (forall x y,alike x y -> code x=code y) ->
 Receipts.accurate code base (snd r) (boundary r) ->
 BoardPrice.sparse code present rank base (LocalCosts.charge (table r)) 12 (tests r).
Proof. exact (checked_all cases enough). Qed.
Print Assumptions twelve.
Definition no_bills := filter (fun r => Nat.eqb (length (snd r)) 0) cases.
Definition charged := filter (fun r => negb (Nat.eqb (length (snd r)) 0)) cases.
Example count_split : (length no_bills,length charged)=(14,26).
Proof. vm_compute. reflexivity. Qed.
Lemma free_rows (xs:list row) : forallb pass xs=true ->
 forall r, In r (filter (fun r => Nat.eqb (length (snd r)) 0) xs) ->
 forall code base present rank, (forall x y,alike x y -> code x=code y) ->
 BoardPrice.sparse code present rank base (LocalCosts.charge (table r)) 12 (tests r).
Proof.
 intros A r H code base present rank S.
 apply filter_In in H as [H E].
 apply (checked_all xs A r H code base present rank S).
 apply forallb_forall with (x:=r) in A;[|exact H].
 unfold pass in A. unfold Receipts.accurate.
 destruct (snd r) as [|q qs]; [|discriminate].
 destruct (boundary r);[constructor|discriminate].
Qed.
Theorem independent : forall r,In r no_bills -> forall code base present rank,
 (forall x y,alike x y -> code x=code y) ->
 BoardPrice.sparse code present rank base (LocalCosts.charge (table r)) 12 (tests r).
Proof. exact (free_rows cases enough). Qed.
Print Assumptions count_split.
Print Assumptions independent.
Definition wrong (r:row) : row :=
  (fst r, (1%positive,0) :: tl (snd r)).
Example zero_is_too_low : forallb (fun r => negb (pass (wrong r))) charged=true.
Proof. vm_compute. reflexivity. Qed.
Example missing_is_rejected :
 forallb (fun r => negb (pass (fst r,tl (snd r)))) charged=true.
Proof. vm_compute. reflexivity. Qed.
Print Assumptions zero_is_too_low.
Print Assumptions missing_is_rejected.
"""
