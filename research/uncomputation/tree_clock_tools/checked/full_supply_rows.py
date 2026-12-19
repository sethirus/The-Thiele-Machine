"""Generators for the full-supply route of the twelve-place first-visit bound.

The drawer route uses price_rows.render_twelve and local_raises.source with the
menu visit12.txt and the corrections raises12.txt.  The full-supply route uses
the menu full12.txt, whose corrections are many times larger, so its correction
module is written one table per definition with short nested list literals.
Everything else is the drawer route's text with the menu and module renamed.
"""
from pathlib import Path

try:
    from .local_raises import array, parse, picture, quotes, stages
    from .price_rows import tariff, walk
except ImportError:
    from local_raises import array, parse, picture, quotes, stages
    from price_rows import tariff, walk

HERE = Path(__file__).resolve().parent
MENU = "full12.txt"
CERT = "CertFull12"


def ticket(name, stock=12, menu=MENU):
    """The one printed price for a schedule, read from the full-supply menu."""
    limits = [int(x, 16) for x in name[1:][::-1]]
    if not name.startswith("D") or not limits:
        raise ValueError(name)
    tickets = [line.split() for line in (HERE/menu).read_text().splitlines()
               if line.startswith("price ")]
    matches = [int(price) for _, price, key in tickets if name == "D" + key]
    if len(matches) != 1 or matches[0] <= 0:
        raise ValueError("Expected one positive price for " + name)
    return matches[0], limits


def chunked(entries, size=200):
    """A long list as concat of short literals, so Coq's parser keeps a shallow stack."""
    entries = list(entries)
    if len(entries) <= size:
        return array(entries)
    return "(concat " + chunked([array(entries[i:i+size]) for i in range(0, len(entries), size)], size) + ")"


def tables(text, menu=MENU):
    """One Coq row per schedule with corrections, and the totals."""
    lifts, facts = parse(text)
    keys = {line.split()[2] for line in (HERE/menu).read_text().splitlines()
            if line.startswith("price ")}
    if not lifts.keys() <= keys:
        raise ValueError("Not in the price comparison")
    parts = []
    total = [len(lifts), 0, 0, 0, 0]
    for key, rows in lifts.items():
        p = [int(c, 16) for c in reversed(key)]
        bills, (nt, nc) = quotes(p, rows, facts[key])
        data = [chunked(f"({picture(x)},{d})" for x, d in rows.get(k, []))
                for k in range(len(stages(p))-1)]
        parts.append(f"({array(map(str,p))},{array(data)}," +
                     chunked(f"({i}%positive,{d})" for i, d in bills) + ")")
        total[1] += sum(map(len, rows.values()))
        total[2] += nt
        total[3] += nc
        total[4] += len(bills)
    return parts, tuple(total)


def full_source(text):
    """The corrections for the full-supply menu, with the same checked theorem as Cert12."""
    parts, total = tables(text)
    rows = "\n".join(f"Definition case{i} : row := {part}." for i, part in enumerate(parts))
    names = array(f"case{i}" for i in range(len(parts)))
    return f"""From Coq Require Import List PArith.
Require Import TreeView BoardSwap LocalRaises Raised.
Import ListNotations Bundle.
(* {total[0]} schedules, {total[1]} raised boards, {total[2]} incoming moves. *)
{rows}
Definition cases : list row := {names}.
Example enough : forallb pass cases=true.
Proof. vm_compute. reflexivity. Qed.
Theorem twelve : forall r,In r cases -> forall code base present rank,
 (forall x y,alike x y -> code x=code y) ->
 Receipts.accurate code base (snd r) (boundary r) ->
 BoardPrice.sparse code present rank base (LocalCosts.charge (table r)) 12 (tests r).
Proof. exact (checked_all cases enough). Qed.
Print Assumptions twelve.
""", total


def render_twelve(graph, name, lifts):
    """One price proof on the full-supply menu, bound to its printed ticket."""
    price, limits = ticket(name)
    plan = "[" + ";".join(map(str, limits)) + "]"
    task = f"({plan},[],[])"
    if name[1:] in lifts:
        task = f"nth {list(lifts).index(name[1:])} {CERT}.cases ([],[],[])"
    return f"""From Coq Require Import List NArith.
Require Import Fold LocalRaises Sides12 Address12 Address SwapCode IndexCards Raised CheckedPrices
 CardDistances CardQuotes FinishCards.
Require {CERT}.
Import ListNotations CardDistances.CardDistances.
Definition task : Bundle.row := {task}.
Definition target := ({price},{plan}).
Example same_plan : fst (fst task) = snd target.
Proof. vm_compute. reflexivity. Qed.
{tariff(graph, 12, limits)}
Definition plan := Bundle.tests task.
Example graph_check : checks g5 {len(graph)+1}%positive tariff 12 plan=true.
Proof. vm_compute. reflexivity. Qed.
Definition graph_bound := sound _ _ _ _ _ graph_check.
Example claims : CardQuotes.covered g5 tariff (snd task)
 (Bundle.boundary task)=true.
Proof. vm_compute. reflexivity. Qed.
Definition quoted := CardQuotes.certify _ _ _ _ claims.
Example paid : Bundle.pass task=true.
Proof. vm_compute. reflexivity. Qed.
Example located : Address12.correct task=true.
Proof. vm_compute. reflexivity. Qed.
Definition extra := LocalCosts.charge (Bundle.table task).
Example endpoints : Endpoints.ends 5 g5 code5 tariff extra target=true.
Proof. vm_compute. reflexivity. Qed.
Definition certificate rank := Endpoints.certify 5 12 g5 code5 tariff extra _ rank target
 named5 endpoints graph_bound
 (Receipts.checked (Encoder.number code5) (bill g5 tariff) (Encoder.drawn 5 12)
   rank (Bundle.table task) 12 plan (snd task) (SwapCode.code _ Address12.mirrors)
   paid (Address.checked code5 (bill g5 tariff) (snd task) (Bundle.boundary task) located quoted)).
{walk(graph, 12)}"""
