# Toll plus forgetting: when does the bill split?

The book prices two kinds of merge with the same bill. A move that settles an answer, raising a reading that never falls, must merge two states (No Free Insight). A paid lift in Chapter 22 also merges, but it settles nothing: it clears scratch work off the desk. This note asks whether the least bill for a job splits as

  least merges = [toll of what is kept] + [cost of forgetting, a function of room S and time T],

and when it does not. Everything is stated in the book's own game: pennies, ticks, marks, and a kept record.

Each claim carries a status. **Proved** means a written proof here, **Coq** means also checked in Coq with no axioms, **computed** means an exact search (a machine proof for that case) and **conjectured** means checked on the cases listed and not proved.

## Summary

1. **The split is exact** (proved; Coq for the strip). Settle one answer and clear every scratch penny. The least bill is exactly 1 + W(S, T). The 1 is the toll of the kept answer. W is the least number of marks of a penny play that goes out to the answer and back to an empty board. The two terms don't interact: the toll is one whatever S and T are, and W doesn't depend on how the answer is recorded, apart from one tick.
2. **W is not the book's clean cost.** In Part III's clean finish the answer stays on the strip and takes up a slot. A settled answer lives in the record, outside the room. W therefore follows the reach law, plus one mark for the way back. On the strip, with unlimited time, W = 0 when n ≤ 2^S − 1. Otherwise W = R + 1, where R = ⌈(n − 2^S + 1)/2^(S−2)⌉ is the book's reach price (proved; Coq). The farthest square settled with M marks is 2^S − 1 when M ≤ 1 and 2^S − 1 + (M − 1)·2^(S−2) when M ≥ 1. The first mark buys nothing.
3. **So the naive split, toll + clean cost, is false.** It overestimates the cheapest settle-and-clear by up to two marks at unlimited time. The toll + reach cost underestimates it by exactly one mark past the free wall. At Turing pace, 2n ticks, W equals the clean cost exactly: ⌈(n − S)/(S − 1)⌉ marks (proved). In between, the gap varies with T and need not be monotone (computed tables).
4. **On trees** the return-mark lower bound W ≥ R + 1 holds for every graph (proved). It is met with equality at heights 5 and 6 (computed: heights 5 and 6 with 7 and 8 slots settle with 2 marks where the clean finish needs 3).
5. **When the input must be forgotten too**, an information term appears, one more merge. If the input sits outside the room, the split stays exact: 2 + W (proved). If the input takes a slot, it fails. The input's own wipe also frees a slot and serves as a step of the walk. With three slots and four squares the bill is 3, where information + toll + forgetting with the input held predicts 4 (proved). The general law there is conjectured.

## 1. The setting

Fix a dependency graph G with a target node t that nothing depends on: the strip 1, …, n with target n, or a complete binary tree with target the root. Nodes with no predecessor read the glued input. The room is S. The machine Θ(G, t, S) has states (B, ρ), where B is the set of held nodes, |B| ≤ S, and ρ is a record, *open* or *kept*. Its instructions are as follows. An instruction that cannot act leaves the state alone, as in the book.

- **toggle v**: place v if v is not held, all its predecessors are held and a slot is free; lift v if v is held and all its predecessors are held. This is the book's placement and free lift. It is an involution, so it never merges.
- **wipe v**: lift a held v. Used with a predecessor missing, it is the book's paid lift, a mark. It sends B ∪ {v} and B to the same board, so it merges.
- **commit**: when t is held and ρ is open, set ρ to kept. In the *copy* form the board is unchanged. In the *move* form t leaves the board, and the record now holds the answer outside the room. On a kept record commit does nothing. It merges in either form: (B, open) and (B, kept) land on the same state.

The reading is ρ, with open below kept. It never falls. Commit is the only instruction that can raise it, so the toll floor prices commit at one or more. Every instruction that merges two states costs at least one under the book's halving rule. The least prices meeting both rules are toggle 0, wipe 1 and commit 1. The **bill** of a run is its number of wipes plus its number of commits, so it counts the merges the run uses. A wipe with all predecessors held costs a mark where the toggle is free, so optimal runs wipe only as paid lifts. From now on a mark is a paid lift.

**The canonical reading is ρ.** Read a state by the answers it keeps (rows 110f and 110g of the proof map). Suppose t can be reached at all in room S. From any reachable (B, ρ), wipes lead to (∅, ρ), and from there every board reachable from the empty one can be rebuilt. So from an open state every reachable state, open or kept, can still be reached, and an open state keeps only answers that are the same on every reachable state. From a kept state exactly the kept states can be reached, so it keeps the record and nothing more. The canonical reading rises at the commit and nowhere else. A wipe never raises it. The two kinds of merge in this machine are therefore the book's own distinction: a commit settles, a wipe clears the desk.

**The job.** Start at (∅, open) and finish at (∅, kept): the answer is settled and every scratch penny is back in hand. Let bill(S, T) be the least bill of such a run in at most T ticks.

Two forgetting costs from Part III are kept for comparison, both on the bare board with no record. F_reach(S, T) is the least marks to first hold t. F_clean(S, T) is the least marks to finish with t held alone, the book's clean finish with the answer kept in a slot.

## 2. The split is exact

**Lemma 1 (normal form; proved).** Any run of the job can be changed, without more ticks or marks, so that its first commit comes immediately after the last placement of t before it. Moves after the commit that act on t can be dropped. In the move form these moves cost at least one tick. In the copy form the commit is followed by one free lift of t.

*Proof.* Let p be the last placement of t before the first commit c. On [p, c] t is held and no move touches it. Nothing depends on t, so commit at p + 1 instead. From then on no other move needs t. In the move form drop every later move on t; each remaining move stays legal, because the board only lost t, which frees a slot and is nobody's predecessor. In the copy form the same argument lets t be lifted right after the commit, free, since its predecessors were held when it was placed. ∎

**Lemma 2 (copy and move; proved).** For every graph and every mark budget, the copy form needs exactly the marks of the move form and exactly one more tick.

*Proof.* Take a move run in normal form: place t, commit. Then replace the commit by "commit, lift t". The lift is free because t's predecessors are still held. That gives a copy run with one more tick. Conversely, take a copy run. By Lemma 1 the commit follows a placement of t. Change it to the move commit and drop the later removal of t, which saves at least one tick and possibly a mark. ∎

Both forms are checked against exact search below. From now on W means the move form's marks, which are the same for copy.

**Theorem A (exact split; proved; Coq for the strip, copy form).** For every graph, target, room and time,

  bill(S, T) = 1 + W(S, T),

where W(S, T) is the least M₁ + M₂ over pairs of penny plays. One goes from the empty board to a board B with M₁ marks; the other goes from B back to the empty board with M₂ marks. In the copy form B holds t and the run takes T₁ + 1 + T₂ ≤ T ticks. In the move form B holds t's predecessors with a free slot, and the run is "out, place t, commit, back".

*Proof.* A finishing run changes ρ, and only a commit does that. Cut at the first commit. Before it is a penny play to a board holding t, with some M₁ marks. After it, delete any further commits: on a kept record they do nothing, and deleting them lowers the bill. What's left is a penny play back to the empty board with some M₂ marks. So the bill is at least 1 + M₁ + M₂ ≥ 1 + W. Conversely, glue an optimal pair with one commit between them. ∎

In Coq (`decomposition/ch22_settle.v`, on the board moves of `monograph/checks/ch22_toll.v`) these are `settle_split` and `settle_glue`, together with `commit_merges`.

So **the toll and the forgetting add, and they don't interact**: the toll term is exactly one, independent of S and T, and W is a function of the graph, S and T alone. Everything below is about W. In particular it is about how W differs from F_clean, which is what "the forgetting cost with the output kept" means in Part III.

## 3. The forgetting term on any graph

Write R₀ for the least ticks to first place t with no marks, and R for the least marks to place t at all (unlimited time).

**B1 (zero marks; proved; this is Bennett's compute, copy, uncompute).** W(S, T) = 0 exactly when T ≥ 2R₀ for the move form, or 2R₀ + 1 for copy.

*Proof.* With no marks every move is a toggle, so the free board graph is undirected. A zero-mark run in normal form takes d(∅, B) + 2 + d(B, ∅) ticks, and d(∅, B) ≥ R₀ − 1 because one more placement holds t. Equality comes from a fastest reach, stopped just before t, then played backward. ∎

**B2 (the way back needs a mark; proved; Coq for the strip).** If t can't be reached without marks (R ≥ 1), then W(S, ∞) ≥ R + 1.

*Proof.* Take an optimal run in normal form with M₁ marks out and M₂ back. The out part reaches t, so M₁ ≥ R. If M₂ = 0, the way back is all toggles. Played backward it is a free play from the empty board to B, and one more placement holds t with no mark, which contradicts R ≥ 1. So M₂ ≥ 1. ∎

In Coq this is `return_needs_a_mark`.

**B3 (settling after a clean finish; proved).** bill(S, T + 1) ≤ 1 + F_clean(S, T) for every T, so W(S, T + 1) ≤ F_clean(S, T).

*Proof.* Finish clean with t alone, then make the move commit, which empties the board. ∎

So W lies between "reach, plus one mark for the way back" and "clean". The next two sections show that it meets neither in general.

## 4. The strip, exactly

Here G is the strip 1, …, n, the target is n, and S ≥ 2. Write q = 2^(S−2).

**C1 (the settle wall; proved; Coq).** With unlimited time the least bill is

  1 if n ≤ 2^S − 1, and 2 + ⌈(n − 2^S + 1)/q⌉ otherwise.

Equivalently W = R + [R ≥ 1], with R = ⌈(n − 2^S + 1)⁺/q⌉ the book's reach price (row T4). The farthest square settled with M marks is 2^S − 1 for M ∈ {0, 1}, and 2^S − 1 + (M − 1)q for M ≥ 1. So with bill B ≥ 2 the farthest square is 2^S − 1 + (B − 2)q, and bill 0 settles nothing.

*Proof.* Upper bound on n: by Theorem A, M₁ + M₂ = M. If M₂ = 0, B2's argument puts n within the zero-mark reach, n ≤ 2^S − 1 (row T3 with M = 0). If M₂ ≥ 1, then M₁ ≤ M − 1 and the out part reaches n, so n ≤ 2^S − 1 + (M − 1)q by the book's space-merge law (T3).

The plays: for M = 0, Bennett's ladder out to the tower, then back. For M ≥ 1, the book's walk, which does the ladder and then M − 1 merge rounds that each move the anchor q squares. It ends on the board a ∪ tower(S − 1, a), with a = 2^(S−1) + (M − 1)q, whose top is 2^S − 1 + (M − 1)q. Copy the answer. Play the ladder from a backward, which is free and leaves the anchor alone, and wipe the anchor with one mark. For a square n below the wall, use the fewest rounds that bring n within the free reach of the last anchor, and stop at the first placement of n. Every board met in that round is the anchor plus a free play from it, so the way back is the same. ∎

In Coq, `settle_ceiling`, `settle_attained` and `settle_law` prove the wall for every S ≥ 2 and every bill. `three_pennies` gives 7, 7, 9, 11 for bills 1 to 4.

**C2 (Turing pace; proved).** The fastest possible settle takes 2n ticks (move form), 2n + 1 (copy), and the fastest clean finish takes 2n − 1. At these paces both need exactly

  ⌈(n − S)/(S − 1)⌉ marks for n > S, and none for n ≤ S.

So at Turing pace W equals F_clean and the naive split holds. Compare the book's reach pace (T7), where the free limit is S(S + 1)/2.

*Proof.* Every node is placed and every node except the record's ends off the board. At the floor each node is placed once and removed once, so p₁ < p₂ < … < pₙ, and node i − 1 is still held at pᵢ. A removal of i is free exactly when i − 1 is removed after i (node 1 is always free, and in the move form n leaves by the commit). Cut the removed nodes into maximal runs j..k whose removal times decrease. The marks are the number of runs minus one. All of j..k are held at p_k, and if k < n they are still held when k + 1 is placed. So a run ending below n has at most S − 1 nodes, and a copy-form run ending at n has at most S. In each form n − 1 ≤ (S − 1)(M + 1), which is n ≤ S + (S − 1)M. Runs of S − 1 nodes attain it: place a run, place the first node of the next, lift the run from its top down. Only its first node costs a mark. ∎

**C3 (how far the naive splits are off at unlimited time; proved from C1 and the book's walls).** The book's clean wall gives F_clean(∞) = ⌈(n − 2^(S−1))⁺/q⌉. Then:

- n ≤ 2^(S−1): both are 0.
- 2^(S−1) < n ≤ 2^S − 1: W = 0 while F_clean is 1 or 2. Paying the toll to move the answer off the strip saves the marks the clean finish spends because the answer holds a slot.
- n > 2^S − 1: with x = n − 2^S + 1, F_clean − W = 1 − [x ≡ 1 mod q] for S ≥ 3, and 0 for S = 2.
- Against reach: W − F_reach = [F_reach ≥ 1] always (C1).

**Across time (computed).** W(T) is the least marks for the settle within T ticks. Its rows, written marks:ticks where the time drops, against the clean finish (`chain_tables.txt` has every case):

| S | n | reach | clean | settle, move form (copy is +1 tick) | settle bill ∞ | toll + clean ∞ |
|---|---|---|---|---|---|---|
| 2 | 3 | 0:4 | 1:5 | 0:8, 1:6 | 1 | 2 |
| 3 | 7 | 0:13, 1:11 | 2:13 | 0:26, 1:18, 2:14 | 1 | 3 |
| 3 | 9 | 1:17, 2:15 | 3:17 | 2:22, 3:18 | 3 | 4 |
| 4 | 12 | 0:24, 1:20 | 1:35, 2:27, 3:23 | 0:48, 1:34, 2:28, 3:24 | 1 | 2 |
| 4 | 15 | 0:38, 1:30, 2:26 | 2:39, 3:33, 4:29 | 0:76, 1:52, 2:40, 3:34, 4:30 | 1 | 3 |
| 4 | 17 | 1:38, 2:32, 3:30 | 3:41, 4:35, 5:33 | 2:48, 3:42, 4:36, 5:34 | 3 | 4 |

The gap F_clean(T − 1) − W(T) is not monotone in T. For S = 4 and n = 12 it is 1 at T = 34 and 35, 0 from 36 to 47, and 1 from 48 on. With marks the settle is often the clean finish plus the commit tick, but not always. With three slots and seven squares, one mark settles in 18 ticks, and no clean finish with one mark exists. No closed form for W at intermediate T is claimed.

## 5. Trees (computed)

`settle_tree.cpp` adapts the tree search `../tree_marks/pm4.cpp`, which works on boards up to child swaps. For each budget it finds the least ticks to every board with paid lifts, and separately with paid drops, the reverse of a paid lift. It combines them by Theorem A and Lemma 1. Heights 2 and 3 are cross-checked against the plain search in `settle.py`. Least ticks for 0, 1, 2, … marks:

| h | S | reach | clean | settle (move) | marks: reach / settle / clean |
|---|---|---|---|---|---|
| 4 | 6 | 84, 68, 64, 60 | –, 115, 99, 83 | 168, 114, 98, 84 | 0 / 0 / 1 |
| 4 | 7 | 63, 59, 55 | 155, 97, 85 | 126, 98, 86 | 0 / 0 / 0 |
| 5 | 7 | –, 241, 183, 167 | –, –, –, 271 | –, –, 318, 260 | 1 / 2 / 3 |
| 5 | 8 | 190, 168, 156, 144 | 429, 265, 219, 197 | 380, 262, 220, 198 | 0 / 0 / 0 |
| 6 | 8 | –, 672, 508, 450 | –, –, –, 753 | –, –, 868, 704 | 1 / 2 / 3 |

The reach and clean columns agree with the book (T22, T35) and with `../tree_marks/frontiers.txt`. In every row B1 holds (settle with no marks takes twice the reach time), B2 holds with equality (settle marks = reach marks + 1 when reach needs a mark), and B3 holds. At heights 5 and 6 at the least room, the settle-and-clear job needs 2 marks where the clean finish needs 3. So the true bill is 3, against 4 for toll + clean cost. Whether W(∞) = R + 1 at every height is open: the strip proof uses the book's anchor walk, and trees have no analogue proved.

## 6. Why the naive split fails, and the corrected law

The naive conjecture was least bill = toll + F_clean. Theorem A shows the true forgetting term is W, and the two differ for one reason. **In the clean finish the kept answer takes up a slot, and in the settled job it doesn't.** The toll is paid exactly once either way. What it buys is the answer's removal from the room, which is why W follows the reach law rather than the clean law. Reach is not quite free to undo either: past the free wall, the way back costs one mark that reach never pays.

The corrected law on the strip (proved):

  least merges(S, ∞) = 1 [toll] + F_reach(S, ∞) + [F_reach(S, ∞) ≥ 1] [return mark],

and at Turing pace least merges = 1 + F_clean. Both hold exactly. At every T, F_reach(S, T) ≤ W(S, T) ≤ F_clean(S, T − 1), since the out part is a reach (and B3 gives the upper bound). Between the two paces W is tabulated, not given in closed form.

## 7. When the input must be forgotten too

Up to now the glued input stays. Suppose instead the job must also wipe the input, as information distance asks when only the output may remain (Bennett, Gács, Li, Vitányi and Zurek, IEEE Trans. Inf. Theory 44, 1998). In the penny game the input can never be rebuilt, so its wipe is always a mark. In the underlying registers it is a real loss of information whenever the computed function isn't one to one. This is the information term.

**D1 (input outside the room: exact; proved).** Then the least bill is 2 + W: toll, information and forgetting add. *Proof.* Move the input's wipe to the very end. Earlier moves are unchanged. Later lifts of the nodes that read the input were paid and become free, and no placement of such a node could follow the wipe anyway. The room is unaffected. ∎

**D2 (input inside the room: the split fails; proved by example).** Let the input occupy one of the S slots, from which it can only be wiped. The natural additive prediction is information + toll + forgetting with the input held throughout, 1 + 1 + W(n, S − 1). With S = 3 and n = 4 this is 1 + 1 + 2 = 4, using C1 with two slots. Yet a run with bill 3 exists:

place 1, place 2, lift 1 (beside the input), wipe the input (mark), place 3, place 4, commit (move), lift 3 (beside 2), wipe 2 (mark).

The input's wipe does two jobs: it destroys the information and it frees the slot the walk needs. Exact search gives the least marks with the input in the room (input wipe included) as 1 + ⌈(n − 2^(S−1) + 1)⁺/2^(S−2)⌉ for S = 2, 3, 4 and n ≤ 11. This is **conjectured** in general. Against 1 + W(n, S − 1) the advantage grows linearly in n, because each mark then buys 2^(S−2) squares instead of 2^(S−3).

## 8. Other instruction sets and the large-resource limit

The toll term doesn't depend on the instruction set. It is one per settled answer, forced by the toll floor and the merge that No Free Insight attaches to it. The forgetting term does depend on it. With Ben-Or and Cleve's register programs ([algebra against pennies](algebraic/README.md), [on chains](algebraic/chains/README.md)) the scratch is cleared with no erasure in constant room at polynomial time, so W = 0 where every penny play pays marks, and the bill is the toll alone. With unlimited room and time W = 0 in the penny game too (B1). The bill is then the toll, plus the information term if the input must go. That is the finite, mark-counting analogue of the information-distance picture, where only the irreducible information cost survives. Units differ: marks count merging steps, while the halving rule would price a wipe by the size of what it merges. Bits are not treated here.

## 9. Status

| Claim | Status | Where checked |
|---|---|---|
| A. bill = 1 + W, any graph, any S, T | proved; Coq (strip, copy form) | `settle_split`, `settle_glue` |
| Lemma 2. copy = move marks, +1 tick | proved; computed (strip S ≤ 5; trees h ≤ 3) | `verify_chain.py`, `verify_tree.py` |
| B1. zero-mark settle time 2R₀ (2R₀ + 1) | proved (Bennett); computed | both scripts |
| B2. W(∞) ≥ R + 1 when R ≥ 1, any graph | proved; Coq (strip) | `return_needs_a_mark` |
| B3. W(T + 1) ≤ F_clean(T) | proved; computed | both scripts |
| C1. strip settle wall, every S ≥ 2, every bill | proved; Coq; computed | `settle_law`; `verify_chain.py` |
| C2. Turing-pace marks ⌈(n − S)/(S − 1)⌉ for settle and clean | proved; computed | `verify_chain.py` |
| C3. gap formulas at T = ∞ | proved (from C1 and T3/T18) | `verify_chain.py` |
| Trees: W(∞) = R + 1 at heights 5 and 6 (7 and 8 slots) | computed | `tree_runs/`, `verify_tree.py` |
| Trees: W(∞) = R + 1 at every height | open | |
| Closed form for W(S, T) at intermediate T | open (computed tables only) | `chain_tables.txt` |
| D1. input outside the room: 2 + W | proved | |
| D2. input in the room: split fails (S = 3, n = 4) | proved | explicit play + C1 |
| D2. in-room law 1 + ⌈(n − 2^(S−1) + 1)⁺/2^(S−2)⌉ | conjectured (S ≤ 4, n ≤ 11) | `verify_chain.py` |

The Coq file sits beside the scripts rather than in `monograph/checks/`. It imports `ch22_toll.v` for the strip moves and the space-merge law, and the book's harness compiles each file in `monograph/checks/` on its own. The book doesn't print these claims, so no proof-map row applies. Its six theorems print "Closed under the global context".

## Reproduce

From `research/uncomputation/decomposition/`:

```sh
python3 verify_chain.py   # strip: L2, B1, C1, C2, B3, D2 on 76 (n, S) cases; writes chain_tables.txt (about a minute)
python3 verify_tree.py    # trees: heights 2 to 4 fresh, 5 and 6 from tree_runs/ (a few minutes)
sh check_coq.sh           # Coq: compiles ch22_toll.v (about five minutes) and ch22_settle.v
g++ -O2 -fopenmp -o settle_tree settle_tree.cpp
./settle_tree 5 7 20      # about 2.5 minutes on 4 cores
./settle_tree 6 8 3       # about 25 minutes, 13.2 million boards
```

`settle.py` is the plain search: boards, the record and marks, for the reach, clean, copy and move goals, with the input in the room as an option. `verify_chain.py` also checks the reach and clean columns against the book's price lists in `../algebraic/chains/strip.py`.
