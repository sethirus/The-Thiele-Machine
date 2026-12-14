# Toll plus forgetting: when does the bill split?

The book prices two kinds of merge with the same bill. In a finite room, any instruction that can raise a reading that never falls must merge two states somewhere. The two states that merge need not include the one where you saw the rise. A paid lift in Chapter 22 also merges, but it settles nothing: it clears scratch work off the desk. This note asks whether the least bill for a job splits as

  least merges = [toll of what is kept] + [cost of forgetting, a function of room S and time T],

and when it does not. Everything is stated in the book's own game: pennies, ticks, marks, and a kept record.

Each claim carries a status. **Proved** means a written proof here, **Coq** means also checked in Coq with no axioms, **computed** means an exact search (a machine proof for that case) and **conjectured** means checked on the cases listed and not proved.

## Summary

1. **The split is exact** (proved; Coq for both forms). Settle one answer and clear every scratch penny. The least bill is exactly 1 + W(S, T). The 1 is the toll of the kept answer. W is the least number of marks of a penny play that goes out to the answer and back to an empty board. The two terms don't interact: the toll is one whatever S and T are, and W doesn't depend on how the answer is recorded, apart from one tick.
2. **W is not the book's clean cost.** In Part III's clean finish the answer stays on the strip and takes up a slot. A settled answer lives in the record, outside the room. W therefore follows the reach law, plus one mark for the way back. On the strip, with unlimited time, W = 0 when n ≤ 2^S − 1. Otherwise W = R + 1, where R = ⌈(n − 2^S + 1)/2^(S−2)⌉ is the book's reach price (proved; Coq). The farthest square settled with M marks is 2^S − 1 when M ≤ 1 and 2^S − 1 + (M − 1)·2^(S−2) when M ≥ 1. The first mark buys nothing.
3. **So the naive split, toll + clean cost, is false.** It overestimates the cheapest settle-and-clear by up to two marks at unlimited time. The toll + reach cost underestimates it by exactly one mark past the free wall. At Turing pace, 2n ticks, W equals the clean cost exactly: ⌈(n − S)/(S − 1)⌉ marks (proved). In between, the gap varies with T and need not be monotone. One formula built from the book's two price lists gives W at every time (proved, from the book's price laws T14 and T18; it matches every searched case, S ≤ 7). The least settle time with M marks is the best of three plays: Bennett's out and back; the clean finish, then the commit; or a clean finish on an anchor square with M − 1 marks, a free climb above it with one penny fewer, the commit, the climb backward and one mark for the anchor. Each of the three plays is an upper bound. The lower bound cuts any settle play at the highest square its bottom penny ever reaches, as in Knill's proof of the clean law, and compares the price lists tag by tag.
4. **On trees** whenever reaching the target costs a positive finite number R of marks, the return-mark lower bound W ≥ R + 1 holds on every graph (proved). On complete binary trees it is met at every height from 5 to 43 and at heights 67 and 68 (proved from the book's tree constructions, row T26; computed at heights 5 and 6; replayed move by move at heights 6 to 14; at 36 to 43 a direct play via square 24 and an independent search replay). After the reach, the way back clears the topmost held side root with one mark and undoes the rest free from the bottom up. Up to height 43 this settles W at every room, because S = h + 2 is the only room where reach needs a mark. At heights 44 to 66 the exact cost in minimum room is R + 2, with both ways of splitting the bill attainable. At heights 69 to 133 the exact cost in minimum room is also R + 2. On any graph, W = 0 at unlimited time exactly when the target can be reached with no mark (proved).
5. **When the input must be forgotten too**, an information term appears, one more merge. If the input sits outside the room, the split stays exact: 2 + W (proved). If the input takes a slot, it fails. The input's own wipe also frees a slot and serves as a step of the walk. With three slots and four squares the bill is 3, where information + toll + forgetting with the input held predicts 4 (proved). The exact law is that the least marks, the input's wipe included, are 1 + ⌈(n − 2^(S−1) + 1)⁺/2^(S−2)⌉ (proved; Coq). The input is the first anchor of the book's walk, and wiping it is the walk's first merge round.

## 1. The setting

Fix a finite dependency graph G without self-loops with a target node t that nothing depends on: the strip 1, …, n with target n, or a complete binary tree with target the root. Nodes with no predecessor read the glued input. The room is S. The machine Θ(G, t, S) has states (B, ρ), where B is the set of held nodes, |B| ≤ S, and ρ is a record, *open* or *kept*. Its instructions are as follows. An instruction that cannot act leaves the state alone, as in the book.

- **toggle v**: place v if v is not held, all its predecessors are held and a slot is free; lift v if v is held and all its predecessors are held. This is the book's placement and free lift. It is an involution, so it never merges.
- **wipe v**: lift a held v. Used with a predecessor missing, it is the book's paid lift, a mark. It sends B ∪ {v} and B to the same board, so it merges.
- **commit**: when t is held and ρ is open, set ρ to kept. In the *copy* form the board is unchanged. In the *move* form t leaves the board, and the record now holds the answer outside the room. On a kept record commit does nothing. To see the merge, let B hold t. For copy, (B, open) and (B, kept) both finish at (B, kept). For move, take (B, open) and (B − {t}, kept). Both finish at (B − {t}, kept). Starting with t still on the second board would leave it there, so those two finishes would differ.

The reading is ρ, with open below kept. It never falls. Commit is the only instruction that can raise it, so the toll floor prices commit at one or more. Every instruction that merges two states costs at least one under the book's halving rule. The least prices meeting both rules are toggle 0, wipe 1 and commit 1. The **bill** of a run is its number of wipes plus its number of commits, so it counts the merges the run uses. A wipe with all predecessors held costs a mark where the toggle is free, so optimal runs wipe only as paid lifts. From now on a mark is a paid lift.

**The canonical reading is ρ.** Read a state by the answers it keeps (rows 110f and 110g of the proof map). Suppose t can be reached at all in room S. From any reachable (B, ρ), wipes lead to (∅, ρ), and from there every board reachable from the empty one can be rebuilt. So from an open state every reachable state, open or kept, can still be reached, and an open state keeps only answers that are the same on every reachable state. From a kept state exactly the kept states can be reached, so it keeps the record and nothing more. The canonical reading rises at the commit and nowhere else. A wipe never raises it. The two kinds of merge in this machine are therefore the book's own distinction: a commit settles, a wipe clears the desk.

**The job.** Start at (∅, open) and finish at (∅, kept): the answer is settled and every scratch penny is back in hand. Let bill(S, T) be the least bill of such a run in at most T ticks. Use infinity for the minimum of an empty set. A comparison of finite times presumes feasibility.

Two forgetting costs from Part III are kept for comparison, both on the bare board with no record. F_reach(S, T) is the least marks to first hold t. F_clean(S, T) is the least marks to finish with t held alone, the book's clean finish with the answer kept in a slot.

## 2. The split is exact

**Lemma 1 (normal form; proved).** Any run of the job can be changed, without more ticks or marks, so that its first commit comes immediately after the last placement of t before it. In the move form drop all later moves on t. In the copy form replace them by a single free lift immediately after the commit. There must already have been at least one removal in the copy run because it finished empty.

*Proof.* Let p be the last placement of t before the first commit c. On [p, c] t is held and no move touches it. Nothing depends on t, so commit at p + 1 instead. From then on no other move needs t. In the move form drop every later move on t; each remaining move stays legal, because the board only lost t, which frees a slot and is nobody's predecessor. In the copy form the same argument lets t be lifted right after the commit, free, since its predecessors were held when it was placed. ∎

**Lemma 2 (copy and move; proved).** For every graph and every mark budget, the copy form needs exactly the marks of the move form and exactly one more tick.

*Proof.* Take a move run in normal form: place t, commit. Then replace the commit by "commit, lift t". The lift is free because t's predecessors are still held. That gives a copy run with one more tick. Conversely, take a copy run. By Lemma 1 the commit follows a placement of t. Change it to the move commit and drop the later removal of t, which saves at least one tick and possibly a mark. ∎

Both forms are checked against exact search below. At a fixed deadline write W for move and W_copy for copy. Thus W_copy(S, T + 1) = W(S, T). With unlimited time the mark minima coincide.

**Theorem A (exact split; proved; Coq for both forms).** For every graph, target, room and time,

  bill(S, T) = 1 + W(S, T),

where the bill and W refer to the same form (write bill_copy and W_copy for copy). Minimize M₁ + M₂ over the following pairs of penny plays. One goes from the empty board to a board B with M₁ marks; the other goes from B back to the empty board with M₂ marks. In the copy form B holds t and the run takes T₁ + 1 + T₂ ≤ T ticks. In the move form B omits t, holds its predecessors and has a free slot. The run is "out, place t, commit, back" with T₁ + 2 + T₂ ≤ T.

*Proof.* A finishing run changes ρ, and only a commit does that. For copy, cut at the first commit. Before it is a penny play to a board holding t, with some M₁ marks. For move, first apply Lemma 1 and cut out the placement and its immediately following commit. Those two ticks return the board to B. The preceding play reaches B and the following one leaves from B. After it, delete any further commits: on a kept record they do nothing, and deleting them lowers the bill. What's left is a penny play back to the empty board with some M₂ marks. So the bill is at least 1 + M₁ + M₂ ≥ 1 + W. Conversely, join an optimal pair with a commit for copy, or a placement followed by a commit for move. If there is no such pair the forward construction excludes any successful run. ∎

In Coq (`decomposition/ch22_settle.v`, on the board moves of `monograph/checks/ch22_toll.v`) these are `settle_split` and `settle_glue`, with `commit_merges` for copy. The separate `move_commit_merges` checks the move collision on the total state map.

So **the toll and the forgetting add, and they don't interact**: the toll term is exactly one, independent of S and T, and W is a function of the graph, S and T alone. Everything below is about W. In particular it is about how W differs from F_clean, which is what "the forgetting cost with the output kept" means in Part III.

The [general proof](decomposition/graphs/Sink.v) splits a board into its target bit and everything else. An ordinary move away from the target remains possible at the same price if the target penny disappears. Only the spare room can increase. Thus even the **first** placement suffices. Omit every later touch of the target. For copy, at least one removal was necessary. The proof charges that tick for the immediate free lift. It permits arbitrary ineffective presses at nonnegative prices on the lower-bound side. The converse construction uses none. This also handles a zero deadline or a zero bill.

[Button rules](decomposition/graphs/SinkRules.v) derive the two properties used in the cost and clock proofs. An addition and its reverse use the same neighbourhood and the same room test on the smaller board. The wiping rule can always remove a penny, so a reachable answer can always be handed over given enough time and marks. The finite tests include cycles off the target, unreachable answers and zero slots. If a vertex were its own prerequisite, lifting it could disable the inverse placement. The no-self-loop convention matters to the price of a toggle.

## 3. The forgetting term on any graph

Write R₀ for the least ticks to first place t with no marks, and R for the least marks to place t at all (unlimited time).

**B1 (zero marks; proved; this is Bennett's compute, copy, uncompute).** W(S, T) = 0 exactly when T ≥ 2R₀ for the move form, or 2R₀ + 1 for copy.

*Proof.* With no marks every move is a toggle, so the free board graph is undirected. A zero-mark run in normal form takes d(∅, B) + 2 + d(B, ∅) ticks, and d(∅, B) ≥ R₀ − 1 because one more placement holds t. Equality comes from a fastest reach, stopped just before t, then played backward. ∎

**B2 (the way back needs a mark; proved; Coq for both forms).** If t can't be reached without marks (R ≥ 1), then W(S, ∞) ≥ R + 1.

*Proof.* Take an optimal run in normal form with M₁ marks out and M₂ back. The out part reaches t, so M₁ ≥ R. If M₂ = 0, the way back is all toggles. Played backward it is a free play from the empty board to B, and one more placement holds t with no mark, which contradicts R ≥ 1. So M₂ ≥ 1. ∎

In Coq this is `return_needs_a_mark`.

**B3 (settling after a clean finish; proved).** For move, bill(S, T + 1) ≤ 1 + F_clean(S, T), so W(S, T + 1) ≤ F_clean(S, T). For copy, W_copy(S, T + 2) ≤ F_clean(S, T).

*Proof.* Finish clean with t alone, then make the move commit, which empties the board. Lemma 2 converts that play to copy with one extra tick and no extra marks. The extra tick can be necessary. With one slot and just one square, place the penny. That finishes clean in one tick. Moving it into the record finishes in two. Copying it leaves it on the square, so you need a third tick to lift it. Placement, copy and removal are three distinct instructions, and all three are necessary. ∎

So W lies between "reach, plus one mark for the way back" and "clean". The next two sections show that it meets neither in general.

## 4. The strip, exactly

Here G is the strip 1, …, n, the target is n, and S ≥ 2. Write q = 2^(S−2).

**C1 (the settle wall; proved; Coq).** With unlimited time the least bill is

  1 if n ≤ 2^S − 1, and 2 + ⌈(n − 2^S + 1)/q⌉ otherwise.

Equivalently W = R + [R ≥ 1], with R = ⌈(n − 2^S + 1)⁺/q⌉ the book's reach price (row T4). The farthest square settled with M marks is 2^S − 1 for M ∈ {0, 1}, and 2^S − 1 + (M − 1)q for M ≥ 1. So with bill B ≥ 2 the farthest square is 2^S − 1 + (B − 2)q, and bill 0 settles nothing.

*Proof.* Upper bound on n: by Theorem A, M₁ + M₂ = M. If M₂ = 0, B2's argument puts n within the zero-mark reach, n ≤ 2^S − 1 (row T3 with M = 0). If M₂ ≥ 1, then M₁ ≤ M − 1 and the out part reaches n, so n ≤ 2^S − 1 + (M − 1)q by the book's space-merge law (T3).

The plays: for M = 0, Bennett's ladder out to the tower, then back. For M ≥ 1, the book's walk, which does the ladder and then M − 1 merge rounds that each move the anchor q squares. It ends on the board a ∪ tower(S − 1, a), with a = 2^(S−1) + (M − 1)q, whose top is 2^S − 1 + (M − 1)q. Copy the answer. Play the ladder from a backward, which is free and leaves the anchor alone, and wipe the anchor with one mark. For a square n below the wall, use the fewest rounds that bring n within the free reach of the last anchor, and stop at the first placement of n. Every board met in that round is the anchor plus a free play from it, so the way back is the same. ∎

In Coq, `settle_ceiling`, `settle_attained` and `settle_law` prove the wall for every S ≥ 2 and every bill. `three_pennies` gives 7, 7, 9, 11 for bills 1 to 4.

**C2 (Turing pace; proved).** For S ≥ 2 and n ≥ 1 the fastest possible settle takes 2n ticks (move form), 2n + 1 (copy), and the fastest clean finish takes 2n − 1. At these paces both need exactly

  ⌈(n − S)/(S − 1)⌉ marks for n > S, and none for n ≤ S.

So at Turing pace W equals F_clean and the naive split holds. Compare the book's reach pace (T7), where the free limit is S(S + 1)/2.

*Proof.* To see n you must place all n squares in order at least once. Cleaning leaves n in place and removes the first n − 1 squares. Moving the answer takes another tick. Copying it takes one more still by Lemma 2. These give the three time floors. The play below hits all three.

At the clean or move floor every square is placed exactly once. Count removals only on 1 through n − 1. At square 1 the lift is free. For i ≥ 2 the lift at i is free precisely when i − 1 comes off later. Cut the list 1 through n − 1 just before each paid lift. Within any resulting run j through k the removals go from k down to j. When k + 1 goes on, k is still there, so the whole run is still there. Each run therefore fits in S − 1 slots. With M marks there are at most M + 1 runs, giving n − 1 ≤ (S − 1)(M + 1). If n = 1 there are no such removals. The copy floor inherits the same bound because a copy play gives a move play one tick shorter with no more marks.

Split 1 through n − 1 into consecutive runs of S − 1 squares, shortening the last as needed. Place a run and its successor, then lift the run from the top down. The successor is already the first square of the next run, or n itself. The first run lifts free. Each later run pays only for its bottom square. Stop with n alone, or move it to the record. For copy use Lemma 2 so that the lift of n happens while its support is still present. ∎

**C3 (how far the naive splits are off at unlimited time; proved from C1 and the book's walls).** The book's clean wall gives F_clean(∞) = ⌈(n − 2^(S−1))⁺/q⌉. Then:

- n ≤ 2^(S−1): both are 0.
- 2^(S−1) < n ≤ 2^S − 1: W = 0 while F_clean is 1 or 2. Paying the toll to move the answer off the strip saves the marks the clean finish spends because the answer holds a slot.
- n > 2^S − 1: with x = n − 2^S + 1, F_clean − W = 1 − [x ≡ 1 mod q] for S ≥ 3, and 0 for S = 2.
- Against reach: W − F_reach = [F_reach ≥ 1] always (C1).

The [second proof](decomposition/pace/ChainPace.v) uses the exact time law E. In a clean list there is one 1 and all subsequent entries cost at least 2. The number costing at most 2 is S + M(S−1). Thus the clean time reaches its floor exactly up to that limit. A free reach can take just one tick per square only through S. In E's anchored play, equality therefore requires both a ≤ S + (M−1)(S−1) and n−a ≤ S−1. Adding gives the same limit. The simple runs argument in C2 works independently of E.

**Across time (computed, with the change at square 12 proved).** W(T) is the least marks for the settle within T ticks. Its rows, written marks:ticks where the time drops, against the clean finish (`chain_tables.txt` has every case):

| S | n | reach | clean | settle, move form (copy is +1 tick) | settle bill ∞ | toll + clean ∞ |
|---|---|---|---|---|---|---|
| 2 | 3 | 0:4 | 1:5 | 0:8, 1:6 | 1 | 2 |
| 3 | 7 | 0:13, 1:11 | 2:13 | 0:26, 1:18, 2:14 | 1 | 3 |
| 3 | 9 | 1:17, 2:15 | 3:17 | 2:22, 3:18 | 3 | 4 |
| 4 | 12 | 0:24, 1:20 | 1:35, 2:27, 3:23 | 0:48, 1:34, 2:28, 3:24 | 1 | 2 |
| 4 | 15 | 0:38, 1:30, 2:26 | 2:39, 3:33, 4:29 | 0:76, 1:52, 2:40, 3:34, 4:30 | 1 | 3 |
| 4 | 17 | 1:38, 2:32, 3:30 | 3:41, 4:35, 5:33 | 2:48, 3:42, 4:36, 5:34 | 3 | 4 |

The gap F_clean(T − 1) − W(T) is not monotone in T. For S = 4 and n = 12 it is 1 at T = 34 and 35, 0 from 36 to 47, and 1 from 48 on. With marks the settle is often the clean finish plus the commit tick, but not always. With three slots and seven squares, one mark settles in 18 ticks, and no clean finish with one mark exists.

**E (every time; proved; Coq).** Write R₀(m, p) for the book's least ticks to reach square m with p pennies and no marks, and Cl(a, S, M) for its least ticks to finish clean on square a with at most M marks (the book's price lists, `../algebraic/chains/strip.py`; ∞ where impossible). Then the least ticks to settle n with at most M marks, move form, are

  min( 2R₀(n, S),  Cl(n, S, M) + 1,  min over 1 ≤ a < n of Cl(a, S, M − 1) + 2R₀(n − a, S − 1) + 1 ),

the last term only for M ≥ 1. Copy is one tick more (Lemma 2). Equivalently W(S, T) is the least M for which this is at most T.

*The upper bound is proved.* Each term is a play. The first is B1. The second is B3: the clean finish, then the move commit. The third: finish clean on square a with M − 1 marks. With a held, the squares above it form a strip whose input is a, so S − 1 pennies reach n free in R₀(n − a, S − 1) ticks. Commit, which takes n off. Play the climb backward without its last placement, R₀(n − a, S − 1) − 1 ticks, and wipe a, one mark. That totals Cl(a, S, M − 1) + 2R₀(n − a, S − 1) + 1 ticks and M marks.

*The lower bound is proved.* It rests on the book's two price laws, both in Coq for every S, M and N (`ch22_toll.v`), and on B1. The notation:

- c^S is the clean row for S pennies (row T14). It has 2^(S−1) tags. ĉ^S is the same row with its 1 raised to 2. P_S = c^1 ⊎ … ⊎ c^S pools the rows, and 2X doubles every tag of a list X. Σ_k[X] is the sum of the k cheapest tags of X, or ∞ if X has fewer than k.
- Reach law (T14): R₀(k, S) = Σ_k[P_S]. Clean law (T18): Cl(a, S, M) = Σ_a[c^S ⊎ M·ĉ^(S−1)].
- Shopping: the least of Σ_a[X] + Σ_b[Y] over a + b = k is Σ_k[X ⊎ Y]. Matching: if the tags of Y can be matched one to one with tags of X, each tag of X no dearer than its partner, then Σ_k[X] ≤ Σ_k[Y]. A sub-list is the plainest case.
- Pile facts, from the rule that builds the rows: c^S is c^(S−1) merged with a pile of sums, so c^(S−1) is a sub-list of c^S. Each row has exactly one 1, its cheapest tag. So ĉ^(S−2) is a sub-list of ĉ^(S−1), and Σ_j[ĉ^S] = Σ_j[c^S] + 1 for j ≥ 1.

By shopping, the third term of E is 1 + Σ_n[c^S ⊎ (M − 1)ĉ^(S−1) ⊎ 2P_(S−1)]. Its ends a = 0 and a = n, which shopping lets in, are no better than the first two terms. So, writing Φ(n, S, M) for E's value,

  Φ(n, S, M) = min( 2Σ_n[P_S],  1 + Σ_n[B],  1 + Σ_n[C] ),  B = c^S ⊎ M·ĉ^(S−1),  C = c^S ⊎ (M − 1)ĉ^(S−1) ⊎ 2P_(S−1),

the last only for M ≥ 1. Φ falls as M grows. The proof is by induction on S. With one penny only square 1 settles, in 2 ticks, which is Φ. Let S ≥ 2 and n ≥ 2 (square 1 takes 2 ticks).

*The cut.* The claim proved is stronger: every closed play from the empty board back to it that places n at least once, with at most M marks, takes at least Φ(n, S, M) ticks. A settle run in normal form (Lemma 1) is such a play, its commit counting as the free lift of n right after n's placement. Take such a play. If some board strictly inside it is empty, keep only the closed piece that places n: it is shorter and has no more marks. So every inner board is nonempty. Let m be the largest, over the inner boards, of the lowest held square. Then 1 ≤ m ≤ n. If m = n, some inner board is {n} alone. The play up to it is a clean finish on n with x_A ≤ M marks, so it takes at least Cl(n, S, x_A) ≥ Cl(n, S, M) ticks, and at least one tick follows. That is the second term of Φ. A settle run in normal form never meets this case, since n is lifted right after its placement, beside n − 1. A general closed play can: with two pennies, place 1, place 2, lift 1, wipe 2. So let m ≤ n − 1. Split the moves into low ones (squares ≤ m) and high ones (squares > m).

- The high moves are a closed play on the strip m + 1, …, n with square m as its glued input. Placing m + 1 needed m held in the run, and a lift can only get cheaper. Every inner board holds a low penny, so this play uses at most S − 1 pennies, and it places n, so it is a play of the claim for S − 1 pennies. If it has y marks, then by induction it takes at least Φ(n − m, S − 1, y) ticks.
- The low moves are a closed play on 1, …, m. At the board whose lowest square is m, the low part is {m} alone. Cut there. Part A goes from empty to {m} with x_A marks, which takes at least Cl(m, S, x_A) ticks. Part B goes from {m} back to empty with x_B marks. If x_B = 0, B played backward is a free play to {m}, so it takes at least Cl(m, S, 0) ticks. Otherwise it takes at least one tick.
- The marks add: x_A + x_B + y ≤ M.

If x_B ≥ 1, the run takes at least Cl(m, S, x_A) + 1 + Φ(n − m, S − 1, y) with x_A + y ≤ M − 1. If x_B = 0 and x_A ≥ 1, it takes at least 1 + Cl(m, S, 0) + Φ(n − m, S − 1, y), the same shape with y ≤ M − 1. If x_A = x_B = 0, it takes at least 2Cl(m, S, 0) + Φ(n − m, S − 1, y) with y ≤ M. Since Φ falls in M, two inequalities finish the proof. With d ≥ 1:

  P1. Cl(m, S, x) + 1 + Φ(d, S − 1, y) ≥ Φ(m + d, S, x + y + 1);
  P2. 2Cl(m, S, 0) + Φ(d, S − 1, y) ≥ Φ(m + d, S, y).

Both use D′: Cl(j, k, 0) + 1 ≥ 2R₀(j, k). To see it, finish clean on j with no mark and commit. That is a zero-mark settle, so B1 applies.

*Proof of P1.* Let M′ = x + y + 1 and n = m + d. Take the three forms of Φ(d, S − 1, y) in turn. At S = 2, Φ(d, 1, y) is 2 at d = 1 and ∞ beyond, and every form that exists there gives 2.

- Φ(d, S − 1, y) = 2Σ_d[P_(S−1)]. By shopping the left side is at least 1 + Σ_n[c^S ⊎ x·ĉ^(S−1) ⊎ 2P_(S−1)]. That list is a sub-list of C at M′, so the left side is at least the third term.
- Φ(d, S − 1, y) = 1 + Σ_d[c^(S−1) ⊎ y·ĉ^(S−2)]. Match c^(S−1) with a fresh copy of ĉ^(S−1), tag for tag. Only its 1 turns dearer, by one, and the spare 1 pays for that. Match each ĉ^(S−2) with a fresh ĉ^(S−1). Then everything fits in B at M′ = c^S ⊎ (x + y + 1)ĉ^(S−1), so the left side is at least 1 + Σ_n[B], the second term.
- Φ(d, S − 1, y) = 1 + Σ_d[c^(S−1) ⊎ (y − 1)ĉ^(S−2) ⊎ 2P_(S−2)] with y ≥ 1. Use the same matches, and note that 2P_(S−2) is a sub-list of 2P_(S−1). That puts x + 1 + (y − 1) = M′ − 1 copies of ĉ^(S−1) in C at M′, the third term.

*Proof of P2.* By shopping and the pile facts, the m cheapest tags of c^S are m₁ tags from its copy pile c^(S−1) and m₂ from the rest. Doubled, match the copy-pile part with 2c^(S−1), a sub-list of 2P_(S−1). Match the rest with themselves in c^S, at half price. This leaves c^S's copy pile unused.

- Φ(d, S − 1, y) = 2Σ_d[P_(S−1)]. The left side is at least 2Σ_n[c^S ⊎ P_(S−1)] = 2Σ_n[P_S], the first term.
- Φ(d, S − 1, y) = 1 + Σ_d[c^(S−1) ⊎ y·ĉ^(S−2)]. If y = 0, D′ turns this into the first case. If y ≥ 1, shopping splits off one copy of ĉ^(S−2) taking d₁ tags. By the pile facts and D′, Σ_d₁[ĉ^(S−2)] = Σ_d₁[c^(S−2)] + 1 ≥ 2Σ_d₁[P_(S−2)]. Match c^(S−1) with the unused copy pile of c^S, the other y − 1 copies of ĉ^(S−2) with ĉ^(S−1), and 2P_(S−2) with the unused part of 2P_(S−1), since P_(S−1) = P_(S−2) ⊎ c^(S−1). The left side is at least 1 + Σ_n[C] at y, the third term.
- Φ(d, S − 1, y) = 1 + Σ_d[c^(S−1) ⊎ (y − 1)ĉ^(S−2) ⊎ 2P_(S−2)]. The same matches without D′ give the third term. ∎

So W(S, T) is exactly the least M with Φ(n, S, M) ≤ T, at every S, T and n. In particular the cases M = 1 and M = 2 hold in general. Nothing in the proof relies on a searched value. `verify_E_proof.py` checks each step on its own:

- the pile facts for S ≤ 12;
- the tag form of Φ (3,845 cases);
- P1 (719,180 cases), P2 (102,740) and D′ (4,095);
- the cut bound against `strip_search.cpp`. With opt the searched least time, it checks Φ ≤ min over m of the three case bounds ≤ opt = Φ on 756 (n, S, M) cases with S ≤ 5.

The formula itself agrees with exact search in every case of `verify_chain.py` (76 (n, S) pairs, budgets up to 8) and of `verify_extended.py` (1,602 (n, S, M) triples, S = 2 to 7). The example above is the third shape with a = 4: finish clean on square 4 in 9 ticks, climb three squares with two pennies in 4, commit, come back and wipe, for 9 + 8 + 1 = 18.

## 5. Trees

Here G is the complete binary tree of height h, with the root as target. The facts used are all from the book or the tree notes:

- even with unlimited marks the root needs h + 2 slots (row T26);
- with no marks it needs ρ(h) slots, which is h + 2 for h ≤ 4 and h + 3 for 5 ≤ h ≤ 132 (row T35, [tree-clock.md](tree-clock.md); the reach stock h − 1 + d(h + 1) of Chan, Lauria, Nordström and Vinyals and of Kráľovič);
- the least marks to reach the root in h + 2 slots are μ(h) = 1 at height 5, h − 5 for heights 6 to 35, h − 4 for 36 to 66 and h − 3 for 67 to 133 (row T26);
- a height-j tree finishes clean with no marks in 7 slots at j = 4 and 8 at j = 5 (searched, tree clocks), and in j + 4 slots for 6 ≤ j ≤ 133 (the clean stock j + d(j); the book's appendix uses the same fact);
- a height-five tree finishes clean in 7 slots with 3 marks. The construction below uses 275 moves. The separate clock search in `tree_runs/h5_S7.txt` finds 271.

**T0 (when W is zero; proved, any graph).** W(S, ∞) = 0 exactly when the target can be reached with no mark. If R = 0, reach and play it backward (B1). If R ≥ 1, B2 gives W ≥ 2. On the tree, R ≥ 1 exactly when h + 2 ≤ S < ρ(h). Up to height 132 that is the single room S = h + 2 at heights 5 and up, where R = μ(h).

**T1 (the tree return).** With S = h + 2, W(∞) = μ(h) + 1 for 5 ≤ h ≤ 43 and for h = 67 and 68. T0 handles the extra room case. The [written proof in both editions](../../monograph/tree_home.tex) uses no search for strip boards.

*Proof.* Make a copy when the root is held. Since μ is positive, reversing a free return would contradict the reach floor. So at least one more mark is needed. On the way up follow the right edge from the root down to a foot of height f. Leave the root of each left branch L_i held, i = h − 1 down to f. With h − 1 − i earlier roots held, i + 3 slots are available. Clean for one mark at i ≥ 6, free at 4 or 5. The f + 2 slots still available suffice to clean the foot as follows.

- For f = 4 spend one mark in six slots, using the height-four construction of T26.
- For f = 5 clean its left child free in seven slots and hold its root. Clean the other child in six for one mark. Place the foot and wipe the two children. That is three marks. The actual word in [TreeHome.v](decomposition/TreeHome.v) replays those 275 moves, then lifts the play into an arbitrary surrounding tree with disjoint occupied vertices.

Each step up from the foot has its side input held. That leaves a strip of h − f squares with f + 1 spares. With f = 4 through height 35 or f = 5 through height 68 this fits the free reach of 31 or 63. Copy the answer and play the climb backwards. Wipe the topmost side root L_(h−1). Now the foot can come off by reversing a free clean with f + 3 pennies. Remove the remaining side roots from the bottom up. While removing L_i, exactly h − 2 − i higher roots remain, leaving i + 4 pennies for its free clean in reverse. Count the outward marks. For f = 4 it is 1 + max(0, h − 6), attaining μ through 35. For f = 5 it is h − 3, attaining μ at 67 and 68. The return costs one in either case.

**Heights 36 through 43.** Start as for f = 4. The strip length N = h − 4 lies between 32 and 39. Clean to 16 free with five pennies and then to 24 free with four, taking 16 as the new input. Wipe 16. Four pennies reach the remaining N − 24 ≤ 15 squares free. Copy the root. The bill so far is h − 4 wipes. Reverse just this last leg, leaving 24 alone above the foot. Wipe L_(h−1). Its only customer is square N, strictly higher than 24. Including the penny on 24 we have six climbing pennies. With six the free clean length is 32. Reverse a free clean to 24. No move needs the missing side root. Undo the foot and remaining branches as before. ∎

**Checks and dependencies.** `TreeHome.return_bounds` constructs the outward and return moves on the very same heap board for every height 5–133. `both_floors` proves the general h − 5 floor, the separate height-five case and the unavoidable return mark. `low_exact` gives the matching bills through 35. The sharper lower bound for 36 now follows in Coq from the strip above the foot. At height 67, the proof below accounts for one more mark that could be spent either in a branch or higher up. `Jump.both_legs` puts the outward and return floors on the same board as the matching play.

The original `strip_return.cpp` experiment is an independent cross-check. It searches for a board X with N − 1 held using at most four pennies that fits both the outward and free rebuilding budgets. It finds one X at 39, then 4, 15, 33, 61 and 98 at 38 down to 34. `tree_stack_return.py` replays these alternative plays on the tree, expanding small subtrees. `tests/test_tree_home.py` checks the direct construction on all eight strips with heap indices and replays both foot choices move by move through height ten.

**Heights 44 through 66.** In h + 2 slots we have W = μ(h) + 2. Both splits work. Use the height-five foot to pay μ + 1 out and one home. To pay μ out and two home, use the height-four foot. Place 31, wipe its side input, undo the climb to 30. Five slots suffice for the remaining 9 to 31 steps. Copy and undo those steps, then wipe 31 and the highest side root. The free clean constructions undo each remaining tree in reverse order, skipping the absent side. [TwoHome.v](decomposition/stem/TwoHome.v) proves the skip and both legs of this second play. [Why a second mark is necessary](#one-obstruction-on-the-way-home) covers arbitrary plays, including interleaving.

**Heights 69 through 133.** The height-six foot costs three marks in eight slots. The side roots cost h − 6, for μ(h) = h − 3 out. Wipe the highest side root and the foot. The height-six side comes off free in ten slots, each higher side of height i in i + 4. This gives W ≤ μ + 2. Wiping only the highest side root would leave nine slots to undo the foot, one too few for that free clean. To exclude every cheaper handoff, use the [third-mark proof](decomposition/higher/README.md) below. Above 133 the outward price itself needs more work.

**Exact search (computed).** `settle_tree.cpp` adapts the tree search `../tree_marks/pm4.cpp`, which works on boards up to child swaps. For each budget it finds the least ticks to every board with paid lifts, and separately with paid drops, the reverse of a paid lift. It combines them by Theorem A and Lemma 1. Heights 2 and 3 are cross-checked against the plain search in `settle.py`. Least ticks for 0, 1, 2, … marks:

| h | S | reach | clean | settle (move) | marks: reach / settle / clean |
|---|---|---|---|---|---|
| 4 | 6 | 84, 68, 64, 60 | –, 115, 99, 83 | 168, 114, 98, 84 | 0 / 0 / 1 |
| 4 | 7 | 63, 59, 55 | 155, 97, 85 | 126, 98, 86 | 0 / 0 / 0 |
| 5 | 7 | –, 241, 183, 167 | –, –, –, 271 | –, –, 318, 260 | 1 / 2 / 3 |
| 5 | 8 | 190, 168, 156, 144 | 429, 265, 219, 197 | 380, 262, 220, 198 | 0 / 0 / 0 |
| 6 | 8 | –, 672, 508, 450 | –, –, –, 753 | –, –, 868, 704 | 1 / 2 / 3 |

The reach and clean columns agree with the book (T22, T35) and with `../tree_marks/frontiers.txt`. In every row B1 holds (settle with no marks takes twice the reach time), B2 holds with equality (settle marks = reach marks + 1 when reach needs a mark), and B3 holds. At heights 5 and 6 at the least room, the settle-and-clear job needs 2 marks where the clean finish needs 3, so the true bill is 3, against 4 for toll + clean cost. Heights 2 to 4 at every room need no mark (h + 2 is already the zero-mark room), and so do heights 5 and 6 from 8 and 9 slots on, by T0.

## 6. Why the naive split fails, and the corrected law

The naive conjecture was least bill = toll + F_clean. Theorem A shows the true forgetting term is W, and the two differ for one reason. **In the clean finish the kept answer takes up a slot, and in the settled job it doesn't.** The toll is paid exactly once either way. What it buys is the answer's removal from the room, which is why W follows the reach law rather than the clean law. Reach is not quite free to undo either: past the free wall, the way back costs one mark that reach never pays.

The corrected law on the strip (proved):

  least merges(S, ∞) = 1 [toll] + F_reach(S, ∞) + [F_reach(S, ∞) ≥ 1] [return mark],

and at Turing pace least merges = 1 + F_clean. Both hold exactly. At every T, F_reach(S, T) ≤ W(S, T) ≤ F_clean(S, T − 1), since the out part is a reach (and B3 gives the upper bound). At every pace in between, law E (proved) gives W from the book's price lists, as the best of three plays. Settling after a clean finish (the clean law) and settling from a lone anchor (the reach law plus one mark) are two of them, and Bennett's zero-mark loop is the third.

## 7. When the input must be forgotten too

Up to now the glued input stays. Suppose instead the job must also wipe the input, as information distance asks when only the output may remain (Bennett, Gács, Li, Vitányi and Zurek, IEEE Trans. Inf. Theory 44, 1998). In the penny game the input can never be rebuilt, so its wipe is always a mark. In the underlying registers it is a real loss of information whenever the computed function isn't one to one. This is the information term.

**D1 (input outside the room).** With one extra tick for erasing the input, the least bill is 2 + W, where W uses the original deadline. *Proof.* Delete the input wipe. It was necessary and only one effective wipe was possible. Keep the input instead. Any later wipe is still legal at its old price even if the new position also allows a free lift. Every later placement is still enabled. The room is unaffected. Conversely, append the input wipe to the original play. This gives the equivalence at every deadline for either form of the sign. ∎

**D2 (input inside the room: the split fails; proved by example).** Let the input occupy one of the S slots, from which it can only be wiped. The natural additive prediction is information + toll + forgetting with the input held throughout, 1 + 1 + W(n, S − 1). With S = 3 and n = 4 this is 1 + 1 + 2 = 4, using C1 with two slots. Yet a run with bill 3 exists:

place 1, place 2, lift 1 (beside the input), wipe the input (mark), place 3, place 4, commit (move), lift 3 (beside 2), wipe 2 (mark).

The input's wipe does two jobs: it destroys the information and it frees the slot the walk needs.

**D3 (input inside the room: the law; proved; Coq).** With the input in the room, the least marks of the settle-and-forget job, the input's wipe included, are

  1 + ⌈(n − 2^(S−1) + 1)⁺/2^(S−2)⌉,

so the least bill is one more. Equivalently, bill 1 settles nothing and bill B ≥ 2 settles exactly the squares up to 2^(S−1) − 1 + (B − 2)·2^(S−2).

*Proof.* Put the input on square A of a long strip and the squares 1, 2, … on A + 1, A + 2, …. The game with the input in the room is then the book's strip game started from the lone penny A. Square A + 1 needs A, as square 1 needs the input. A can never come back, because A − 1 is never held. Lifting A is always a merge, the input's wipe. So the input is an anchor that comes for free at the start.

Ceiling: take A ≥ 2^S. By Theorem A a bill B play has M₁ marks out and M₂ back with 1 + M₁ + M₂ ≤ B. The way back needs a mark: a free way back, played backward, would reach A + n from the empty board with no mark, and A + n is beyond the free wall 2^S − 1. The wall number from the proof of the book's space-merge law (row T3, `ch22_toll.v`) is unchanged by free moves and rises by at most 2^(S−2) at a merge. A lone penny at A > 2^(S−1) has wall A + 2^(S−1) − 1, so the out part reaches no square beyond A + 2^(S−1) − 1 + M₁·2^(S−2), with M₁ ≤ B − 2. The bound holds even for plays that also use the squares under A.

The plays: from A, the ladder with the other S − 1 pennies reaches A + 2^(S−1) − 1 free. Then come B − 2 of the book's merge rounds, each moving the anchor 2^(S−2) squares for one mark; the first of them wipes the input. Copy the answer, play the ladder backward to the anchor and wipe it. For every smaller positive n, move the anchor only while n is more than 2^(S−1) − 1 steps away. Each time finish clean 2^(S−2) beyond the current anchor using the S−1 remaining slots and no wipes. Pay one wipe to release the old anchor. When the remainder is within free reach, reach the answer with S−1 pennies, copy, reverse the free trip and wipe the last anchor. Neither a placement of the input nor any use of a square below it is needed. The move form has the same minimum by Lemma 2. The shifted-strip ceiling holds even for the larger class of unrestricted plays in the lower bound. ∎

Against 1 + W(n, S − 1) the advantage grows linearly in n, because each mark then buys 2^(S−2) squares instead of 2^(S−3). Against the glued input, the input in the room costs exactly two more marks beyond 2^S − 1. In `ch22_settle.v` these are `input_ceiling`, `input_attained` and `input_law`. `verify_chain.py` (S ≤ 4, n ≤ 11) and `verify_extended.py` (S ≤ 6, n ≤ 63) confirm the law by exact search.

## 8. Other instruction sets and the large-resource limit

The toll term doesn't depend on the instruction set. It is one per settled answer, forced by the toll floor and the merge that No Free Insight attaches to it. The forgetting term does depend on it. With Ben-Or and Cleve's register programs ([algebra against pennies](algebraic/README.md), [on chains](algebraic/chains/README.md)) the scratch is cleared with no erasure in constant room at polynomial time, so W = 0 where every penny play pays marks, and the bill is the toll alone. With unlimited room and time W = 0 in the penny game too (B1). The bill is then the toll, plus the information term if the input must go. That is the finite, mark-counting analogue of the information-distance picture, where only the irreducible information cost survives. Units differ: marks count merging steps, while the halving rule would price a wipe by the size of what it merges. Bits are not treated here.

## 9. Status

| Claim | Status | Where checked |
|---|---|---|
| A. bill = 1 + W, any graph, any S, T | proved in Coq | `exact_pair`, `exact_normal`, `zero_bill` |
| Lemma 2. copy = move marks, +1 tick | proved in Coq | `copy_offset`, `graph_offset` |
| B1. zero-mark settle time 2R₀ (2R₀ + 1) | proved in Coq | `free_clock`, `graph_clock` |
| B2. W(∞) ≥ R + 1 when R ≥ 1, any graph | proved in Coq | `paid_return`, `return_needs_a_mark` |
| B3. W(T + 1) ≤ F_clean(T), W_copy(T + 2) ≤ F_clean(T) | proved in Coq | `clean_handoff` |
| C1. strip settle wall, every S ≥ 2, every bill | proved; Coq; computed | `settle_law`; `verify_chain.py` |
| C2. Turing-pace marks max(0, ⌈(n − S)/(S − 1)⌉) for settle and clean | proved in Coq | `clocks`, `common_threshold`, `rounded` |
| C3. gap formulas at T = ∞ | proved in Coq | `all_deadlines`, `least_charges`, `gap`, `change_twice` |
| E. settle time at every T = best of three plays from the price lists | proved; Coq (every S, M and n, move and copy forms, on T14 and T18); lemmas and the cut bound checked; computed (every searched case, S ≤ 7) | `settle_time_law`, `settle_within`, `round_trip_floor`, `round_trip_plays`; `verify_E_proof.py`, `verify_chain.py`, `verify_extended.py` |
| T0. W(∞) = 0 iff the target is reachable with no mark, any graph | proved in Coq | `free_ever`, `possible` |
| Trees: W(∞) = R + 1 at heights 5 and 6 (7 and 8 slots) | computed | `tree_runs/`, `verify_tree.py` |
| T1. Trees: W(∞) = μ(h) + 1 at S = h + 2, heights 5 to 35, 67, 68 | exact in Coq in both ranges | `TreeHome.v`, `Jump.both_legs`, `tree_return.py` |
| T1. Trees: the same at heights 36 to 43 | proved in Coq with the post at 24 | `FirstJump.return_through_43`, `tree_stack_return.py` |
| Trees: W(∞) at heights 44 to 66 | μ + 2 with both optimal splits in minimum room | `ReturnGap.both_routes` |
| Trees: W(∞) at heights 69 to 133 | μ + 2 in minimum room, attained with μ out and two home | `TallReturn.tall_return` |
| D1. input outside the room: 2 + W | proved in Coq | `OutsideInput.deadline` |
| D2. input in the room: split fails (S = 3, n = 4) | proved in Coq | `input_example`, nine presses and the lower bound |
| D3. in-room law 1 + ⌈(n − 2^(S−1) + 1)⁺/2^(S−2)⌉ | proved; Coq; computed (S ≤ 6, n ≤ 63) | `input_law`, `exact_input`, `verify_extended.py` |

The Coq file sits beside the scripts rather than in `monograph/checks/`. It imports `ch22_toll.v` for the strip moves, the space-merge law, the play-cutting lemmas and the two price laws with their recipes, and the book's harness compiles each file in `monograph/checks/` on its own. The book doesn't print these claims, so no proof-map row applies. Its 24 reported theorems print "Closed under the global context".

Fourteen of the 24 are claim E. `three_plays n s M T` says T is one of the three times of formula E, with R₀ and Cl read off the book's price lists (`R0_is_the_free_reach_time` and `Cl_is_the_clean_time` restate T14 and T18 under those names). `round_trip_floor` is the cut: every strip play from the empty board back to it that places n, with at most M marks, takes at least the time of one of the three plays. `round_trip_plays` builds the three plays on the squares 1, …, n. `settle_time_floor` and `settle_time_plays` carry both to settle runs with the record, `settle_within` is E as stated (n is settled with at most M marks within T ticks exactly when one of the three plays takes at most T), and `settle_time_law` says the least settle time is the least of the three. The `_copy` versions give one tick more, and `no_mark_settle_time` is B1 on the strip. All hold for every S, M and n, and the floors also cover runs that use squares above n. The Coq proof follows the cut of Section 4 with two changes. It treats the cut square m = n as well: a closed play can pass through the board {n} alone, which is a clean finish on n, and the second play covers it. And it proves P1, P2 and D′ on the book's recipes (`anchor_paid`, `anchor_free`, `clean_and_one_covers_the_loop`) rather than on price tags, so the pile facts and the tag form of Φ are not needed.

### How to check both jumps

[TreePrices.v](decomposition/TreePrices.v) gives the upper prices through 133.
Its `price_reduction` makes both lower bounds precise. Can a
play have the root and one free slot at height 35 for 30 marks, or at height
66 for 62? Excluding both is equivalent to all the stated outward prices.
One answer alone would leave the other open.

For the first jump, [StemProof.v](decomposition/stem/StemProof.v) excludes
the last square on the height-five tree with 31 unary steps above it, in
seven slots for at most one mark. Positions 100 to 130 name those steps.
The table numbers them 21 to 51 after the 21 cells of the folded triangle.
[Projection.v](decomposition/stem/Projection.v) keeps all 31 steps separate
and proves that folding cannot cost more. The Python reader proposes two
sets of boards by sharing repeated branches of a yes/no test. The proof
uses only the start, preservation under each move, and exclusion of the
last square. Neither the table's completeness nor the optimality of its
individual prices is assumed. The rest of the proof transfers that obstruction to the original tree.

[Cut.v](decomposition/stem/Cut.v) preserves the actual child board at the
cut. At child height five it removes a slot. At six and above it also
removes at least one mark. [Track.v](decomposition/stem/Track.v) represents
the upper squares by a list, nearest first. A free move of the parent
flips the first entry. All later moves still fit because its sibling
cannot empty. [Bridge.v](decomposition/stem/Bridge.v) repeats this cut.
[Layout.v](decomposition/stem/Layout.v) translates the list back into
moves on numbered squares and checks both their charges and the available
slots. [FirstJump.v](decomposition/stem/FirstJump.v) proves the first
exclusion, the outward minima through 66, and both legs through 43
starting at five.

There is also a shorter check on the last two pennies of the foot.
Suppose the height-five root has been reached in seven slots for one
mark. No free continuation can leave the root alone. The board with just
the root fails both membership tests above. Could the play leave some
other lone penny? Fold its position into the triangle. Every such single
penny passes the zero-mark test. Reverse the free continuation. This
would take the folded board to the root while remaining in the zero-mark
set, which excludes the root. Reversing from empty fails for the same
reason. [Residue.v](decomposition/stem/Residue.v) checks both tests. This
argument needs no table indexed by the history of visits to the root.

[Retained.v](decomposition/stem/Retained.v) gives a count for any height
`h ≥ 5` reached for at most `1 + max(0, h − 6)` marks. Every free
continuation leaves at least `h − 3` pennies down. Each cut above the foot
keeps one more sibling occupied. It also proves that a free continuation
on an initially empty strip of length `n` cannot reach the end unless
`h + n ≤ 35` at that price. For a longer strip, stop just before the first
use of the last square and repeat until only 31 squares above the foot
remain. This contradicts the first obstruction.

At the second jump a cheaper play would give a height-35 tree under
32 squares, with 37 slots and 31 marks. Only 30 marks are forced before
the first visit. Where could that extra mark go?

[Mixed.v](decomposition/stem/Mixed.v) allows payment in either the
remaining tree or the strip. [Release.v](decomposition/stem/Release.v)
follows the play until the sibling empties or the goal is reached.
If the sibling empties, the extra mark has gone there. All remaining
moves must be free. [Signals.v](decomposition/stem/Signals.v) uses the
first obstruction to show that the top 32 squares are then bare.
[Anchor.v](decomposition/stem/Anchor.v) and
[Five.v](decomposition/stem/Five.v) account for what stays below. The
retained child and a penny lower down leave at most five slots for those
32 squares. Five slots can reach only 31 for free. So at each cut we can
keep following the child. [Second.v](decomposition/stem/Second.v) ends
with 62 squares over a height-five tree, seven slots and two marks.

[LongLayout.v](decomposition/stem/LongLayout.v) stops at the first
visit to square 47. Fold the tree as before. The new table shows just
the first 15 triangle cells and all 47 squares. Placing or freely lifting
one of the five lowest visible cells needs two children hidden from
view. They occupy two of the seven slots. [StepProof.v](decomposition/stem/StepProof.v)
checks this deduction and the projection of each kind of move.
[Double.v](decomposition/stem/Double.v) checks that the three sets of
boards contain their free successors and that paid lifts from the
first two sets land in the next. [Jump.v](decomposition/stem/Jump.v)
checks the start and the missing square 47, then carries the exclusion
back to the original tree. Its `last_penny` gives the minimum room,
a play at the stated price and a lower bound for every play in that room.
The return at heights 44–66 needs a second argument below. The third-mark proof extends the lower bound to 69–133.

[TreeLaw.v](decomposition/stem/TreeLaw.v) keeps the unbounded statements
separate. For any play that reaches a parent, it produces a play on
the child at no greater cost. From child height six on, the child play
saves at least one mark. So each higher level keeps the increase already
forced at 36 or 67. The matching upper prices run through 133. With one
extra slot, the different job of leaving only the root costs exactly
one mark from 6 through 132.

### Why a shared check works

Two boards can differ at the top of the strip and still face the same
questions about the remaining squares. Give their shared decision the
*least* number of pennies already spoken for on any route to it. This
leaves the most possible room. A move allowed with fewer slots is still
covered. [Shared.v](decomposition/stem/Shared.v) checks the bound at the
start and on each edge. Each square comes before its supports, so testing
a later move leaves the earlier answers unchanged. For a move at this
square, check its two permitted directions against the remaining tests.
An omitted question is put back with identical answers on either side.
Coq checks the numbering before taking an edge directly. The conclusion
is the very same preservation test used for the short strip.

### One obstruction on the way home

Use a height-five tree and number the strip above it starting at 1.
Reach any square from 39 through 47 with seven pennies for at most two
marks. Now give the player an eighth penny. Even if we let them leave
the tree in any condition, they cannot empty the strip for free.

Here is how to check the finite step. For each of the three sets in
the long table, take any board with a penny on one of those nine
squares. Cover every strip penny. The fifteen visible answers below
must pass the zero-mark test with the strip bare.
[Footprint.v](decomposition/stem/Footprint.v) checks the implication
by following both answers at every question, counting the occupied
squares and reading a blank for each strip answer in the second test.
[StripLock.v](decomposition/stem/StripLock.v) checks that the zero-mark
set with the strip bare excludes the root.

As long as the strip holds even one penny, at most seven are available
below it. So every free move on the tree preserves that zero-mark test.
To take the last strip penny off for free, it must be on square 1.
Any higher square would need a second strip penny beneath it. But
square 1 needs the root we just excluded.
[Unfold.v](decomposition/stem/Unfold.v) folds both legs, starting the
second on the image of the first leg's actual finish. Every strip
square keeps its own number. This proves the obstruction on the
unfolded tree with the strip attached. Of 1,194,200 rows, 7,472 trigger
the test. Their twelve visible patterns all pass. Including square 38
adds a failure, pattern 6, the two children of the root.

### Why this covers every play at heights 44 through 66

Start with the [proof shared by both editions](../../monograph/tree_home.tex).
Here is how the checks join up.

1. [CleanFloor](decomposition/stem/CleanFloor.v) counts the two child
   wipes after the last root placement. [LastPeak](decomposition/stem/LastPeak.v)
   locates the lone root opposite the crowded branch.
   [PriceCut](decomposition/stem/PriceCut.v) preserves its free history
   if covering that branch removes only one mark.
2. [ReturnGap](decomposition/stem/ReturnGap.v) puts the one allowed return
   mark in the hidden branch. The visible part must therefore come back
   free with one spare. The photograph is unchanged on every visible cell.
3. [Stranded](decomposition/stem/Stranded.v) shows why losing either
   support while the strip is occupied prevents a free return even with
   the spare. [ForwardCut](decomposition/stem/ForwardCut.v) and
   [BackCut](decomposition/stem/BackCut.v) project the moves in each direction.
4. [TripCut](decomposition/stem/TripCut.v) shortens the tree and lengthens
   the strip. Losing a second outward mark would contradict the first
   price jump. [ReturnEnd](decomposition/stem/ReturnEnd.v) repeats this
   down to five and uses the obstruction above. The conclusion
   `both_routes` combines necessity with both matching plays.

### Why 69 through 133 cost two extra marks

[The reduction and last mark](decomposition/higher/README.md) pass the
photograph down to height five. The strip above it must reach square 64 or
higher and still admit a free return with one extra slot. Look just before
the third paid lift in the folded game. The old table covers every such
board. Deleting any one penny, including one outside the recorded cells,
leaves either a strip reachable free in six slots or a foot on the zero-mark
list. In the first case the strip can reach only 63 while the foot occupies
a slot. In the second the last strip penny cannot be lifted even with the
extra return slot. The full argument keeps these alternatives together at
every subsequent free step. This proves W = μ + 2 in minimum room.

## Reproduce

Run `python3 research/uncomputation/decomposition/check_tree.py` from the
project root for a fresh build and kernel replay of the tree bounds and
both stem tables. The longer check includes more than a million rows. Run `python3 -m pytest -q tests/test_tree_home.py` to
check both legs, the diagram encoding and malformed-table rejection.

From the project root, run `python3 research/uncomputation/decomposition/graphs/check_sink.py` and `python3 -m pytest -q tests/test_sink.py` for the graph proofs and small-board comparisons. Run `python3 research/uncomputation/decomposition/pace/check_pace.py` for the strip proofs, rebuilding T14, T18 and E from source.

From `research/uncomputation/decomposition/`:

```sh
python3 verify_chain.py      # strip: L2, B1, C1, C2, B3, D2, D3, E on 76 (n, S) cases; writes chain_tables.txt (half a minute)
python3 verify_extended.py   # strip: D3 and C1 for S <= 6, n <= 63; E on 1,602 timed cases; writes extended_tables.txt (about a minute on 4 cores)
python3 tree_return.py 5 14          # trees: T1's plays, height-four foot, replayed move by move (seconds)
python3 tree_return.py 7 12 foot5    # trees: the height-five foot's way back
python3 tree_stack_return.py         # trees: T1 at heights 36 to 43; builds strip_return.cpp in a temp dir (15 seconds)
python3 verify_E_proof.py            # strip: the lemmas of E's lower bound and the cut bound against strip_search (seconds)
python3 verify_tree.py       # trees: heights 2 to 4 fresh, 5 and 6 from tree_runs/ (a few minutes)
sh check_coq.sh              # Coq: compiles ch22_toll.v (about five minutes) and ch22_settle.v
g++ -O2 -fopenmp -o settle_tree settle_tree.cpp
./settle_tree 5 7 20      # about 2.5 minutes on 4 cores
./settle_tree 6 8 3       # about 25 minutes, 13.2 million boards
```

`settle.py` is the plain search: boards, the record and marks, for the reach, clean, copy and move goals, with the input in the room as an option. `strip_search.cpp` is the same search in C++, built by `verify_extended.py`: a 0-1 search for the least marks at unlimited time, and a layered search for the least ticks with each budget. `verify_chain.py` also checks the reach and clean columns against the book's price lists in `../algebraic/chains/strip.py`. `strip_return.cpp` is the strip part of T1 at heights 36 to 43: `strip_return 5 30 41` counts the usable boards X for each N, and `strip_return 5 N` prints a climb to one and its free build, which `tree_stack_return.py` replays on the tree.
