(* Every mark comparison whose middle time meets its group floor.

   On the tree with n sites, in a room of s, write
     F(m) = 4n - 1 + 2m - 2(m+1)s.
   With m marks the m + 1 groups hold every site once and each marked
   site twice, so their shortages sum to at least n + m - (m+1)s, and
   every clean play with at most m marks takes at least F(m) moves
   (marks_floor, from the group bound of Zones.v). F drops by the same
   2(s - 1) at every mark, so wherever the middle time t(m+1) equals
   F(m+1), the floors at m and m + 2 give
     t(m+1) - t(m+2) <= t(m) - t(m+1)            (comparison_at).

   The middle time meets its floor along a left spine (spine_step):
   clean the left child with m marks at its floor, visit the right child
   at its floor in two fewer places, place the parent, pay to lift the
   left child, and undo the visit (HalfRoom.splice2). The bottom of the
   spine is an unmarked clean play at its floor, built from two first
   visits (SmallRoom.clean_floor_from). So proved first-visit floors at
   the heights of the spine give the comparison at the top
   (comparison_from_floors), and the floors of ReachSplit.v and
   VisitBridge.v give it in explicit ranges of rooms at every height
   and budget (comparison_small). *)
From Coq Require Import Arith Lia List Bool.
Require Import ch22_toll Gap Zones Frontier Splice Diminish ReachRoom ReachSplit HalfRoom SmallRoom.
Import ListNotations LastPenny Graft.

(* ---------- The group floor at every budget ---------- *)
Section Groups.
Variable s : nat.

Lemma marks_bound h m : 1 <= s -> bound s h m (2^(S h) - 1 + m - S m * s).
Proof.
 intros S1 a k x M A. pose proof (balance s _ _ _ _ M) as B.
 set (P := 2^(S h)) in *.
 assert (G:a*s + m <= m*s + a).
 { replace m with (a + (m-a)) by lia. nia. }
 nia.
Qed.

Theorem marks_floor h m w k : 1 <= s -> k <= m ->
 gplay (tpreds h) s [] w k [1] ->
 2*(2^(S h)-1)-1 + 2*(2^(S h)-1+m-S m*s) <= length w.
Proof.
 intros S1 K P. apply (tree_gap s h k w P).
 intros a kk x R Q. exact (marks_bound h m S1 a kk x R ltac:(lia)).
Qed.
End Groups.

(* A clean play with exactly m marks at the floor F(m). *)
Definition kfloor h s m := exists w, gplay (tpreds h) s [] w m [1] /\
 length w + 2*(S m * s) = 4*(2^(S h)-1) - 1 + 2*m.

(* ---------- The comparison wherever the middle time meets its floor ---------- *)
Theorem comparison_at h s m t0 t1 t2 : 1 <= s -> kfloor (S h) s (S m) ->
 least h s m t0 -> least h s (S m) t1 -> least h s (S (S m)) t2 ->
 t1 - t2 <= t0 - t1.
Proof.
 intros S1 (w&P&Lw) [(w0&k0&P0&K0&<-) _] [(w1&k1&P1&K1&<-) M1] [(w2&k2&P2&K2&<-) M2].
 pose proof (M1 w (S m) P (le_n _)) as U.
 pose proof (M2 w1 k1 P1 ltac:(lia)) as D.
 pose proof (marks_floor s (S h) m w0 k0 S1 K0 P0) as F0.
 pose proof (marks_floor s (S h) (S (S m)) w2 k2 S1 K2 P2) as F2.
 set (n := 2^(S (S h))-1) in *.
 assert (n3:3<=n) by (unfold n; rewrite !Nat.pow_succ_r'; pose proof (Nat.pow_nonzero 2 h ltac:(lia)); lia).
 assert (E1:S m * s = s + m*s) by ring.
 assert (E2:S (S m) * s = 2*s + m*s) by ring.
 assert (E3:S (S (S m)) * s = 3*s + m*s) by ring.
 rewrite E1 in F0. rewrite E2 in Lw. rewrite E3 in F2.
 generalize dependent (m*s). intros. lia.
Qed.

(* ---------- The left spine ---------- *)
Lemma spine_step h s m : 0 < h -> 3 <= s -> s - 2 <= 2^(S h) - 1 ->
 kfloor h s m -> rfloor h (s-2) -> kfloor (S h) s (S m).
Proof.
 intros H S3 U (L&PL&LL) (R&B&PR&I&LR).
 assert (E1:s = S (S (s-2))) by lia.
 assert (PR':gplay (tpreds h) (S (s-2)) [] R 0 B)
   by (apply (Crown.more_room _ (s-2));[lia|exact PR]).
 assert (J:length B <= s-2) by exact (gplay_within _ _ _ _ _ _ PR ltac:(cbn;lia)).
 pose proof (TwoGuards.tidy_run _ _ _ _ _ _ PR' (empty_ok h)) as [N T].
 destruct (gplay_back _ _ _ _ _ _ PR' eq_refl (empty_ok _) ltac:(simpl;lia) B N (sameb_refl _))
  as (G&C&PG&LG&NC).
 destruct C as [|x C];[|specialize (NC x);simpl in NC;tauto].
 rewrite E1 in PL.
 destruct (splice2 h (s-2) L m R 0 B G 0 H PL PR' I J PG) as (w&W&LW).
 rewrite <-E1 in W. exists w. split.
 - replace (S m) with (m+0+0+1) by lia. exact W.
 - rewrite LW, LG, LR.
   assert (P2:2^(S (S h)) = 2*2^(S h)) by apply Nat.pow_succ_r'.
   pose proof (Nat.pow_nonzero 2 (S h) ltac:(lia)).
   assert (E2:S (S m) * s = s + S m * s) by ring.
   rewrite P2, E2. generalize dependent (S m * s). intros. lia.
Qed.

(* An unmarked clean play at its floor, from two first visits one height down. *)
Lemma kfloor_base h f s : 1 <= s -> rfloor h f -> rfloor h (s-1-f) -> f <= s-1 ->
 f <= 2^(S h)-1 -> s-1-f <= 2^(S h)-1 -> kfloor (S h) s 0.
Proof.
 intros S1 F1 F2 F U1 U2.
 destruct (clean_floor_from h f s F1 F2 F ltac:(lia) U1 U2) as (L&P&LL).
 exists L. split;[exact P|]. rewrite LL.
 assert (P2:2^(S (S h)) = 2*2^(S h)) by apply Nat.pow_succ_r'.
 pose proof (Nat.pow_nonzero 2 (S h) ltac:(lia)). rewrite P2. lia.
Qed.

(* Climbing the spine: m splices above an unmarked base. *)
Theorem spine h s m : 3 <= s -> kfloor (S h) s 0 ->
 (forall j, j < m -> rfloor (S h + j) (s-2) /\ s - 2 <= 2^(S (S h + j)) - 1) ->
 kfloor (S h + m) s m.
Proof.
 intros S3 K0. induction m as [|m IH]; intro R.
 - rewrite Nat.add_0_r. exact K0.
 - destruct (R m ltac:(lia)) as [Rm Um].
   replace (S h + S m) with (S (S h + m)) by lia.
   apply spine_step;[lia|lia|exact Um| |exact Rm].
   apply IH. intros j J. apply R. lia.
Qed.

(* ---------- From first-visit floors to the comparison ---------- *)
Theorem comparison_from_floors h f s m t0 t1 t2 : 3 <= s ->
 rfloor h f -> rfloor h (s-1-f) -> f <= s-1 ->
 f <= 2^(S h)-1 -> s-1-f <= 2^(S h)-1 ->
 (forall j, j <= m -> rfloor (S h + j) (s-2) /\ s - 2 <= 2^(S (S h + j)) - 1) ->
 least (h + S m) s m t0 -> least (h + S m) s (S m) t1 -> least (h + S m) s (S (S m)) t2 ->
 t1 - t2 <= t0 - t1.
Proof.
 intros S3 F1 F2 F U1 U2 R L0 L1 L2.
 apply (comparison_at (h + S m) s m t0 t1 t2 ltac:(lia));[|exact L0|exact L1|exact L2].
 replace (S (h + S m)) with (S h + S m) by lia.
 apply spine;[lia|exact (kfloor_base h f s ltac:(lia) F1 F2 F U1 U2)|].
 intros j J. apply R. lia.
Qed.

(* ---------- Explicit ranges ---------- *)
Lemma best_step H : 2 <= H -> best H <= best (S H).
Proof.
 intro A. destruct (le_lt_dec H 7) as [L|L].
 - destruct H as [|[|[|[|[|[|[|[|H]]]]]]]];cbn;lia.
 - rewrite (best_big H ltac:(lia)), (best_big (S H) ltac:(lia)).
   destruct (Nat.Even_or_Odd H) as [[t E]|[t E]].
   + replace (Nat.even H) with true by (symmetry;apply Nat.even_spec;exists t;exact E).
     replace (Nat.even (S H)) with false
       by (symmetry;rewrite <-Nat.negb_odd;apply negb_false_iff;apply Nat.odd_spec;exists t;lia).
     replace (Nat.div2 (S H)) with t by (rewrite E, Nat.div2_succ_double;reflexivity).
     rewrite E, Nat.div2_double. rewrite (Nat.pow_add_r 2 t 2). change (2^2) with 4. lia.
   + replace (Nat.even H) with false
       by (symmetry;rewrite <-Nat.negb_odd;apply negb_false_iff;apply Nat.odd_spec;exists t;exact E).
     replace (Nat.even (S H)) with true by (symmetry;apply Nat.even_spec;exists (S t);lia).
     replace (Nat.div2 (S H)) with (S t)
       by (replace (S H) with (2*S t) by lia;rewrite Nat.div2_double;reflexivity).
     rewrite E, Nat.add_1_r, Nat.div2_succ_double.
     rewrite (Nat.pow_add_r 2 t 2), (Nat.pow_succ_r' 2 t). change (2^2) with 4. pose proof (Nat.pow_nonzero 2 t ltac:(lia)). lia.
Qed.

Lemma best_mono H H' : 2 <= H -> H <= H' -> best H <= best H'.
Proof.
 intros A B. induction B as [|H' B IH];[lia|].
 pose proof (best_step H' ltac:(lia)). lia.
Qed.

Lemma best_below H : 2 <= H -> best H <= 2^(S H) - 1.
Proof.
 intro A. destruct (le_lt_dec H 7) as [L|L].
 - destruct H as [|[|[|[|[|[|[|[|H]]]]]]]];cbn;lia.
 - rewrite (best_big H ltac:(lia)).
   destruct (Nat.Even_or_Odd H) as [[t E]|[t E]].
   + replace (Nat.even H) with true by (symmetry;apply Nat.even_spec;exists t;exact E).
     rewrite E, Nat.div2_double. rewrite <-E.
     assert (Q:2^(t+2) <= 2^(S H)) by (apply Nat.pow_le_mono_r;lia).
     rewrite (Nat.pow_add_r 2 t 2) in Q. change (2^2) with 4 in Q. lia.
   + replace (Nat.even H) with false
       by (symmetry;rewrite <-Nat.negb_odd;apply negb_false_iff;apply Nat.odd_spec;exists t;exact E).
     replace (Nat.div2 H) with t by (rewrite E, Nat.add_1_r, Nat.div2_succ_double;reflexivity).
     assert (2^(t+2) <= 2^(S H)) by (apply Nat.pow_le_mono_r;lia). lia.
Qed.

(* On the tree with 2^(b + j + 2) leaves (b >= 2), the comparison with
   middle budget j + 1 holds in every room from
   max(2 best b + 1, best (b + j + 1) + 2) up to 2^(b + 2) - 1. *)
Theorem comparison_small b j s t0 t1 t2 : 2 <= b ->
 2*best b + 1 <= s -> best (S b + j) + 2 <= s -> s <= 2^(S (S b)) - 1 ->
 least (b + S j) s j t0 -> least (b + S j) s (S j) t1 -> least (b + S j) s (S (S j)) t2 ->
 t1 - t2 <= t0 - t1.
Proof.
 intros B2 A C D L0 L1 L2.
 assert (Pw:2^(S (S b)) = 2*2^(S b)) by apply Nat.pow_succ_r'.
 pose proof (best_below b B2) as Bb. pose proof (best_ge b B2) as Gb.
 destruct (le_lt_dec (s-1-best b) (2^(S b)-1)) as [Lo|Hi].
 - apply (comparison_from_floors b (best b) s j t0 t1 t2);
     [lia|apply rfloor_best;lia|apply rfloor_best;lia|lia|lia|lia| |exact L0|exact L1|exact L2].
   intros i I.
   assert (Mi:best (S b + i) <= best (S b + j)) by (apply best_mono;lia).
   assert (Wi:2^(S (S b)) <= 2^(S (S b + i))) by (apply Nat.pow_le_mono_r;lia).
   split;[apply rfloor_best;lia|lia].
 - apply (comparison_from_floors b (s-1-(2^(S b)-1)) s j t0 t1 t2);
     [lia|apply rfloor_best;lia| |lia|lia|lia| |exact L0|exact L1|exact L2].
   + replace (s-1-(s-1-(2^(S b)-1))) with (2^(S b)-1) by lia.
     apply rfloor_best;lia.
   + intros i I.
     assert (Mi:best (S b + i) <= best (S b + j)) by (apply best_mono;lia).
     assert (Wi:2^(S (S b)) <= 2^(S (S b + i))) by (apply Nat.pow_le_mono_r;lia).
     split;[apply rfloor_best;lia|lia].
Qed.

Print Assumptions comparison_at.
Print Assumptions spine.
Print Assumptions comparison_small.
