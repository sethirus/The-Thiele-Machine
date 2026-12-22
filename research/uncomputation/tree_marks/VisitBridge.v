(* VisitBridge.v: first visits in every room from the searched threshold
   up, on trees of height 2 to 7.

   The clock tools play the tree game as toggles on a heap-numbered board
   (ch22_tree_floors.v: nodes 0 to n - 1, children 2i + 1 and 2i + 2), and
   Assign.visits h s says some unmarked play from the empty board ends with
   the root held after exactly 2n - s moves. Least.threshold h v c says that
   happens with s = v and with no room below v; Totals.v proves the
   thresholds 4, 6, 8, 13, 18 and 26 at heights 2 to 7.

   Here the two move models are matched. Toggling node i is placing or
   lifting site i + 1 in the move model of ch22_toll.v (gplay on tpreds),
   with the same children, the same room and no mark; the board of one is
   the board of the other shifted by one (forward, backward). So the
   unmarked visits that meet the floor 2N - S are the same in both models.

   With the fill of ReachSplit.v (a play meeting the floor in room S gives
   one meeting it in every larger room) and the floor of ReachRoom.v, the
   least first-visit time is 2N - S at every number of marks in every room
   from the threshold to N (from_visit), so every extra mark saves nothing
   there (visit_savings_vanish). Below the threshold no unmarked visit meets
   the floor (below_threshold). Both are stated at heights 2 to 7 with the
   proved thresholds (savings_from_thresholds, misses_below_thresholds). *)
From Coq Require Import Arith Lia List.
Require Import ch22_toll Gap Frontier Splice Diminish BigRoom LeafDrop ReachRoom ReachSplit.
Require ch22_tree_floors Assign Least Totals.
Import ListNotations.

Section Bridge.
Variable h : nat.
Hypothesis H1 : 1 <= h.
Local Notation tree := (tpreds (S h)).
Local Notation p := (2^h).
Local Notation N := (4*p-1).
Local Notation n := (ch22_tree_floors.tree_size (S h)).
Local Notation kids := (ch22_tree_floors.heap_kids n).
Local Notation legal := (ch22_tree_floors.legal n kids).
Local Notation board := ch22_tree_floors.board.
Local Notation toggle := ch22_tree_floors.toggle.
Local Notation run := ch22_tree_floors.run.

Lemma n_is : n = N.
Proof.
 unfold ch22_tree_floors.tree_size. replace (S h + 1) with (S (S h)) by lia.
 rewrite !Nat.pow_succ_r'. lia.
Qed.

Lemma two_pow : 2^(S h) = 2*p /\ 2^(S (S h)) = 4*p.
Proof. rewrite !Nat.pow_succ_r'. lia. Qed.

Lemma p_pos : 1 <= p.
Proof. pose proof (Nat.pow_le_mono_r 2 0 h ltac:(lia) ltac:(lia)). cbn in H. lia. Qed.

Lemma tp_int v : 1 <= v -> v < 2*p -> tree v = [2*v; 2*v+1].
Proof.
 intros A B. destruct two_pow as [E F]. unfold tpreds. rewrite E, F.
 destruct (v =? 0) eqn:Z;[apply Nat.eqb_eq in Z;lia|].
 destruct (4*p <=? v) eqn:W;[apply Nat.leb_le in W;lia|].
 cbn [orb]. destruct (v <? 2*p) eqn:L;[reflexivity|apply Nat.ltb_ge in L;lia].
Qed.

Lemma tp_leaf v : 2*p <= v -> v < 4*p -> tree v = [0].
Proof.
 intros A B. destruct two_pow as [E F]. unfold tpreds. rewrite E, F.
 destruct (v =? 0) eqn:Z;[apply Nat.eqb_eq in Z;pose proof p_pos;lia|].
 destruct (4*p <=? v) eqn:W;[apply Nat.leb_le in W;lia|].
 cbn [orb]. destruct (v <? 2*p) eqn:L;[apply Nat.ltb_lt in L;lia|reflexivity].
Qed.

Lemma tp_out v : v = 0 \/ 4*p <= v -> tree v = [].
Proof.
 intros A. destruct two_pow as [E F]. unfold tpreds. rewrite E, F.
 destruct A as [->|A];[reflexivity|].
 destruct (v =? 0);[reflexivity|].
 destruct (4*p <=? v) eqn:W;[reflexivity|apply Nat.leb_gt in W;lia].
Qed.

Lemma tp_some v : tree v <> [] -> 1 <= v /\ v < 4*p.
Proof.
 intro Ne. destruct (Nat.eq_dec v 0) as [->|Z];[exfalso;apply Ne,tp_out;lia|].
 destruct (Nat.lt_ge_cases v (4*p)) as [L|L];[lia|exfalso;apply Ne,tp_out;lia].
Qed.

Lemma kids_int i : i < n -> S i < 2*p -> kids i = [2*i+1; 2*i+2].
Proof.
 intros A B. rewrite n_is in *. unfold ch22_tree_floors.heap_kids.
 destruct (2*i+2 <? 4*p-1) eqn:L;[reflexivity|apply Nat.ltb_ge in L;lia].
Qed.

Lemma kids_leaf i : 2*p <= S i -> kids i = [].
Proof.
 intros A. rewrite n_is. unfold ch22_tree_floors.heap_kids.
 destruct (2*i+2 <? 4*p-1) eqn:L;[apply Nat.ltb_lt in L;lia|reflexivity].
Qed.

(* A board of toggles and a board of sites that match, shifted by one. *)
Definition corr (b:board) (C:list nat) :=
 NoDup C /\ forall x, In x C <-> exists i, x = S i /\ i < n /\ b i = true.

Lemma corr_empty : corr ch22_tree_floors.empty [].
Proof.
 split;[constructor|]. intro x. split;[intros []|intros (i&_&_&E);discriminate].
Qed.

Lemma corr_held b C : corr b C -> length C = ch22_tree_floors.held n b.
Proof.
 intros [ND I]. unfold ch22_tree_floors.held.
 rewrite <- (map_length S (filter b (seq 0 n))).
 assert (ND2:NoDup (map S (filter b (seq 0 n)))).
 { apply FinFun.Injective_map_NoDup;[intros x y E;congruence|].
   apply NoDup_filter, seq_NoDup. }
 assert (Same:forall x, In x C <-> In x (map S (filter b (seq 0 n)))).
 { intro x. rewrite I, in_map_iff. split.
   - intros (i&->&L&B). exists i. rewrite filter_In, in_seq. split;[reflexivity|split;[lia|exact B]].
   - intros (i&<-&F). rewrite filter_In, in_seq in F. exists i. split;[reflexivity|split;[lia|tauto]]. }
 apply Nat.le_antisymm;apply NoDup_incl_length;auto;intros x;apply Same.
Qed.

Lemma corr_place b C v : corr b C -> v < n -> b v = false ->
 corr (toggle v b) (S v :: C).
Proof.
 intros [ND I] L B. split.
 - constructor;[|exact ND]. rewrite I. intros (i&E&_&Bi). injection E as ->. congruence.
 - intro x. cbn [In]. rewrite I. unfold ch22_tree_floors.toggle. split.
   + intros [<-|(i&->&Li&Bi)].
     * exists v. rewrite Nat.eqb_refl, B. auto.
     * exists i. destruct (i =? v) eqn:E;[apply Nat.eqb_eq in E;subst;congruence|auto].
   + intros (i&->&Li&Bi). destruct (i =? v) eqn:E.
     * apply Nat.eqb_eq in E. subst. left. reflexivity.
     * right. exists i. auto.
Qed.

Lemma corr_lift b C v : corr b C -> b v = true ->
 corr (toggle v b) (del (S v) C).
Proof.
 intros [ND I] B. split;[apply NoDup_filter;exact ND|].
 intro x. rewrite in_del, I. unfold ch22_tree_floors.toggle. split.
 - intros ((i&->&Li&Bi)&Ne). exists i.
   destruct (i =? v) eqn:E;[apply Nat.eqb_eq in E;subst;congruence|auto].
 - intros (i&->&Li&Bi). destruct (i =? v) eqn:E.
   + apply Nat.eqb_eq in E. subst. rewrite B in Bi. discriminate.
   + apply Nat.eqb_neq in E. split;[exists i;auto|congruence].
Qed.

(* The children a toggle needs are the predecessors a move needs. *)
Lemma kids_cover b C v : corr b C -> v < n ->
 (forall k, In k (kids v) -> b k = true) ->
 forall u, In u (tree (S v)) -> covered tree C u.
Proof.
 intros [ND I] L K u U. pose proof n_is as En.
 destruct (Nat.lt_ge_cases (S v) (2*p)) as [A|A].
 - rewrite (tp_int (S v) ltac:(lia) A) in U. rewrite (kids_int v L A) in K.
   right. apply I. cbn [In] in U. destruct U as [<-|[<-|[]]].
   + exists (2*v+1). split;[lia|split;[lia|apply K;left;reflexivity]].
   + exists (2*v+2). split;[lia|split;[lia|apply K;right;left;reflexivity]].
 - rewrite (tp_leaf (S v) A ltac:(lia)) in U. destruct U as [<-|[]].
   left. apply tp_out. left. reflexivity.
Qed.

Lemma cover_kids b C v : corr b C -> 1 <= v -> v < 4*p ->
 (forall u, In u (tree v) -> covered tree C u) ->
 forall k, In k (kids (v-1)) -> b k = true.
Proof.
 intros [ND I] A B Cv k Kk. pose proof n_is as En.
 destruct (Nat.lt_ge_cases v (2*p)) as [V|V].
 - rewrite (kids_int (v-1) ltac:(lia) ltac:(lia)) in Kk.
   assert (T:=tp_int v A V).
   assert (G:forall j, 1 <= j -> j < 4*p -> covered tree C j -> In j C).
   { intros j J1 J2 [E|E];[|exact E]. destruct (Nat.lt_ge_cases j (2*p)).
     - rewrite (tp_int j J1 H) in E. discriminate.
     - rewrite (tp_leaf j H J2) in E. discriminate. }
   cbn [In] in Kk. destruct Kk as [<-|[<-|[]]].
   + assert (In (2*v) C) as Iv.
     { apply G;[lia|lia|]. apply Cv. rewrite T. left. reflexivity. }
     apply I in Iv. destruct Iv as (i&E&_&Bi). replace (2*(v-1)+1) with i by lia. exact Bi.
   + assert (In (2*v+1) C) as Iv.
     { apply G;[lia|lia|]. apply Cv. rewrite T. right. left. reflexivity. }
     apply I in Iv. destruct Iv as (i&E&_&Bi). replace (2*(v-1)+2) with i by lia. exact Bi.
 - rewrite (kids_leaf (v-1) ltac:(lia)) in Kk. destruct Kk.
Qed.

Lemma forward s : forall xs b C, corr b C -> legal s b xs ->
 exists w D, gplay tree s C w 0 D /\ corr (run b xs) D /\ length w = length xs.
Proof.
 induction xs as [|v xs IH];intros b C Co L.
 - exists [],C. split;[constructor|split;[exact Co|reflexivity]].
 - cbn [ch22_tree_floors.legal] in L. destruct L as [(Lv&K&Room) L].
   pose proof (kids_cover b C v Co Lv K) as Cv. pose proof n_is as En.
   destruct (b v) eqn:B.
   + destruct (IH _ _ (corr_lift b C v Co B) L) as (w&D&P&Co'&Lw).
     assert (St:gmstep tree s C (Unplace (S v)) (del (S v) C) 0).
     { constructor;[apply (proj2 Co);exists v;auto|exact Cv]. }
     exists (Unplace (S v)::w),D. split;[exact (gplay_cons tree s _ _ _ _ _ _ _ St P)|].
     split;[exact Co'|cbn [length];lia].
   + destruct (IH _ _ (corr_place b C v Co Lv B) L) as (w&D&P&Co'&Lw).
     assert (St:gmstep tree s C (Place (S v)) (S v::C) 0).
     { constructor.
       - destruct (Nat.lt_ge_cases (S v) (2*p)) as [A|A].
         + rewrite (tp_int (S v) ltac:(lia) A). discriminate.
         + rewrite (tp_leaf (S v) A ltac:(lia)). discriminate.
       - rewrite (proj2 Co). intros (i&E&_&Bi). injection E as ->. congruence.
       - exact Cv.
       - rewrite (corr_held b C Co). exact (Room eq_refl). }
     exists (Place (S v)::w),D. split;[exact (gplay_cons tree s _ _ _ _ _ _ _ St P)|].
     split;[exact Co'|cbn [length];lia].
Qed.

Lemma backward s : forall C w M D, gplay tree s C w M D -> M = 0 -> forall b, corr b C ->
 exists xs, legal s b xs /\ corr (run b xs) D /\ length xs = length w.
Proof.
 intros C w M D P. induction P as [C|C m C1 c ms M C2 St P IH];intros Z b Co.
 - exists []. split;[exact Logic.I|split;[exact Co|reflexivity]].
 - pose proof n_is as En.
   inversion St as [C' v Ne Out Cv Room|C' v Iv Cv|C' v Iv Ex];subst;cbn in Z.
   + destruct (tp_some v Ne) as [A B].
     assert (Bv:b (v-1) = false).
     { destruct (b (v-1)) eqn:E;[|reflexivity]. exfalso. apply Out, (proj2 Co).
       exists (v-1). split;[lia|split;[lia|exact E]]. }
     replace (v :: C) with (S (v-1) :: C) in IH by (f_equal;lia).
     destruct (IH Z _ (corr_place b C (v-1) Co ltac:(lia) Bv)) as (xs&L&Co'&Lx).
     exists (v-1::xs). split;[|split;[exact Co'|cbn [length];lia]].
     cbn [ch22_tree_floors.legal]. split;[|exact L].
     split;[lia|split;[exact (cover_kids b C v Co A B Cv)|]].
     intros _. rewrite <- (corr_held b C Co). exact Room.
   + destruct (proj1 (proj2 Co v) Iv) as (i&->&Li&Bi).
     replace (S i - 1) with i in * by lia.
     destruct (IH Z _ (corr_lift b C i Co Bi)) as (xs&L&Co'&Lx).
     exists (i::xs). split;[|split;[exact Co'|cbn [length];lia]].
     cbn [ch22_tree_floors.legal]. split;[|exact L].
     split;[exact Li|split;[|congruence]].
     assert (K:=cover_kids b C (S i) Co ltac:(lia) ltac:(lia) Cv).
     replace (S i - 1) with i in K by lia. exact K.
   + lia.
Qed.

Lemma widen sp sp' : sp <= sp' -> forall C w M D, gplay tree sp C w M D -> gplay tree sp' C w M D.
Proof.
 intros Le C w M D P. induction P as [C|C m C1 c ms M C2 St P IH];[constructor|].
 apply (gplay_cons tree sp' C m C1 c ms M C2);[|exact IH].
 inversion St;subst;constructor;auto;lia.
Qed.

(* ---------- From the toggle visits to every larger room ---------- *)

Lemma floor_count s w D : gplay tree s [] w 0 D -> In 1 D -> 2*N <= length w + length D.
Proof.
 intros P I1.
 pose proof (gplay_counts _ _ _ _ _ _ P (NoDup_nil _)) as Cn. cbn [length] in Cn.
 pose proof (all_placed h s w 0 D P I1) as Sub.
 pose proof (NoDup_incl_length (distinct (S h) 1 ltac:(lia)) Sub) as LP.
 change (length (1 :: nodes h 2 ++ nodes h 3) <= length (placed w)) in LP.
 pose proof (whole_size h) as Ws. rewrite (whole_is h H1) in Ws. rewrite Ws in LP. lia.
Qed.

Theorem from_visit s mm s' : Assign.visits h s -> s <= s' -> s' <= N ->
 reaches h s' mm (2*(2*2^(S h)-1) - Nat.min s' (2*2^(S h)-1)).
Proof.
 intros (xs&L&R&Lx) A B. pose proof n_is as En. pose proof p_pos as Pp.
 destruct (forward s xs _ _ corr_empty L) as (w&D&P&Co&Lw).
 assert (I1:In 1 D) by (apply (proj2 Co);exists 0;split;[reflexivity|split;[lia|exact R]]).
 pose proof (floor_count s w D P I1) as F.
 pose proof (gplay_within _ _ _ _ _ _ P ltac:(cbn;lia)) as Wn.
 assert (T:tight h s' w D).
 { split;[exact (widen s s' A _ _ _ _ P)|split;[exact I1|lia]]. }
 destruct (fill_more h H1 s' (s'-length D) w D T ltac:(lia) ltac:(lia)) as (w'&D'&(P'&I'&L')&E).
 rewrite (whole_is h H1). replace (Nat.min s' N) with s' by lia. split.
 - exists w',0,D'. split;[exact P'|split;[exact I'|split;lia]].
 - intros w0 k B0 P0 I0 _. pose proof (reach_floor h s' w0 k B0 P0 I0) as F0.
   rewrite (whole_is h H1) in F0. lia.
Qed.

Theorem visit_savings_vanish s s' mm t0 t1 t2 : Assign.visits h s -> s <= s' -> s' <= N ->
 reaches h s' mm t0 -> reaches h s' (S mm) t1 -> reaches h s' (S (S mm)) t2 -> t1-t2 <= t0-t1.
Proof.
 intros V A B R0 R1 R2.
 rewrite (reaches_unique _ _ _ _ _ R0 (from_visit s mm s' V A B)).
 rewrite (reaches_unique _ _ _ _ _ R1 (from_visit s (S mm) s' V A B)).
 rewrite (reaches_unique _ _ _ _ _ R2 (from_visit s (S (S mm)) s' V A B)). lia.
Qed.

(* Below the threshold no unmarked visit meets the floor. *)
Theorem below_threshold v c s w D : Least.threshold h v c -> 1 <= s -> s < v -> s <= N ->
 gplay tree s [] w 0 D -> In 1 D -> 2*N - s < length w.
Proof.
 intros [_ Th] S1 Sv SN P I1. pose proof n_is as En. pose proof p_pos as Pp.
 pose proof (floor_count s w D P I1) as F.
 pose proof (gplay_within _ _ _ _ _ _ P ltac:(cbn;lia)) as Wn.
 destruct (Nat.lt_ge_cases (2*N - s) (length w)) as [Lt|Ge];[exact Lt|exfalso].
 destruct (backward s [] w 0 D P eq_refl _ corr_empty) as (xs&L&Co&Lx).
 assert (Rt:ch22_tree_floors.run ch22_tree_floors.empty xs 0 = true).
 { destruct (proj1 (proj2 Co 1) I1) as (i&E&_&Bi). injection E as <-. exact Bi. }
 assert (Vs:Assign.visits h s).
 { exists xs. split;[exact L|split;[exact Rt|]]. rewrite En. lia. }
 assert (Ss:s <= ch22_tree_floors.tree_size (S h)) by lia.
 pose proof (proj1 (Th s S1 Ss) Vs). lia.
Qed.
End Bridge.

(* ---------- The proved thresholds at heights 2 to 7 ---------- *)

Lemma thresholds :
 Least.threshold 1 4 5 /\ Least.threshold 2 6 7 /\ Least.threshold 3 8 9 /\
 Least.threshold 4 13 13 /\ Least.threshold 5 18 19 /\ Least.threshold 6 26 27.
Proof.
 split;[|split;[|split;[|split;[|split]]]];
  (apply Least.least;[vm_compute;lia|vm_compute;lia|]).
 - exact Totals.height2.
 - exact Totals.height3.
 - exact Totals.height4.
 - exact Totals.height5.
 - exact Totals.height6.
 - exact Totals.height7.
Qed.

Definition stock h := match h with 1 => 4 | 2 => 6 | 3 => 8 | 4 => 13 | 5 => 18 | _ => 26 end.
Definition clean_stock h := match h with 1 => 5 | 2 => 7 | 3 => 9 | 4 => 13 | 5 => 19 | _ => 27 end.

Lemma threshold_at h : 1 <= h <= 6 -> Least.threshold h (stock h) (clean_stock h).
Proof.
 intros A. destruct thresholds as (T1&T2&T3&T4&T5&T6).
 destruct h as [|[|[|[|[|[|[|h]]]]]]];cbn;try lia;assumption.
Qed.

(* On the tree of height h + 1 for 1 <= h <= 6: from the threshold up every
   extra mark saves nothing, and below it the unmarked visit misses the floor. *)
Theorem savings_from_thresholds h s mm t0 t1 t2 : 1 <= h <= 6 ->
 stock h <= s -> s <= 4*2^h-1 ->
 reaches h s mm t0 -> reaches h s (S mm) t1 -> reaches h s (S (S mm)) t2 -> t1-t2 <= t0-t1.
Proof.
 intros A B C. apply (visit_savings_vanish h ltac:(lia) (stock h));[|exact B|exact C].
 exact (proj1 (proj1 (threshold_at h A))).
Qed.

Theorem misses_below_thresholds h s w D : 1 <= h <= 6 -> 1 <= s -> s < stock h ->
 gplay (tpreds (S h)) s [] w 0 D -> In 1 D -> 2*(4*2^h-1) - s < length w.
Proof.
 intros A B C. apply (below_threshold h ltac:(lia) (stock h) (clean_stock h));auto.
 - exact (threshold_at h A).
 - destruct h as [|[|[|[|[|[|[|h]]]]]]];cbn in C|-*;lia.
Qed.

Print Assumptions savings_from_thresholds.
Print Assumptions misses_below_thresholds.
Print Assumptions visit_savings_vanish.
