(** If a branch starts empty, and the parent is never toggled for
    free, any later payment there could simply be omitted. *)
From Coq Require Import List Lia Arith Bool NArith PArith.
Require Import ch22_toll Cut Track Mixed Release Stranded Signals.
Import ListNotations RelativeBranch LastPennyFloor ReservedBranch ConfinedPlay TwoGuards.

Fixpoint thrifty C ms : Prop :=
 (forall b, occ b C=false -> branch_marks (inside b) ms=0) /\
 match ms with
 | []=>True
 | m::xs=>thrifty (next_board C m) xs
 end.

Lemma free_thrifty h cap C ms w D : gplay (tpreds h) cap C ms w D ->
 w=0 -> thrifty C ms.
Proof.
 induction 1 as [C|C m B a ms w D step run IH];intros Z;[split;auto|].
 split.
 - intros b _. pose proof (single_budget b (m::ms)).
   rewrite (count_all _ _ _ _ _ _ (gplay_cons _ _ _ _ _ _ _ _ _ step run)) in H;lia.
 - rewrite (step_board _ _ _ _ _ _ step);apply IH;lia.
Qed.
Lemma thrifty_from h cap C pre w D : gplay (tpreds h) cap C pre w D ->
 forall tail,thrifty C (pre++tail) -> thrifty D tail.
Proof.
 induction 1 as [C|C m B a ms w D step run IH];intros xs H;auto.
 apply IH. rewrite <- (step_board _ _ _ _ _ _ step);exact (proj2 H).
Qed.
Lemma thrift_blocks h C ms w D : 5<=h -> both C=false ->
 gplay (tpreds (S h)) (h+3) C ms w D ->
 thrifty C ms -> (forall b, In (root b) D) -> False.
Proof.
 intros T off run save roots.
 destruct (last_branch_play _ _ _ _ _ _ run off roots) as
   (b&pre&s&F&tail&t&ns&z&Q&E&sum&A&P&empty&kept&sub&less&hit).
 subst ms. pose proof (thrifty_from _ _ _ _ _ _ A tail save) as cut.
 assert (cost:branch_marks (inside b) tail=0) by (destruct tail;apply (proj1 cut b empty)).
 replace (h+3-1) with (h+2) in sub by lia.
 pose proof (no_free_root_above_five h T _ _ _ sub hit);lia.
Qed.
Lemma regain h C u : 5<=h -> back (S h) C u -> lit C u ->
 exists ms D, gplay (tpreds (S h)) (h+3) (branches C) ms 0 D /\
    (forall b,In (root b) D).
Proof.
 intros T R;induction R as [F u Z small|C u m D G size R IH|C u v G size R IH];intros litC.
 - destruct small as [small|empty];[lia|subst F]. destruct litC as [L|L];[discriminate|lia].
 - destruct (in_dec Nat.eq_dec (root true) (branches C)) as [A|A];
   destruct (in_dec Nat.eq_dec (root false) (branches C)) as [B|B].
   { exists [],(branches C);split;[constructor|intros [];auto]. }
   all: try (destruct (free_below h C u m D litC G size) as (xs&F);
     destruct (IH (keep_lit _ _ _ _ _ litC G ltac:(intros K;first [exact (A (K true))|exact (B (K false))]))) as (ys&E&P&Q);
     exists (xs++ys),E;split;[exact (gplay_join _ _ _ _ _ _ _ _ _ F P)|auto]).
 - apply IH;exact (keep_upper _ _ _ litC G).
Qed.

Definition hide b := fun v => negb (inside b v).
Definition without b := branch_board (hide b).
Lemma exclude_parent h b v u : v<>1 -> hide b v=true -> In u (tpreds (S h) v) ->
 tpreds (S h) u=[] \/ hide b u=true.
Proof.
 intros nv away U.
 assert (on:inside (negb b) v=true).
 { assert (nz:v<>0) by (intros ->;contradiction).
   unfold hide,inside,rename in *.
   destruct (N.of_nat v) as [|p] eqn:E;[lia|].
   destruct (view p) as [[d q]|] eqn:F.
   - pose proof (Pos2Nat.is_pos q).
     destruct b,d;cbn [negb Bool.eqb] in *;rewrite ?(proj2 (Nat.eqb_neq (Pos.to_nat q) 0) ltac:(lia)) in *;auto;discriminate.
   - apply view_root in F;subst;lia. }
 destruct (local_feeder h (negb b) v u on U) as [E|E];auto.
 right;unfold hide. apply apart in E;rewrite negb_involutive in E;now rewrite E.
Qed.

Lemma hide_held b C : held (without b C)=held C.
Proof.
 destruct (held C) eqn:E.
 - apply memb_spec,filter_In;split;[apply memb_spec;auto|unfold hide;rewrite root_off;auto].
 - apply memb_false;intros I;apply filter_In in I;apply memb_false in E;tauto.
Qed.
Lemma no_side b C : occ b (branches C)=false -> without b C=C.
Proof.
 induction C as [|x C IH];auto.
 change (existsb (inside b) (if below_parent x then x::branches C else branches C)=false ->
 (if hide b x then x::without b C else without b C)=x::C).
 destruct (below_parent x) eqn:E.
 - simpl;unfold hide at 1. destruct (inside b x);[discriminate|]. intro K;rewrite IH;auto.
 - unfold below_parent in E;apply negb_false_iff,Nat.eqb_eq in E;subst x.
   unfold hide at 1;rewrite root_off;intro H;rewrite IH;auto.
Qed.
Lemma omit_step h b C m D a : gmstep (tpreds (S h)) (S h+2) C m D a ->
 ~(forall b,In (root b) (branches C)) ->
 exists k, gplay (tpreds (S h)) (S h+2) (without b C) (branch_trace (hide b) [m]) k (without b D) /\
 k+branch_marks (inside b) (branch_trace below_parent [m])<=a.
Proof.
 intros step blocked.
 assert (need:forall v, v<>1 -> hide b v=true -> (forall u,In u (tpreds (S h) v) -> covered (tpreds (S h)) C u) ->
       forall u,In u (tpreds (S h) v) -> covered (tpreds (S h)) (without b C) u).
 { intros v N A K u U. specialize (K u U). unfold covered in *.
   destruct (exclude_parent _ _ _ _ N A U);[tauto|]. unfold without,branch_board;rewrite filter_In;tauto. }
 unfold without;destruct step as [C v N fresh K space|C v V K|C v V [u [U M]]];
 cbn [branch_trace filter sq];try rewrite filtered_del;
 try (assert (neq:v<>1) by (intros E;subst v;apply blocked,below_roots, (has_roots _ _ K))).
 - exists 0;split;[|destruct (below_parent v);simpl;lia].
   unfold branch_board;cbn [filter]. destruct (hide b v) eqn:Y;[|constructor].
   eapply gplay_cons with (w:=0) (M:=0);[|constructor].
   constructor;auto;[rewrite filter_In;tauto|apply need;auto|pose proof (filter_length_le (hide b) C);lia].
 - exists 0;split;[|destruct (below_parent v);simpl;lia].
   destruct (hide b v) eqn:Y;[|constructor].
   eapply gplay_cons with (w:=0) (M:=0);[|constructor].
   constructor;[apply filter_In;auto|apply need;auto].
 - destruct (hide b v) eqn:Y.
   + exists 1;split.
     * eapply gplay_cons with (w:=1) (M:=0);[|constructor].
       constructor;[apply filter_In;auto|exists u;split;auto].
       unfold covered,branch_board;rewrite filter_In;unfold covered in M;tauto.
     * unfold hide in Y;apply negb_true_iff in Y;destruct (below_parent v);cbn [branch_marks];rewrite ?Y;lia.
   + exists 0;split;[constructor|destruct (below_parent v);cbn [branch_marks];destruct (inside b v);lia].
Qed.

Definition efficient h C u k := forall D v t,
 moves h C u t D v -> top (held D) v=true -> k<=t.

Definition omit h C u k D v ms := forall b, exists t,
 moves (S h) (without b C) u t (without b D) v /\
 t+branch_marks (inside b) ms<=k.

Lemma unpaid h C u k D v ms : efficient (S h) C u k ->
 top (held D) v=true -> omit h C u k D v ms ->
 forall b,occ b (branches C)=false -> branch_marks (inside b) ms=0.
Proof.
 intros E goal O b off. destruct (O b) as (t&P&cost).
 rewrite (no_side _ _ off) in P. specialize (E _ _ _ P).
 rewrite hide_held in E;specialize (E goal);lia.
Qed.

Lemma restricted h C m B a : gmstep (tpreds (S h)) (S h+2) C m B a ->
 length (branches B)<=h+2 ->
 exists z, gplay (tpreds (S h)) (h+2) (branches C) (branch_trace below_parent [m]) z (branches B).
Proof.
 intros H size.
 assert (P:gplay (tpreds (S h)) (S h+2) C [m] (a+0) B) by (econstructor;[exact H|constructor]).
 pose proof (restrict_play _ _ (local_input _) _ _ _ _ _ P) as G.
 change (gplay (tpreds (S h)) (S h+2) (branches C) (branch_trace below_parent [m]) (branch_marks below_parent [m]) (branches B)) in G.
 cbn [branch_trace filter] in G|-*. destruct (below_parent (sq m)).
 - inversion G as [|? ? ? k ? t ? act done];subst;inversion done;subst.
   exists (k+0);eapply gplay_cons with (w:=k) (M:=0);[|constructor].
   revert size act; generalize (branches B);intros X W step.
   inversion step;subst;constructor;auto;simpl in W;lia.
 - inversion G;subst;exists 0;constructor.
Qed.

Lemma inner_bound C u h : lit C u -> length C+load u<=S h+2 -> length (branches C)<=h+2.
Proof.
 intros [R|P] size.
 - apply memb_spec in R. pose proof (count_split below_parent C).
   assert (X:In 1 (filter (fun v=>negb (below_parent v)) C))
       by (apply filter_In;split;auto).
   unfold branches, outside_count in *. destruct (filter (fun v=>negb (below_parent v)) C);[contradiction|simpl in *;lia].
 - unfold branches;pose proof (filter_length_le below_parent C);lia.
Qed.
Lemma too_narrow h C ms w D : 5<=h -> both C=false ->
 gplay (tpreds (S h)) (h+2) C ms w D -> ~(forall b,In (root b) D).
Proof.
 intros T off G roots.
 destruct (last_branch_play _ _ _ _ _ _ G off roots) as
   (b&pre&s&F&tail&t&ns&z&Q&E&sum&A&P&empty&kept&sub&less&hit).
 pose proof (a_tree_takes_two_more_than_its_height h _ _ _ _ ltac:(lia) sub hit);lia.
Qed.
Lemma omit_one h C m B a u r D v xs : gmstep (tpreds (S h)) (S h+2) C m B a ->
 length B+load u<=S h+2 -> ~(forall b,In (root b) (branches C)) ->
 omit h B u r D v xs -> omit h C u (a+r) D v (branch_trace below_parent [m]++xs).
Proof.
 intros step size no O b. destruct (O b) as (t&sub&amount).
 destruct (omit_step _ b _ _ _ _ step no) as (k&play&bound).
 exists (k+t);split;[|rewrite add_marks;lia].
 cbn [branch_trace filter] in play;destruct (hide b (sq m)).
 - inversion play as [|? ? ? j ? z ? act rest];subst;inversion rest;subst.
   rewrite Nat.add_0_r; eapply tree;[exact act| |exact sub].
   unfold without,branch_board;pose proof (filter_length_le (hide b) B);lia.
 - inversion play;subst. cbn [Nat.add];congruence.
Qed.
Lemma glue h C ms w B xs D : gplay (tpreds (S h)) (h+2) (branches C) ms w (branches B) ->
 length ms<=1 -> thrifty (branches B) xs ->
 (forall b,occ b (branches C)=false -> branch_marks (inside b) (ms++xs)=0) ->
 forall z, gplay (tpreds (S h)) (h+3) (branches B) xs z D ->
 exists a, gplay (tpreds (S h)) (h+3) (branches C) (ms++xs) a D /\ thrifty (branches C) (ms++xs).
Proof.
 intros G len K free z P.
 destruct ms as [|m [|m' ms]];[| |cbn in len;lia].
 - inversion G;subst;exists z;simpl;split;congruence.
 - inversion G as [|? ? ? k ? t ? act tail];subst;inversion tail;subst.
   exists (k+z);split.
   + eapply gplay_cons;[eapply gmstep_more_room;[|exact act];lia|exact P].
   + split;[exact free|rewrite (step_board _ _ _ _ _ _ act);auto].
Qed.
