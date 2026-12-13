(** The extra squares above a tree are a list of lamps, nearest first.
    Once the price of first reach is exhausted every remaining move is free. *)
From Coq Require Import Arith Bool List Lia.
Require Import ch22_toll Cut.
Import ListNotations RelativeBranch ReservedBranch ConfinedPlay LastPennyFloor TwoGuards.

Fixpoint load (u:list bool) : nat :=
  match u with [] => 0 | x::v => if x then S (load v) else load v end.
Fixpoint top (on:bool) (u:list bool) :=
  match u with [] => on | x::v => top x v end.
Inductive toggle : bool -> list bool -> list bool -> Prop :=
| near x u : toggle true (x::u) (negb x::u)
| far p x u v : toggle x u v -> toggle p (x::u) (x::v).

Definition held := memb 1.

Inductive finish (h:nat) : list nat -> list bool -> Prop :=
| reached C u : top (held C) u=true -> finish h C u
| tree_move C D m u : gmstep (tpreds h) (h+2) C m D 0 ->
    length D + load u <= h+2 -> finish h D u -> finish h C u
| stem_move C u v : toggle (held C) u v ->
    length C + load v <= h+2 -> finish h C v -> finish h C u.

Definition attempt h n price :=
  exists ms w D, gplay (tpreds h) (h+2) [] ms w D /\ w<=price /\
    In 1 D /\ finish h D (repeat false n).

Definition guarded h C := forall ms D,
  gplay (tpreds (S h)) (S h+2) C ms 0 D -> throughout both C ms.

Lemma now_both h C : guarded h C -> both C=true.
Proof. intros G. exact (proj1 (G [] C (gplay_nil _ _ C))). Qed.
Lemma guards_step h C D m : guarded h C ->
 gmstep (tpreds (S h)) (S h+2) C m D 0 -> guarded h D.
Proof.
  intros G H ms F R. pose proof (G (m::ms) F (gplay_cons _ _ _ _ _ 0 _ 0 _ H R)) as T.
  cbn [throughout] in T. rewrite (step_board _ _ _ _ _ _ H) in T. tauto.
Qed.

Lemma empty_load n : load (repeat false n)=0.
Proof. induction n;simpl;auto. Qed.
Lemma return_to_first h C ms D n z : gplay (tpreds h) (h+2) C ms z D -> z=0 ->
 length C<=h+2 -> finish h D (repeat false n) -> finish h C (repeat false n).
Proof.
 intro G; induction G as [C|C m B a ms t D H G IH];intro E;auto.
 assert (a=0 /\ t=0) as [-> ->] by lia.
 intros size T. assert (L:length B<=h+2) by (inversion H;subst;cbn;try lia;pose proof (del_length_le v C);lia).
 eapply tree_move;[exact H|rewrite empty_load;lia|auto].
Qed.

(** A slot for the sibling, and one more exactly when the parent is held. *)
Definition nest C u := held C :: u.
Lemma width b C Q u :
 BoardFolding.image (rename b) (filter (inside b) C) Q ->
 NoDup Q -> both C=true ->
 length Q+load (nest C u)+1 <= length C+load u.
Proof.
 intros I N B.
 assert (size:length Q<=length (filter (inside b) C)).
 { rewrite <- (map_length (rename b) (filter (inside b) C)).
   apply NoDup_incl_length;auto. intros x X;apply I in X as (y&Y&E).
   apply in_map_iff;exists y;auto. }
 pose proof (count_split (inside b) C).
 pose proof (both_side _ (negb b) B) as other.
 unfold nest;cbn [load]. destruct (held C) eqn:K.
 - apply memb_spec in K;pose proof (one_and_other b C K other);lia.
 - pose proof (opposite_reserves b C other);lia.
Qed.

Definition linked b C Q := BoardFolding.image (rename b) (filter (inside b) C) Q.

Lemma project_one h C m D b Q :
 gmstep (tpreds (S h)) (S h+2) C m D 0 -> both C=true ->
 NoDup Q -> linked b C Q ->
 exists F, NoDup F /\ linked b D F /\
   (F=Q \/ exists a,gmstep (tpreds h) (h+2) Q a F 0).
Proof.
 intros H B N I.
 assert (R: gplay (tpreds (S h)) (S h+2) C [m] 0 D).
 { eapply gplay_cons with (w:=0) (M:=0);[exact H|constructor]. }
 assert (hold: reserved (inside b) 1 C [m]).
 { apply reserves;cbn;auto. }
 pose proof (held_outside_reduces_room _ _ (local_feeder h b) _ _ _ _ _ _ R hold) as S0.
 replace (S h+2-1) with (h+2) in S0 by lia.
 destruct (reindex _ _ _ _ _ _ _ S0 (trace_inside _ _) Q N I) as (ns&z&F&P&L&T&E).
 assert (z=0) by (pose proof (single_budget b [m]);rewrite(count_all _ _ _ _ _ _ R) in H0;lia).
 subst z. exists F;split;[eapply gplay_nodup;eassumption|]. split;auto.
 pose proof (filter_length_le (fun m=>inside b (sq m)) [m]) as len.
 unfold branch_trace in L. destruct ns as [|a [|d ns]].
 - inversion P;auto.
 - right;exists a. inversion P as [|? ? ? k ? w ? act endplay];subst.
   assert (k=0) by lia;subst k. inversion endplay;subst;auto.
 - cbn [length] in L,len;lia.
Qed.

Lemma first_bit h m C D b Q u :
 gmstep (tpreds (S h)) (S h+2) C m D 0 -> sq m=1 -> linked b C Q ->
 linked b D Q /\ toggle (held Q) (nest C u) (nest D u).
Proof.
 intros step root1 I. inversion step as [X v J empty need space|X v down need|];subst;
 cbn [sq] in root1;subst v;
 assert (A:held Q=true) by (apply memb_spec;exact (image_root b C Q I (has_roots h C need b)));
 unfold nest;rewrite A;split.
 - unfold linked;cbn [filter];rewrite root_off;exact I.
 - assert (held C=false) by (apply memb_false;exact empty).
   rewrite H;apply near.
 - unfold linked;change (BoardFolding.image (rename b) (branch_board (inside b) (del 1 C)) Q).
   rewrite filtered_del,root_off;exact I.
 - assert (held C=true) by (apply memb_spec;exact down).
   assert (held (del 1 C)=false) by (apply memb_false;intro J;apply in_del in J;tauto).
   rewrite H,H0;apply near.
Qed.

Lemma unchanged h C m D : gmstep (tpreds (S h)) (S h+2) C m D 0 ->
 sq m<>1 -> held C=held D.
Proof.
 intros H. inversion H;subst;unfold held;cbn [sq];intros V;symmetry.
 - apply TriangleFive.add_member;auto.
 - apply TriangleFive.lift_member;auto.
Qed.

Theorem shift h C u b : finish (S h) C u -> guarded h C ->
 forall Q, NoDup Q -> linked b C Q -> finish h Q (nest C u).
Proof.
 intros done;induction done as [C u target|C D m u step size rest IH|C u v step size rest IH];
 intros G Q N I.
 - apply reached;exact target.
 - pose proof (guards_step _ _ _ _ G step) as next.
   destruct (Nat.eq_dec (sq m) 1) as [root1|other].
   + destruct (first_bit h m C D b Q u step root1 I) as [J T].
     eapply stem_move;[exact T| |exact (IH next Q N J)].
     pose proof (width b D Q u J N (now_both h D next));lia.
   + assert (unchanged_bit:nest C u=nest D u) by (unfold nest;rewrite (unchanged h C m D step other);reflexivity).
     rewrite unchanged_bit.
     destruct (project_one _ _ _ _ _ _ step (now_both h C G) N I) as (F&N'&J&case).
     specialize (IH next F N' J).
     destruct case as [->|(a&P)];auto.
     eapply tree_move;[exact P| |exact IH]. pose proof (width b D F u J N' (now_both h D next));lia.
 - eapply stem_move;[apply far;exact step| |apply IH;assumption].
   change (length Q+load (nest C v)<=h+2).
   pose proof (width b C Q v I N (now_both h C G));lia.
Qed.
Print Assumptions shift.
