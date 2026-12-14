(** If one child has emptied below an occupied strip, even one extra
    return slot cannot restore both supports to release that strip. *)
From Coq Require Import List Arith Lia Bool.
Require Import ch22_toll Mixed Anchor Track Signals.
Import ListNotations RelativeBranch LastPennyFloor ReservedBranch ConfinedPlay.

Inductive back (h:nat) : list nat -> list bool -> Prop :=
 | done C u : load u=0 -> (h=5 \/ C=[]) -> back h C u
 | lower C u m D : gmstep (tpreds h) (h+3) C m D 0 ->
   length D+load u<=h+3 -> back h D u -> back h C u
 | upper C u v : toggle (held C) u v -> length C+load v<=h+3 -> back h C v -> back h C u.

Definition below_parent v := negb (v=?1).
Definition branches := filter below_parent.

Lemma local_input h v u : below_parent v=true -> In u (tpreds h v) ->
 tpreds h u=[] \/ below_parent u=true.
Proof.
 intros V I. unfold tpreds in I.
 destruct ((v=?0)||(2^S h<=?v)) eqn:E;[contradiction|].
 apply orb_false_iff in E as [Z _]. apply Nat.eqb_neq in Z.
 right. unfold below_parent. apply negb_true_iff,Nat.eqb_neq.
 destruct (v<?2^h);simpl in I;intuition lia.
Qed.
Lemma below_off C : both C=false -> both (branches C)=false.
Proof.
 intros H. destruct (both (branches C)) eqn:E;auto;exfalso.
 assert (A:forall b,occ b C=true).
 { intro b;pose proof (both_side _ b E) as F.
   apply existsb_exists in F as (x&I&V);apply filter_In in I.
   apply existsb_exists;exists x;tauto. }
 unfold both in H;rewrite !A in H;discriminate.
Qed.
Lemma below_roots C : (forall b,In (root b) C) -> forall b,In (root b) (branches C).
Proof.
 intros I b. apply filter_In;split;[apply I|destruct b;reflexivity].
Qed.
Definition lit C u := held C=true \/ load u>0.
Lemma free_below h C u m D : lit C u ->
 gmstep (tpreds (S h)) (S h+3) C m D 0 ->
 length D+load u<=S h+3 ->
 exists ms,gplay (tpreds (S h)) (h+3) (branches C) ms 0 (branches D).
Proof.
 intros A H L. assert (P:gplay (tpreds (S h)) (S h+3) C [m] 0 D)
 by (eapply gplay_cons with (w:=0) (M:=0);[exact H|constructor]).
 assert (Z:branch_marks below_parent [m]=0) by (inversion H;reflexivity).
 exists (branch_trace below_parent [m]);rewrite <-Z at 2.
 destruct A as [I|B].
 - assert (one:1<=outside_count below_parent C).
   { apply memb_spec in I.
     assert (X:In 1 (filter (fun v=>negb (below_parent v)) C))
       by (apply filter_In;split;auto).
     unfold outside_count;destruct (filter _ C);[contradiction|simpl;lia]. }
   replace (h+3) with (S h+3-1) by lia.
   eapply held_outside_reduces_room;[apply local_input|exact P|].
   cbn [reserved];split;[destruct m;auto|destruct m;auto].
 - eapply restrict_play with (M:=0);[apply local_input|].
   eapply gplay_cons with (w:=0) (M:=0);[|constructor].
   inversion H;subst;constructor;auto;cbn [length] in L;lia.
Qed.

Lemma keep_lit h C u m D :
 lit C u -> gmstep (tpreds (S h)) (S h+3) C m D 0 ->
 ~(forall b,In (root b) (branches C)) -> lit D u.
Proof.
 intros [I|L] G N;[left|right;auto].
 apply memb_spec in I; apply memb_spec.
 inversion G as [|B v V K|];subst;[right;auto|].
 apply in_del;split;auto. intros J;subst v;apply N,below_roots, (has_roots _ _ K).
Qed.

Lemma keep_upper C u v : lit C u -> toggle (held C) u v -> lit C v.
Proof.
 intros E G. destruct (held C) eqn:H;[left;auto|right].
 destruct (Nat.eq_dec (load v) 0) as [Z|P];[|lia].
 exfalso; apply (proj2 (unlit v Z) u). apply reversible;exact G.
Qed.

Lemma stuck h A : 5<=h -> both A=false -> forall C u,back (S h) C u ->
 forall ms,gplay (tpreds (S h)) (h+3) (branches A) ms 0 (branches C) -> ~lit C u.
Proof.
 intros T E C u R. induction R as [F u Z small|C u m D G size R IH|C u v G size R IH];intros ms P litC.
 - destruct small as [small|empty];[lia|subst F]. destruct litC as [L|L];[discriminate|lia].
 - destruct (free_below h C u m D litC G size) as (xs&F).
   apply (IH (ms++xs) (gplay_join _ _ _ _ _ _ _ _ _ P F)).
   exact (keep_lit _ _ _ _ _ litC G
      (ReleasedSide.never_both_roots _ _ _ _ T (below_off _ E) P)).
 - apply (IH ms P (keep_upper _ _ _ litC G)).
Qed.

Theorem must_hold_both h C u : 5<=h -> back (S h) C u ->
 lit C u -> both C=true.
Proof.
 intros T R U;destruct (both C) eqn:E;auto;exfalso.
 apply (stuck h C T E C u R []);[constructor|exact U].
Qed.
Print Assumptions must_hold_both.

Lemma widen h C u k D v : moves h C u k D v -> k=0 -> back h D v -> back h C u.
Proof.
 intro P. induction P as [|C u m B k r D v step size tail IH|
   C u t r D v tick size tail IH|];intros Z R;try discriminate;auto.
 - assert (k=0) by lia;subst k.
   eapply (lower h C u m B);[inversion step;subst;constructor;auto;lia|lia|apply IH;auto].
 - exact (upper h C u t tick ltac:(lia) (IH Z R)).
Qed.

Theorem no_escape h C u k D v : 5<=h -> moves (S h) C u k D v -> k=0 ->
 top (held D) v=true -> back (S h) D v -> both C=true.
Proof.
 intros T P cost hit R.
 destruct (both C) eqn:E;auto;exfalso.
 destruct (held C) eqn:K.
 - eapply (stuck h C T E C u (widen _ _ _ _ _ _ P cost R) []);[constructor|left;auto].
 - eapply (stuck h C T E C u (widen _ _ _ _ _ _ P cost R) []);[constructor|right].
   assert (H:finish (S h) C u) by (eapply free_finish;eassumption).
   pose proof (stranded h C T E K C u H [] (gplay_nil _ _ _));lia.
Qed.
Print Assumptions no_escape.
