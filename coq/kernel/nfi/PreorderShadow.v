(** PreorderShadow: the shadow theorem for any base and any record order.

    ShadowLift proves the shadow theorem for the two-point record.  Here the
    record is a position in any kernel preorder (BPre), with as many points
    as you like.

    The core.  A base B, a record type A with a preorder P, a type of claims
    C, a check [e c] on the base for each claim, and a raise [up c] on the
    record that never lowers it:  r <= up c r.  The lift is the base with the
    record and a ledger beside it.  Base moves act on the base and are free.
    A certify-c move applies [up c] to the record only when [e c] holds at
    that moment, and costs [price c]; the price is at least 1 on every claim
    that can take the record out of its down-set.

    Three instances of the core:
      checklist   the record is the set of established claims under
                  inclusion; certify-c ticks c.  No join is asked of
                  anything: the ticks are the order.
      join        claims are points; certify-a raises the record to an
                  upper bound of the record and a.
      jump        claims are points; certify-a moves the record to a when a
                  is above it, and leaves it alone otherwise.  Works for
                  every preorder; no join is needed.

    Results (closed):
      preorder_lift_is_thiele        the lift is a Thiele machine (toll,
                                     permanence, distinction), given one
                                     reachable check whose claim raises
                                     the floor.
      preorder_raise_is_established  a run that takes the record out of
                                     its down-set holds a certify move
                                     made while its check held.
      preorder_raise_is_paid, preorder_cost_ge_raises
      preorder_collision             for every strict raise p < q a run
                                     makes: one start, two runs, the same
                                     base transcript and base state;
                                     records p and q; ledgers apart.
      preorder_record_independent, preorder_ledger_independent
      preorder_no_verifier           no function of the base transcript is
                                     sound and complete for "the record is
                                     at or above a", for every a that the
                                     raise p < q crosses; a = q included.
      preorder_every_window_printed
      preorder_lift_shadow, preorder_base_moves_conservative
      checklist_lift_is_thiele, checklist_ticks_stay,
      checklist_tick_established, checklist_ticks_are_paid,
      checklist_no_verifier_per_tick
      join_lift_is_thiele, jump_lift_is_thiele
      moved_encoding_lowered_or_printed, encoded_order_record_not_thiele,
      only_simulate_order, encoded_member_only_simulated
                                     a record of any order written into the
                                     base state is lowered or printed by one
                                     added free rule.
      preorder_lift_survives_added_rules

    Scope.  Nothing here separates computable functions: the lift computes
    what its base computes (preorder_lift_shadow). *)

From Coq Require Import List Bool Arith.PeanoNat Lia.
Import ListNotations.
From Kernel Require Import AxCore AxThiele.
From Kernel Require Import ShadowLift.

(** * The core: a record raised by checked claims *)

Section RaiseLift.

Variable B : Base.
Variable start : bs_st B -> Prop.
Variable A : Type.
Variable P : BPre A.
Variable C : Type.
Variable e : C -> bs_st B -> bool.
Variable up : C -> A -> A.
Variable price : C -> nat.
Variable floor : A.

Hypothesis up_never_lowers : forall c r, bp_le P r (up c r).
Hypothesis strict_raise_priced : forall c r, ~ bp_le P (up c r) r -> price c >= 1.

Definition QState : Type := (bs_st B * A * nat)%type.

Inductive qmove : Type :=
| QBase (i : bs_mv B)
| QCert (c : C).

Definition qstep (p : QState) (m : qmove) : QState :=
  let '(b, r, l) := p in
  match m with
  | QBase i => (bs_step B b i, r, l)
  | QCert c => (b, if e c b then up c r else r, l + price c)
  end.

Definition qcost (m : qmove) : nat :=
  match m with QBase _ => 0 | QCert c => price c end.

Definition qbase (p : QState) : bs_st B := fst (fst p).
Definition qrec (p : QState) : A := snd (fst p).
Definition qledger (p : QState) : nat := snd p.

Definition qlift : AxSys A P :=
  mk_axsys A P QState qmove qstep qcost qrec.

Definition qstart (p : QState) : Prop :=
  start (qbase p) /\ qrec p = floor /\ qledger p = 0.

Fixpoint qerase (tr : list qmove) : list (bs_mv B) :=
  match tr with
  | [] => []
  | QBase i :: rest => i :: qerase rest
  | QCert _ :: rest => qerase rest
  end.

Definition qreach (p : QState) : Prop :=
  exists p0 tr, qstart p0 /\ ax_run (X := qlift) tr p0 = p.

(** Some run from some start reaches a state where the check of a claim
    holds, and that claim raises the floor. *)
Definition reaches_raise : Prop :=
  exists s0 tr c, start s0 /\ e c (brun B tr s0) = true /\
    ~ bp_le P (up c floor) floor.

Lemma q_run_bases : forall tr b r l,
  ax_run (X := qlift) (map QBase tr) (b, r, l) = (brun B tr b, r, l).
Proof. induction tr as [| i rest IH]; intros b r l; simpl; [reflexivity | apply IH]. Qed.

Lemma q_total_bases : forall tr, ax_total (X := qlift) (map QBase tr) = 0.
Proof. induction tr as [| i rest IH]; simpl; auto. Qed.

Lemma q_erase_bases : forall tr, qerase (map QBase tr) = tr.
Proof. induction tr as [| i rest IH]; simpl; [reflexivity | rewrite IH; reflexivity]. Qed.

Lemma q_erase_app : forall l1 l2, qerase (l1 ++ l2) = qerase l1 ++ qerase l2.
Proof.
  induction l1 as [| m rest IH]; intro l2; simpl; [reflexivity |].
  destruct m; simpl; rewrite IH; reflexivity.
Qed.

(** Conservativity: forgetting record and ledger gives back the base run. *)
Theorem preorder_lift_shadow : forall tr p,
  qbase (ax_run (X := qlift) tr p) = brun B (qerase tr) (qbase p).
Proof.
  induction tr as [| m rest IH]; intros [[b r] l]; [reflexivity |].
  destruct m; simpl; rewrite IH; reflexivity.
Qed.

Theorem preorder_ledger_is_total : forall tr p,
  qledger (ax_run (X := qlift) tr p) = qledger p + ax_total (X := qlift) tr.
Proof.
  induction tr as [| m rest IH]; intros [[b r] l].
  - unfold qledger. simpl. lia.
  - destruct m; simpl; rewrite IH; unfold qledger; simpl; lia.
Qed.

Theorem preorder_base_moves_conservative : forall p i,
  qbase (qstep p (QBase i)) = bs_step B (qbase p) i /\
  qrec (qstep p (QBase i)) = qrec p /\
  qledger (qstep p (QBase i)) = qledger p /\
  qcost (QBase i) = 0.
Proof. intros [[b r] l] i. repeat split. Qed.

Lemma q_step_grows : forall p m, bp_le P (qrec p) (qrec (qstep p m)).
Proof.
  intros [[b r] l] [i | c]; unfold qrec; simpl.
  - apply bp_le_refl.
  - destruct (e c b); [apply up_never_lowers | apply bp_le_refl].
Qed.

Lemma q_toll : ax_a2 (X := qlift).
Proof.
  intros [[b r] l] m Hex. destruct m as [i | c].
  - exfalso. apply Hex. apply bp_le_refl.
  - change (price c >= 1).
    change (~ bp_le P (if e c b then up c r else r) r) in Hex.
    destruct (e c b).
    + exact (strict_raise_priced c r Hex).
    + exfalso. apply Hex. apply bp_le_refl.
Qed.

Lemma q_grows : ax_grows (X := qlift).
Proof. intros p m. apply q_step_grows. Qed.

(** Permanence along a whole run. *)
Theorem preorder_record_never_lowers : forall tr p,
  bp_le P (qrec p) (qrec (ax_run (X := qlift) tr p)).
Proof.
  induction tr as [| m rest IH]; intro p.
  - apply bp_le_refl.
  - eapply bp_le_trans; [apply (q_step_grows p m) | apply (IH (qstep p m))].
Qed.

(** The lift is a Thiele machine. *)
Theorem preorder_lift_is_thiele : reaches_raise -> ax_thiele qlift qstart.
Proof.
  intros [s0 [tr [c [Hs [He Hup]]]]]. unfold ax_thiele. split; [| split].
  - exact q_toll.
  - exact q_grows.
  - exists (s0, floor, 0), (map QBase tr ++ [QCert c]). split.
    + unfold qstart, qbase, qrec, qledger. simpl. auto.
    + rewrite (ax_run_app A P qlift), q_run_bases. simpl. rewrite He. exact Hup.
Qed.

(** A run that takes the record out of its down-set holds a certify move
    whose check held at that moment and whose raise was strict. *)
Theorem preorder_raise_is_established : forall tr p0,
  ~ bp_le P (qrec (ax_run (X := qlift) tr p0)) (qrec p0) ->
  exists tr1 c tr2, tr = tr1 ++ QCert c :: tr2 /\
    e c (qbase (ax_run (X := qlift) tr1 p0)) = true /\
    ~ bp_le P (up c (qrec (ax_run (X := qlift) tr1 p0)))
              (qrec (ax_run (X := qlift) tr1 p0)).
Proof.
  induction tr as [| m rest IH]; intros p0 H.
  - exfalso. apply H. apply bp_le_refl.
  - change (~ bp_le P (qrec (ax_run (X := qlift) rest (qstep p0 m))) (qrec p0)) in H.
    destruct (bp_leb A P (qrec (ax_run (X := qlift) rest (qstep p0 m)))
                (qrec (qstep p0 m))) eqn:Hle.
    + assert (Hm : ~ bp_le P (qrec (qstep p0 m)) (qrec p0)).
      { intro H1. apply H. eapply bp_le_trans; [exact Hle | exact H1]. }
      destruct p0 as [[b r] l]. destruct m as [i | c].
      * exfalso. apply Hm. apply bp_le_refl.
      * exists [], c, rest. split; [reflexivity |].
        change (e c b = true /\ ~ bp_le P (up c r) r).
        change (~ bp_le P (if e c b then up c r else r) r) in Hm.
        destruct (e c b).
        -- split; [reflexivity | exact Hm].
        -- exfalso. apply Hm. apply bp_le_refl.
    + assert (Hn : ~ bp_le P (qrec (ax_run (X := qlift) rest (qstep p0 m)))
                             (qrec (qstep p0 m))).
      { unfold bp_le. rewrite Hle. discriminate. }
      destruct (IH _ Hn) as [tr1 [c [tr2 [E [He Hr]]]]].
      exists (m :: tr1), c, tr2. split; [rewrite E; reflexivity | split; assumption].
Qed.

Theorem preorder_raise_is_paid : forall tr p0,
  ~ bp_le P (qrec (ax_run (X := qlift) tr p0)) (qrec p0) ->
  ax_total (X := qlift) tr >= 1.
Proof. intros tr p0 H. exact (proj2 (ax_floor_iff_a2 qlift) q_toll tr p0 H). Qed.

(** The cost of a run is at least the number of its strict raises. *)
Theorem preorder_cost_ge_raises : forall tr p,
  ax_total (X := qlift) tr >= ax_exit_count (X := qlift) tr p.
Proof. intros tr p. exact (ax_cost_ge_exits q_toll tr p). Qed.

(** * The four parts, for every strict raise a run makes *)

(** Some run from a start brings the record to p at a base state where the
    check of a claim holds, and that claim raises p strictly, to q. *)
Definition makes_raise (p q : A) : Prop :=
  exists p0 tr c, qstart p0 /\
    qrec (ax_run (X := qlift) tr p0) = p /\
    e c (qbase (ax_run (X := qlift) tr p0)) = true /\
    up c p = q /\ ~ bp_le P q p.

Lemma q_snoc_cert : forall tr p0 c,
  e c (qbase (ax_run (X := qlift) tr p0)) = true ->
  qbase (ax_run (X := qlift) (tr ++ [QCert c]) p0) = qbase (ax_run (X := qlift) tr p0) /\
  qrec (ax_run (X := qlift) (tr ++ [QCert c]) p0) = up c (qrec (ax_run (X := qlift) tr p0)) /\
  qledger (ax_run (X := qlift) (tr ++ [QCert c]) p0) =
    qledger (ax_run (X := qlift) tr p0) + price c.
Proof.
  intros tr p0 c H. rewrite (ax_run_app A P qlift).
  destruct (ax_run (X := qlift) tr p0) as [[b r] l].
  change (e c b = true) in H.
  unfold qbase, qrec, qledger. simpl. rewrite H. auto.
Qed.

(** Collision. *)
Theorem preorder_collision : forall p q, makes_raise p q ->
  exists p0 tr1 tr2, qstart p0 /\
    qerase tr1 = qerase tr2 /\
    qbase (ax_run (X := qlift) tr1 p0) = qbase (ax_run (X := qlift) tr2 p0) /\
    qrec (ax_run (X := qlift) tr1 p0) = p /\
    qrec (ax_run (X := qlift) tr2 p0) = q /\
    bp_le P p q /\ ~ bp_le P q p /\
    qledger (ax_run (X := qlift) tr2 p0) >= qledger (ax_run (X := qlift) tr1 p0) + 1.
Proof.
  intros p q [p0 [tr [c [Hst [Hp [He [Hq Hn]]]]]]].
  destruct (q_snoc_cert tr p0 c He) as [Eb [Er El]].
  exists p0, tr, (tr ++ [QCert c]). split; [exact Hst |].
  split; [rewrite q_erase_app; simpl; rewrite app_nil_r; reflexivity |].
  split; [symmetry; exact Eb |]. split; [exact Hp |].
  split; [rewrite Er, Hp; exact Hq |].
  split; [rewrite <- Hq; apply up_never_lowers |]. split; [exact Hn |].
  rewrite El.
  assert (price c >= 1) by (apply (strict_raise_priced c p); rewrite Hq; exact Hn).
  lia.
Qed.

Lemma q_reach_of : forall p0 tr, qstart p0 -> qreach (ax_run (X := qlift) tr p0).
Proof. intros p0 tr H. exists p0, tr. split; [exact H | reflexivity]. Qed.

(** Independence: no function of the base state gives the record, not even
    up to the equivalence of the order. *)
Theorem preorder_record_independent : forall p q, makes_raise p q ->
  ~ exists f : bs_st B -> A, forall st, qreach st ->
      bp_le P (qrec st) (f (qbase st)) /\ bp_le P (f (qbase st)) (qrec st).
Proof.
  intros p q H [f Hf].
  destruct (preorder_collision p q H)
    as [p0 [tr1 [tr2 [Hst [_ [Hb [H1 [H2 [_ [Hn _]]]]]]]]]].
  destruct (Hf _ (q_reach_of p0 tr1 Hst)) as [_ Ha].
  destruct (Hf _ (q_reach_of p0 tr2 Hst)) as [Hb2 _].
  rewrite H1, Hb in Ha. rewrite H2 in Hb2.
  apply Hn. eapply bp_le_trans; [exact Hb2 | exact Ha].
Qed.

Corollary preorder_record_not_a_function : forall p q, makes_raise p q ->
  ~ exists f : bs_st B -> A, forall st, qreach st -> qrec st = f (qbase st).
Proof.
  intros p q H [f Hf]. apply (preorder_record_independent p q H).
  exists f. intros st Hr. rewrite <- (Hf st Hr). split; apply bp_le_refl.
Qed.

(** Nor the ledger. *)
Theorem preorder_ledger_independent : forall p q, makes_raise p q ->
  ~ exists f : bs_st B -> nat, forall st, qreach st -> qledger st = f (qbase st).
Proof.
  intros p q H [f Hf].
  destruct (preorder_collision p q H)
    as [p0 [tr1 [tr2 [Hst [_ [Hb [_ [_ [_ [_ Hl]]]]]]]]]].
  pose proof (Hf _ (q_reach_of p0 tr1 Hst)) as E1.
  pose proof (Hf _ (q_reach_of p0 tr2 Hst)) as E2.
  rewrite Hb in E1. lia.
Qed.

(** The base transcript of a lifted run: the start's base state, the base
    moves in order, the end's base state. *)
Definition qtranscript : Type := (bs_st B * list (bs_mv B) * bs_st B)%type.

Definition qexplains (st : QState) (t : qtranscript) : Prop :=
  exists p0 tr, qstart p0 /\ ax_run (X := qlift) tr p0 = st /\
    t = (qbase p0, qerase tr, qbase st).

(** The record is at or above a. *)
Definition above (a : A) (st : QState) : Prop := bp_le P a (qrec st).

Definition qver_sound (a : A) (V : qtranscript -> bool) : Prop :=
  forall t, V t = true -> forall st, qexplains st t -> above a st.

Definition qver_complete (a : A) (V : qtranscript -> bool) : Prop :=
  forall st t, above a st -> qexplains st t -> V t = true.

(** No verifier: for every strict raise p < q a run makes and every point a
    that the raise crosses (a <= q, not a <= p), no function of the base
    transcript, computable or not, is sound and complete for "the record is
    at or above a". *)
Theorem preorder_no_verifier : forall p q, makes_raise p q ->
  forall a, bp_le P a q -> ~ bp_le P a p ->
  ~ exists V : qtranscript -> bool, qver_sound a V /\ qver_complete a V.
Proof.
  intros p q H a Haq Hap [V [Hs Hc]].
  destruct (preorder_collision p q H)
    as [p0 [tr1 [tr2 [Hst [He [Hb [H1 [H2 _]]]]]]]].
  set (t := (qbase p0, qerase tr2, qbase (ax_run (X := qlift) tr2 p0))).
  assert (X2 : qexplains (ax_run (X := qlift) tr2 p0) t).
  { exists p0, tr2. split; [exact Hst | split; reflexivity]. }
  assert (X1 : qexplains (ax_run (X := qlift) tr1 p0) t).
  { exists p0, tr1. split; [exact Hst | split; [reflexivity |]].
    unfold t. rewrite He, Hb. reflexivity. }
  assert (A2 : above a (ax_run (X := qlift) tr2 p0)).
  { unfold above. rewrite H2. exact Haq. }
  pose proof (Hc _ t A2 X2) as Vt.
  pose proof (Hs t Vt _ X1) as A1. unfold above in A1. rewrite H1 in A1.
  exact (Hap A1).
Qed.

(** The case a = q: "the record went from p to q or above". *)
Corollary preorder_no_verifier_for_the_raise : forall p q, makes_raise p q ->
  ~ exists V : qtranscript -> bool, qver_sound q V /\ qver_complete q V.
Proof.
  intros p q H.
  assert (Hn : ~ bp_le P q p) by (destruct H as [_ [_ [_ [_ [_ [_ [_ Hn]]]]]]]; exact Hn).
  exact (preorder_no_verifier p q H q (bp_le_refl P q) Hn).
Qed.

(** The full lifted state does decide it. *)
Theorem preorder_full_state_decides : forall a,
  exists V : QState -> bool, forall st, V st = true <-> above a st.
Proof. intro a. exists (fun st => bp_leb A P a (qrec st)). intro st. unfold above, bp_le. tauto. Qed.

(** Every window printed. *)
Theorem preorder_every_window_printed : forall s0 tr, start s0 ->
  qstart (s0, floor, 0) /\
  ax_run (X := qlift) (map QBase tr) (s0, floor, 0) = (brun B tr s0, floor, 0) /\
  ax_total (X := qlift) (map QBase tr) = 0 /\
  qreach (brun B tr s0, floor, 0) /\
  qrec (brun B tr s0, floor, 0) = floor.
Proof.
  intros s0 tr Hs.
  assert (Hst : qstart (s0, floor, 0)).
  { unfold qstart, qbase, qrec, qledger. simpl. auto. }
  split; [exact Hst |]. split; [apply q_run_bases |]. split; [apply q_total_bases |].
  split; [| reflexivity].
  exists (s0, floor, 0), (map QBase tr). split; [exact Hst | apply q_run_bases].
Qed.

End RaiseLift.

Arguments QBase {B C} i.
Arguments QCert {B C} c.

(** * The checklist: ticks that do not come off *)

Section Checklist.

Variable C : Type.
Variable ceqb : C -> C -> bool.
Hypothesis ceqb_eq : forall x y, ceqb x y = true <-> x = y.

Definition ticked (c : C) (S : list C) : bool := existsb (ceqb c) S.
Definition sub (S T : list C) : bool := forallb (fun x => ticked x T) S.
Definition tick (c : C) (S : list C) : list C := if ticked c S then S else c :: S.

Lemma ticked_In : forall c S, ticked c S = true <-> In c S.
Proof.
  intros c S. unfold ticked. rewrite existsb_exists. split.
  - intros [x [Hx E]]. apply ceqb_eq in E. subst. exact Hx.
  - intro H. exists c. split; [exact H | apply ceqb_eq; reflexivity].
Qed.

Lemma sub_incl : forall S T, sub S T = true <-> incl S T.
Proof.
  intros S T. unfold sub. rewrite forallb_forall. split; intros H x Hx.
  - apply ticked_In. apply H. exact Hx.
  - apply ticked_In. apply H. exact Hx.
Qed.

(** Sets of claims under inclusion. *)
Definition checklist_pre : BPre (list C).
Proof.
  refine {| bp_leb := sub |}.
  - intro S. apply sub_incl. apply incl_refl.
  - intros S T U H1 H2. apply sub_incl. apply sub_incl in H1. apply sub_incl in H2.
    eapply incl_tran; eassumption.
Defined.

Lemma tick_never_lowers : forall c S, bp_le checklist_pre S (tick c S).
Proof.
  intros c S. unfold bp_le. simpl. apply sub_incl. unfold tick.
  destruct (ticked c S); [apply incl_refl | apply incl_tl, incl_refl].
Qed.

Lemma tick_In : forall c S x, In x (tick c S) <-> x = c \/ In x S.
Proof.
  intros c S x. unfold tick. destruct (ticked c S) eqn:E.
  - split; [auto |]. intros [-> | H]; [apply ticked_In; exact E | exact H].
  - simpl. split; intros [H | H]; subst; auto.
Qed.

Lemma tick_length : forall c S, length (tick c S) <= 1 + length S.
Proof. intros c S. unfold tick. destruct (ticked c S); simpl; lia. Qed.

Variable B : Base.
Variable start : bs_st B -> Prop.
Variable e : C -> bs_st B -> bool.
Variable price : C -> nat.
Hypothesis price_pos : forall c, price c >= 1.

Definition cl_lift : AxSys (list C) checklist_pre :=
  qlift B (list C) checklist_pre C e tick price.
Definition cl_start : QState B (list C) -> Prop := qstart B start (list C) [].

Lemma cl_priced : forall c r, ~ bp_le checklist_pre (tick c r) r -> price c >= 1.
Proof. intros c r _. apply price_pos. Qed.

Lemma cl_first_tick_raises : forall c, ~ bp_le checklist_pre (tick c []) [].
Proof. intro c. unfold bp_le. simpl. discriminate. Qed.

(** The checklist lift is a Thiele machine as soon as one check can hold. *)
Theorem checklist_lift_is_thiele :
  (exists s0 tr c, start s0 /\ e c (brun B tr s0) = true) ->
  ax_thiele cl_lift cl_start.
Proof.
  intros [s0 [tr [c [Hs He]]]].
  apply (preorder_lift_is_thiele B start (list C) checklist_pre C e tick price []
           tick_never_lowers cl_priced).
  exists s0, tr, c. split; [exact Hs | split; [exact He | apply cl_first_tick_raises]].
Qed.

(** Ticks do not come off. *)
Theorem checklist_ticks_stay : forall tr p c,
  In c (qrec B (list C) p) -> In c (qrec B (list C) (ax_run (X := cl_lift) tr p)).
Proof.
  intros tr p c H.
  pose proof (preorder_record_never_lowers B (list C) checklist_pre C e tick price
                tick_never_lowers tr p) as Hle.
  unfold bp_le in Hle. simpl in Hle. apply sub_incl in Hle. apply Hle. exact H.
Qed.

(** Every tick was made by a certify move for that claim, while its check
    held. *)
Theorem checklist_tick_established : forall tr p0 c,
  ~ In c (qrec B (list C) p0) ->
  In c (qrec B (list C) (ax_run (X := cl_lift) tr p0)) ->
  exists tr1 tr2, tr = tr1 ++ QCert c :: tr2 /\
    e c (qbase B (list C) (ax_run (X := cl_lift) tr1 p0)) = true.
Proof.
  induction tr as [| m rest IH]; intros p0 c Hn Hin.
  - contradiction.
  - destruct (ticked c (qrec B (list C) (qstep B (list C) C e tick price p0 m))) eqn:Et.
    + apply ticked_In in Et. destruct p0 as [[b r] l]. destruct m as [i | c'].
      * exfalso. apply Hn. exact Et.
      * change (~ In c r) in Hn.
        change (In c (if e c' b then tick c' r else r)) in Et.
        destruct (e c' b) eqn:Ec; [| contradiction].
        apply tick_In in Et. destruct Et as [-> | Et]; [| contradiction].
        exists [], rest. split; [reflexivity | exact Ec].
    + assert (Hn' : ~ In c (qrec B (list C) (qstep B (list C) C e tick price p0 m))).
      { intro H. apply ticked_In in H. congruence. }
      destruct (IH _ c Hn' Hin) as [tr1 [tr2 [E He]]].
      exists (m :: tr1), tr2. split; [rewrite E; reflexivity | exact He].
Qed.

(** Every tick is paid for: the number of ticks gained is at most the cost. *)
Theorem checklist_ticks_are_paid : forall tr p,
  length (qrec B (list C) (ax_run (X := cl_lift) tr p)) <=
  length (qrec B (list C) p) + ax_total (X := cl_lift) tr.
Proof.
  induction tr as [| m rest IH]; intro p; [simpl; lia |].
  specialize (IH (qstep B (list C) C e tick price p m)).
  change (ax_run (X := cl_lift) (m :: rest) p)
    with (ax_run (X := cl_lift) rest (qstep B (list C) C e tick price p m)).
  change (ax_total (X := cl_lift) (m :: rest))
    with (qcost B C price m + ax_total (X := cl_lift) rest).
  assert (Hs : length (qrec B (list C) (qstep B (list C) C e tick price p m)) <=
               length (qrec B (list C) p) + qcost B C price m).
  { destruct p as [[b r] l]. destruct m as [i | c]; unfold qrec; simpl; [lia |].
    destruct (e c b); [pose proof (tick_length c r); pose proof (price_pos c); lia | lia]. }
  lia.
Qed.

(** No verifier, tick by tick: for each claim whose check can hold, no
    function of the base transcript is sound and complete for "c is ticked". *)
Theorem checklist_no_verifier_per_tick : forall c,
  (exists s0 tr, start s0 /\ e c (brun B tr s0) = true) ->
  ~ exists V,
      qver_sound B start (list C) checklist_pre C e tick price [] [c] V /\
      qver_complete B start (list C) checklist_pre C e tick price [] [c] V.
Proof.
  intros c [s0 [tr [Hs He]]].
  apply (preorder_no_verifier B start (list C) checklist_pre C e tick price []
           tick_never_lowers cl_priced [] [c]).
  - exists (s0, [], 0), (map QBase tr), c.
    rewrite q_run_bases. unfold qstart, qbase, qrec, qledger. simpl.
    repeat split; auto. apply cl_first_tick_raises.
  - apply bp_le_refl.
  - apply cl_first_tick_raises.
Qed.

End Checklist.

(** * Claims that are points of the order: join and jump *)

Section PointLifts.

Variable B : Base.
Variable start : bs_st B -> Prop.
Variable A : Type.
Variable P : BPre A.
Variable e : A -> bs_st B -> bool.
Variable price : A -> nat.
Hypothesis price_pos : forall a, price a >= 1.
Variable floor : A.

Lemma pl_priced : forall (up : A -> A -> A) c r, ~ bp_le P (up c r) r -> price c >= 1.
Proof. intros up c r _. apply price_pos. Qed.

(** Join: certify-a raises the record to an upper bound of the record and a. *)
Section Join.
Variable join : A -> A -> A.
Hypothesis join_l : forall r a, bp_le P r (join r a).
Hypothesis join_r : forall r a, bp_le P a (join r a).

Definition jn_up (a r : A) : A := join r a.

Theorem join_lift_is_thiele :
  (exists s0 tr a, start s0 /\ e a (brun B tr s0) = true /\ ~ bp_le P a floor) ->
  ax_thiele (qlift B A P A e jn_up price) (qstart B start A floor).
Proof.
  intros [s0 [tr [a [Hs [He Ha]]]]].
  apply (preorder_lift_is_thiele B start A P A e jn_up price floor
           (fun c r => join_l r c) (pl_priced jn_up)).
  exists s0, tr, a. split; [exact Hs | split; [exact He |]].
  intro H. apply Ha. eapply bp_le_trans; [apply (join_r floor a) | exact H].
Qed.

(** A point certified while its check held is below the record from then on. *)
Theorem join_certified_stays_below : forall st a tr,
  e a (qbase B A st) = true ->
  bp_le P a (qrec B A (ax_run (X := qlift B A P A e jn_up price) (QCert a :: tr) st)).
Proof.
  intros [[b r] l] a tr H. change (e a b = true) in H.
  eapply bp_le_trans;
    [| apply (preorder_record_never_lowers B A P A e jn_up price (fun c r => join_l r c) tr)].
  unfold qrec. simpl. rewrite H. apply join_r.
Qed.
End Join.

(** Jump: certify-a moves the record to a when a is above it, and leaves it
    alone otherwise.  No join is asked of the order. *)
Definition jump (a r : A) : A := if bp_leb A P r a then a else r.

Lemma jump_never_lowers : forall a r, bp_le P r (jump a r).
Proof.
  intros a r. unfold jump. destruct (bp_leb A P r a) eqn:E; [exact E | apply bp_le_refl].
Qed.

Hypothesis floor_least : forall x, bp_le P floor x.

Theorem jump_lift_is_thiele :
  (exists s0 tr a, start s0 /\ e a (brun B tr s0) = true /\ ~ bp_le P a floor) ->
  ax_thiele (qlift B A P A e jump price) (qstart B start A floor).
Proof.
  intros [s0 [tr [a [Hs [He Ha]]]]].
  apply (preorder_lift_is_thiele B start A P A e jump price floor
           jump_never_lowers (pl_priced jump)).
  exists s0, tr, a. split; [exact Hs | split; [exact He |]].
  unfold jump. pose proof (floor_least a) as Hf. unfold bp_le in Hf. rewrite Hf. exact Ha.
Qed.

(** A jump that fires lands exactly on the certified point. *)
Theorem jump_lands_on_the_point : forall b r l a,
  e a b = true -> bp_le P r a ->
  qrec B A (qstep B A A e jump price (b, r, l) (QCert a)) = a.
Proof.
  intros b r l a He Hle. unfold qrec. simpl. rewrite He. unfold jump.
  unfold bp_le in Hle. rewrite Hle. reflexivity.
Qed.

End PointLifts.

(** * Only simulate, for a record of any order *)

(** The base with a record written into its state: the reading is g of the
    base state, in the order P, under any price list. *)
Definition encoded_in {A : Type} (P : BPre A) (B : Base) (c : bs_mv B -> nat)
    (g : bs_st B -> A) : AxSys A P :=
  mk_axsys A P (bs_st B) (bs_mv B) (bs_step B) c g.

Lemma enc_run : forall A (P : BPre A) B c (g : bs_st B -> A) tr s,
  ax_run (X := encoded_in P B c g) tr s = brun B tr s.
Proof. intros A P B c g tr. induction tr as [| i rest IH]; intro s; simpl; [reflexivity | apply IH]. Qed.

(** An added rule that takes the encoding anywhere but up breaks permanence,
    whatever the prices. *)
Theorem added_rule_lowers_order : forall A (P : BPre A) B rho (g : bs_st B -> A) s c,
  ~ bp_le P (g s) (g (rho s)) ->
  ~ ax_grows (X := encoded_in P (add_rule B rho) c g).
Proof. intros A P B rho g s c Hn H. apply Hn. exact (H s None). Qed.

(** A free added rule that takes the encoding out of its down-set breaks the
    toll. *)
Theorem added_free_rule_prints_order : forall A (P : BPre A) B rho (g : bs_st B -> A) s c,
  c None = 0 -> ~ bp_le P (g (rho s)) (g s) ->
  ~ ax_a2 (X := encoded_in P (add_rule B rho) c g).
Proof.
  intros A P B rho g s c Hc Hn H. specialize (H s None Hn).
  change (c None >= 1) in H. lia.
Qed.

(** One added rule that moves the encoding to a point not equivalent to
    where it was either lowers it or prints it. *)
Theorem moved_encoding_lowered_or_printed :
  forall A (P : BPre A) B rho (g : bs_st B -> A) s,
  ~ (bp_le P (g s) (g (rho s)) /\ bp_le P (g (rho s)) (g s)) ->
  (forall c, ~ ax_grows (X := encoded_in P (add_rule B rho) c g)) \/
  (forall c, c None = 0 -> ~ ax_a2 (X := encoded_in P (add_rule B rho) c g)).
Proof.
  intros A P B rho g s Hne.
  destruct (bp_leb A P (g s) (g (rho s))) eqn:E.
  - right. intros c Hc. apply (added_free_rule_prints_order A P B rho g s c Hc).
    intro H. apply Hne. split; [exact E | exact H].
  - left. intro c. apply (added_rule_lowers_order A P B rho g s c).
    unfold bp_le. rewrite E. discriminate.
Qed.

Theorem encoded_order_record_not_thiele :
  forall A (P : BPre A) B rho (g : bs_st B -> A) s c,
  c None = 0 ->
  ~ (bp_le P (g s) (g (rho s)) /\ bp_le P (g (rho s)) (g s)) ->
  forall starts, ~ ax_thiele (encoded_in P (add_rule B rho) c g) starts.
Proof.
  intros A P B rho g s c Hc Hne starts [Ha [Hg _]].
  destruct (moved_encoding_lowered_or_printed A P B rho g s Hne) as [H | H];
    [exact (H c Hg) | exact (H c Hc Ha)].
Qed.

(** In any class of bases closed under adding a rule from its repertoire:
    take any encoding g and any strict raise it shows, a state s and a state
    t with g t not below g s.  A rule of the repertoire that sends t back to
    s lowers the encoding: permanence fails under every price list.  A rule
    that sends s to t, added free, prints it: the toll fails. *)
Theorem only_simulate_order :
  forall A (P : BPre A) (Cl : Base -> Prop)
         (R : forall B : Base, (bs_st B -> bs_st B) -> Prop),
  (forall B rho, Cl B -> R B rho -> Cl (add_rule B rho)) ->
  forall B (g : bs_st B -> A) s t, Cl B -> ~ bp_le P (g t) (g s) ->
  (forall rho, R B rho -> rho t = s ->
     Cl (add_rule B rho) /\
     (forall s' i, bs_step (add_rule B rho) s' (Some i) = bs_step B s' i) /\
     (forall c starts, ~ ax_thiele (encoded_in P (add_rule B rho) c g) starts)) /\
  (forall rho, R B rho -> rho s = t ->
     Cl (add_rule B rho) /\
     (forall s' i, bs_step (add_rule B rho) s' (Some i) = bs_step B s' i) /\
     (forall c starts, c None = 0 ->
        ~ ax_thiele (encoded_in P (add_rule B rho) c g) starts)).
Proof.
  intros A P Cl R Hcl B g s t HC Hn. split; intros rho HR E.
  - split; [exact (Hcl B rho HC HR) |]. split; [reflexivity |].
    intros c starts [_ [Hg _]].
    apply (added_rule_lowers_order A P B rho g t c); [| exact Hg]. rewrite E. exact Hn.
  - split; [exact (Hcl B rho HC HR) |]. split; [reflexivity |].
    intros c starts Hc [Ha _].
    apply (added_free_rule_prints_order A P B rho g s c Hc); [| exact Ha]. rewrite E. exact Hn.
Qed.

(** With every rule in the repertoire, nothing is asked of g but that it be
    a member at all.  If the base with the record g written in its state is
    a Thiele machine, the class holds a base with every old move and one
    more that rubs the record out (permanence fails under every price list),
    and one with every old move and one more that prints it (free, the toll
    fails). *)
Theorem encoded_member_only_simulated :
  forall A (P : BPre A) (Cl : Base -> Prop),
  (forall B rho, Cl B -> Cl (add_rule B rho)) ->
  forall B c (g : bs_st B -> A) starts,
  Cl B -> ax_thiele (encoded_in P B c g) starts ->
  (exists rho, Cl (add_rule B rho) /\
     (forall s' i, bs_step (add_rule B rho) s' (Some i) = bs_step B s' i) /\
     (forall c' starts', ~ ax_thiele (encoded_in P (add_rule B rho) c' g) starts')) /\
  (exists rho, Cl (add_rule B rho) /\
     (forall s' i, bs_step (add_rule B rho) s' (Some i) = bs_step B s' i) /\
     (forall c' starts', c' None = 0 ->
        ~ ax_thiele (encoded_in P (add_rule B rho) c' g) starts')).
Proof.
  intros A P Cl Hcl B c g starts HC [_ [_ [s [tr [_ Hd]]]]].
  rewrite enc_run in Hd. change (~ bp_le P (g (brun B tr s)) (g s)) in Hd.
  destruct (only_simulate_order A P Cl (fun _ _ => True)
              (fun B0 rho0 H0 _ => Hcl B0 rho0 H0) B g s (brun B tr s) HC Hd) as [H1 H2].
  split.
  - exists (fun _ => s). apply H1; [exact I | reflexivity].
  - exists (fun _ => brun B tr s). apply H2; [exact I | reflexivity].
Qed.

(** The lifted record survives every added rule. *)
Theorem preorder_lift_survives_added_rules :
  forall B start A (P : BPre A) C (e : C -> bs_st B -> bool) up price floor rho,
  (forall c r, bp_le P r (up c r)) ->
  (forall c r, ~ bp_le P (up c r) r -> price c >= 1) ->
  reaches_raise B start A P C e up floor ->
  ax_thiele (qlift (add_rule B rho) A P C e up price)
            (qstart (add_rule B rho) start A floor) /\
  (forall p m, qrec (add_rule B rho) A
                 (qstep (add_rule B rho) A C e up price p (QBase m)) =
               qrec (add_rule B rho) A p).
Proof.
  intros B start A P C e up price floor rho Hup Hpr [s0 [tr [c [Hs [He Hr]]]]]. split.
  - apply (preorder_lift_is_thiele (add_rule B rho) start A P C e up price floor Hup Hpr).
    exists s0, (map Some tr), c. split; [exact Hs | split; [| exact Hr]].
    rewrite brun_add_rule. exact He.
  - intros [[b r] l] m. reflexivity.
Qed.

Print Assumptions preorder_lift_is_thiele.
Print Assumptions preorder_lift_shadow.
Print Assumptions preorder_ledger_is_total.
Print Assumptions preorder_base_moves_conservative.
Print Assumptions preorder_record_never_lowers.
Print Assumptions preorder_raise_is_established.
Print Assumptions preorder_raise_is_paid.
Print Assumptions preorder_cost_ge_raises.
Print Assumptions preorder_collision.
Print Assumptions preorder_record_independent.
Print Assumptions preorder_record_not_a_function.
Print Assumptions preorder_ledger_independent.
Print Assumptions preorder_no_verifier.
Print Assumptions preorder_no_verifier_for_the_raise.
Print Assumptions preorder_full_state_decides.
Print Assumptions preorder_every_window_printed.
Print Assumptions checklist_lift_is_thiele.
Print Assumptions checklist_ticks_stay.
Print Assumptions checklist_tick_established.
Print Assumptions checklist_ticks_are_paid.
Print Assumptions checklist_no_verifier_per_tick.
Print Assumptions join_lift_is_thiele.
Print Assumptions join_certified_stays_below.
Print Assumptions jump_lift_is_thiele.
Print Assumptions jump_lands_on_the_point.
Print Assumptions added_rule_lowers_order.
Print Assumptions added_free_rule_prints_order.
Print Assumptions moved_encoding_lowered_or_printed.
Print Assumptions encoded_order_record_not_thiele.
Print Assumptions only_simulate_order.
Print Assumptions encoded_member_only_simulated.
Print Assumptions preorder_lift_survives_added_rules.
