(** ShadowLift: the shadow theorem for the general definition.

    Any machine that steps is a base: a type of states, a type of moves,
    a step.  Turing machines, RAMs and the kernel's own axis systems are
    bases.  Given a base, a set of starts and an event the base can reach
    from a start, the lift is the base with a record and a ledger beside it:
    base moves act on the base and cost nothing; one certify move raises the
    record only when the event holds at that moment, and costs 1.

    Results (closed):
      lift_is_thiele              the lift is a Thiele machine (AxThiele's
                                  ax_thiele: toll, permanence, distinction).
      lift_record_established     a raised record was raised by a certify
                                  move made while the event held.
      lift_raise_is_paid          a run that raises the record costs >= 1.
      lift_collision              one start, two runs, the same base state
                                  and the same base transcript; one record
                                  raised, one at the floor; ledgers 1 and 0.
      lift_record_independent     no function of the base state gives the
                                  record on the reachable lifted states.
      lift_ledger_independent     nor the ledger.
      lift_no_verifier            no sound and complete verifier reading the
                                  base transcript (start, base moves, end)
                                  decides "the record has been raised".
      lift_every_window_printed   every reachable base state is the base
                                  state of a reachable lifted state at the
                                  floor, reached at cost 0.
      lift_base_moves_conservative, lift_shadow
                                  base moves act on the base as the base
                                  does and leave record and ledger alone;
                                  forgetting record and ledger gives back
                                  the base run of the base moves.
      encoded_record_not_thiele, only_simulate
                                  a record written into the base state is
                                  not held by the base: in any class closed
                                  under adding a rule, a free added rule that
                                  moves the encoding breaks the toll or
                                  permanence.
      lift_survives_added_rules   the lifted record survives every added
                                  base rule.
      finite_base_cannot_carry_its_price
                                  a base that keeps its own running total in
                                  its state, with one price per move, has
                                  every move free when its states are finite.

    Scope.  Nothing here separates computable functions.  The lift computes
    exactly what its base computes (lift_shadow).  What the theorems say is
    that the record and the ledger are coordinates the base state does not
    carry. *)

From Coq Require Import List Bool Arith.PeanoNat Lia.
Import ListNotations.
From Kernel Require Import AxCore AxThiele.

(** * Bases *)

Record Base : Type := mk_base {
  bs_st : Type;
  bs_mv : Type;
  bs_step : bs_st -> bs_mv -> bs_st
}.

Fixpoint brun (B : Base) (tr : list (bs_mv B)) (s : bs_st B) : bs_st B :=
  match tr with
  | [] => s
  | i :: rest => brun B rest (bs_step B s i)
  end.

(** Every axis system of the kernel is a base: forget its price and its
    reading. *)
Definition ax_base {A : Type} {P : BPre A} (X : AxSys A P) : Base :=
  mk_base (ax_state A P X) (ax_instr A P X) (ax_step A P X).

(** * The lift *)

Section Lift.

Variable B : Base.
Variable start : bs_st B -> Prop.
Variable e : bs_st B -> bool.

Definition LState : Type := (bs_st B * bool * nat)%type.

Inductive lmove : Type :=
| LBase (i : bs_mv B)
| LCertify.

Definition lstep (p : LState) (m : lmove) : LState :=
  let '(b, r, l) := p in
  match m with
  | LBase i => (bs_step B b i, r, l)
  | LCertify => (b, r || e b, l + 1)
  end.

Definition lcost (m : lmove) : nat :=
  match m with LBase _ => 0 | LCertify => 1 end.

Definition lbase (p : LState) : bs_st B := fst (fst p).
Definition lrec (p : LState) : bool := snd (fst p).
Definition lledger (p : LState) : nat := snd p.

Definition lift : AxSys bool two_pre :=
  mk_axsys bool two_pre LState lmove lstep lcost lrec.

Definition lstart (p : LState) : Prop :=
  start (lbase p) /\ lrec p = false /\ lledger p = 0.

Fixpoint erase (tr : list lmove) : list (bs_mv B) :=
  match tr with
  | [] => []
  | LBase i :: rest => i :: erase rest
  | LCertify :: rest => erase rest
  end.

(** The event is reached: some run from some start ends where it holds. *)
Definition reaches : Prop :=
  exists s0 tr, start s0 /\ e (brun B tr s0) = true.

Definition lreach (p : LState) : Prop :=
  exists p0 tr, lstart p0 /\ ax_run (X := lift) tr p0 = p.

Lemma run_bases : forall tr b r l,
  ax_run (X := lift) (map LBase tr) (b, r, l) = (brun B tr b, r, l).
Proof. induction tr as [| i rest IH]; intros b r l; simpl; [reflexivity | apply IH]. Qed.

Lemma total_bases : forall tr, ax_total (X := lift) (map LBase tr) = 0.
Proof. induction tr as [| i rest IH]; simpl; auto. Qed.

Lemma erase_bases : forall tr, erase (map LBase tr) = tr.
Proof. induction tr as [| i rest IH]; simpl; [reflexivity | rewrite IH; reflexivity]. Qed.

Lemma erase_app : forall l1 l2, erase (l1 ++ l2) = erase l1 ++ erase l2.
Proof.
  induction l1 as [| m rest IH]; intro l2; simpl; [reflexivity |].
  destruct m; simpl; rewrite IH; reflexivity.
Qed.

(** Forgetting the record and the ledger gives back the base run. *)
Theorem lift_shadow : forall tr p,
  lbase (ax_run (X := lift) tr p) = brun B (erase tr) (lbase p).
Proof.
  induction tr as [| m rest IH]; intros [[b r] l]; [reflexivity |].
  destruct m; simpl; rewrite IH; reflexivity.
Qed.

(** The ledger is the running total of the prices. *)
Theorem lift_ledger_is_total : forall tr p,
  lledger (ax_run (X := lift) tr p) = lledger p + ax_total (X := lift) tr.
Proof.
  induction tr as [| m rest IH]; intros [[b r] l].
  - unfold lledger. simpl. lia.
  - destruct m; simpl; rewrite IH; unfold lledger; simpl; lia.
Qed.

(** Base moves act on the base as the base does and leave the record and
    the ledger alone. *)
Theorem lift_base_moves_conservative : forall p i,
  lbase (lstep p (LBase i)) = bs_step B (lbase p) i /\
  lrec (lstep p (LBase i)) = lrec p /\
  lledger (lstep p (LBase i)) = lledger p /\
  lcost (LBase i) = 0.
Proof. intros [[b r] l] i. repeat split. Qed.

(** The lift is a Thiele machine. *)
Theorem lift_is_thiele : reaches -> ax_thiele lift lstart.
Proof.
  intros [s0 [tr [Hs0 He]]]. unfold ax_thiele. split; [| split].
  - intros [[b r] l] m Hex. destruct m.
    + exfalso. unfold ax_exits in Hex. simpl in Hex. apply Hex. apply bp_le_refl.
    + simpl. lia.
  - intros [[b r] l] m. destruct m; simpl.
    + apply bp_le_refl.
    + apply (proj2 (two_le _ _)). unfold lrec. simpl. intro H. rewrite H. reflexivity.
  - exists (s0, false, 0), (map LBase tr ++ [LCertify]). split.
    + unfold lstart, lbase, lrec, lledger. simpl. auto.
    + rewrite (ax_run_app bool two_pre lift), run_bases. simpl.
      unfold bp_le, lrec. simpl. rewrite He. simpl. discriminate.
Qed.

(** A raised record was raised by a certify move made while the event
    held: the box is established, not only paid for. *)
Theorem lift_record_established : forall tr p0,
  lrec p0 = false -> lrec (ax_run (X := lift) tr p0) = true ->
  exists tr1 tr2, tr = tr1 ++ LCertify :: tr2 /\
    e (lbase (ax_run (X := lift) tr1 p0)) = true.
Proof.
  induction tr as [| m rest IH]; intros [[b r] l] H0 H1.
  - simpl in H1. rewrite H0 in H1. discriminate.
  - destruct m as [i |].
    + destruct (IH (bs_step B b i, r, l) H0 H1) as [tr1 [tr2 [E Hx]]].
      exists (LBase i :: tr1), tr2. split; [rewrite E; reflexivity | exact Hx].
    + destruct (e b) eqn:Eb.
      * exists [], rest. split; [reflexivity | exact Eb].
      * assert (H0' : lrec (b, r || e b, l + 1) = false).
        { unfold lrec in *. simpl in *. rewrite H0, Eb. reflexivity. }
        destruct (IH (b, r || e b, l + 1) H0' H1) as [tr1 [tr2 [E Hx]]].
        exists (LCertify :: tr1), tr2. split; [rewrite E; reflexivity | exact Hx].
Qed.

(** Raising the record costs at least 1. *)
Theorem lift_raise_is_paid : forall tr p0,
  lrec p0 = false -> lrec (ax_run (X := lift) tr p0) = true ->
  ax_total (X := lift) tr >= 1.
Proof.
  intros tr p0 H0 H1.
  destruct (lift_record_established tr p0 H0 H1) as [tr1 [tr2 [E _]]].
  subst tr. rewrite (ax_total_app bool two_pre lift). simpl. lia.
Qed.

(** * The four parts *)

(** Collision: one start, two runs, the same base state and the same base
    transcript; one record raised, one at the floor; ledgers 1 and 0. *)
Theorem lift_collision : forall s0 tr, start s0 -> e (brun B tr s0) = true ->
  lstart (s0, false, 0) /\
  erase (map LBase tr ++ [LCertify]) = tr /\
  erase (map LBase tr) = tr /\
  lbase (ax_run (X := lift) (map LBase tr ++ [LCertify]) (s0, false, 0)) = brun B tr s0 /\
  lbase (ax_run (X := lift) (map LBase tr) (s0, false, 0)) = brun B tr s0 /\
  lrec (ax_run (X := lift) (map LBase tr ++ [LCertify]) (s0, false, 0)) = true /\
  lrec (ax_run (X := lift) (map LBase tr) (s0, false, 0)) = false /\
  lledger (ax_run (X := lift) (map LBase tr ++ [LCertify]) (s0, false, 0)) = 1 /\
  lledger (ax_run (X := lift) (map LBase tr) (s0, false, 0)) = 0.
Proof.
  intros s0 tr Hs He.
  rewrite erase_app, erase_bases, (ax_run_app bool two_pre lift), run_bases.
  simpl. rewrite app_nil_r.
  unfold lstart, lbase, lrec, lledger. simpl. rewrite He.
  repeat split; auto.
Qed.

Lemma lreach_of : forall p0 tr, lstart p0 -> lreach (ax_run (X := lift) tr p0).
Proof. intros p0 tr H. exists p0, tr. split; [exact H | reflexivity]. Qed.

(** Independence: no function of the base state gives the record. *)
Theorem lift_record_independent : reaches ->
  ~ exists f : bs_st B -> bool, forall p, lreach p -> lrec p = f (lbase p).
Proof.
  intros [s0 [tr [Hs He]]] [f Hf].
  destruct (lift_collision s0 tr Hs He)
    as [Hst [_ [_ [Hb1 [Hb2 [Hr1 [Hr2 _]]]]]]].
  pose proof (Hf _ (lreach_of _ (map LBase tr ++ [LCertify]) Hst)) as E1.
  pose proof (Hf _ (lreach_of _ (map LBase tr) Hst)) as E2.
  rewrite Hb1, Hr1 in E1. rewrite Hb2, Hr2 in E2. congruence.
Qed.

(** Nor the ledger. *)
Theorem lift_ledger_independent : reaches ->
  ~ exists f : bs_st B -> nat, forall p, lreach p -> lledger p = f (lbase p).
Proof.
  intros [s0 [tr [Hs He]]] [f Hf].
  destruct (lift_collision s0 tr Hs He)
    as [Hst [_ [_ [Hb1 [Hb2 [_ [_ [Hl1 Hl2]]]]]]]].
  pose proof (Hf _ (lreach_of _ (map LBase tr ++ [LCertify]) Hst)) as E1.
  pose proof (Hf _ (lreach_of _ (map LBase tr) Hst)) as E2.
  rewrite Hb1, Hl1 in E1. rewrite Hb2, Hl2 in E2. congruence.
Qed.

(** The base transcript of a lifted run: the start's base state, the base
    moves in order, and the end's base state.  The certify moves are what
    the base does not see. *)
Definition btranscript : Type := (bs_st B * list (bs_mv B) * bs_st B)%type.

Definition explains (p : LState) (t : btranscript) : Prop :=
  exists p0 tr, lstart p0 /\ ax_run (X := lift) tr p0 = p /\
    t = (lbase p0, erase tr, lbase p).

Definition raised (p : LState) : Prop := lrec p = true.

Definition ver_sound (V : btranscript -> bool) : Prop :=
  forall t, V t = true -> forall p, explains p t -> raised p.

Definition ver_complete (V : btranscript -> bool) : Prop :=
  forall p t, raised p -> explains p t -> V t = true.

(** No verifier: no function of the base transcript, computable or not, is
    sound and complete for "the record has been raised". *)
Theorem lift_no_verifier : reaches ->
  ~ exists V : btranscript -> bool, ver_sound V /\ ver_complete V.
Proof.
  intros [s0 [tr [Hs He]]] [V [Hsound Hcomp]].
  destruct (lift_collision s0 tr Hs He)
    as [Hst [He1 [He2 [Hb1 [Hb2 [Hr1 [Hr2 _]]]]]]].
  set (t := (s0, tr, brun B tr s0)).
  assert (X1 : explains (ax_run (X := lift) (map LBase tr ++ [LCertify]) (s0, false, 0)) t).
  { exists (s0, false, 0), (map LBase tr ++ [LCertify]).
    split; [exact Hst | split; [reflexivity |]]. rewrite Hb1, He1. reflexivity. }
  assert (X2 : explains (ax_run (X := lift) (map LBase tr) (s0, false, 0)) t).
  { exists (s0, false, 0), (map LBase tr).
    split; [exact Hst | split; [reflexivity |]]. rewrite Hb2, He2. reflexivity. }
  pose proof (Hcomp _ t Hr1 X1) as Vt.
  pose proof (Hsound t Vt _ X2) as R2. unfold raised in R2. congruence.
Qed.

(** The full lifted state does decide it: the record is read off it. *)
Theorem lift_full_state_decides :
  exists V : LState -> bool, forall p, V p = true <-> raised p.
Proof. exists lrec. intro p. unfold raised. tauto. Qed.

(** Every window printed: every reachable base state is the base state of
    a reachable lifted state at the floor, reached at cost 0. *)
Theorem lift_every_window_printed : forall s0 tr, start s0 ->
  lstart (s0, false, 0) /\
  ax_run (X := lift) (map LBase tr) (s0, false, 0) = (brun B tr s0, false, 0) /\
  ax_total (X := lift) (map LBase tr) = 0 /\
  lreach (brun B tr s0, false, 0) /\
  lrec (brun B tr s0, false, 0) = false.
Proof.
  intros s0 tr Hs.
  assert (Hst : lstart (s0, false, 0)).
  { unfold lstart, lbase, lrec, lledger. simpl. auto. }
  split; [exact Hst |]. split; [apply run_bases |]. split; [apply total_bases |].
  split; [| reflexivity].
  exists (s0, false, 0), (map LBase tr). split; [exact Hst | apply run_bases].
Qed.

End Lift.

Arguments LBase {B} i.
Arguments LCertify {B}.

(** The lift of any axis system of the kernel, at any event it reaches. *)
Corollary ax_lift_is_thiele : forall (A : Type) (P : BPre A) (X : AxSys A P)
    (start : ax_state A P X -> Prop) (e : ax_state A P X -> bool),
  reaches (ax_base X) start e -> ax_thiele (lift (ax_base X) e) (lstart (ax_base X) start).
Proof. intros. apply lift_is_thiele. assumption. Qed.

(** * Only simulate: a record written into the base state *)

(** A base with one more rule: the old moves, and one new move that
    applies the rule. *)
Definition add_rule (B : Base) (rho : bs_st B -> bs_st B) : Base :=
  mk_base (bs_st B) (option (bs_mv B))
    (fun s m => match m with None => rho s | Some i => bs_step B s i end).

Lemma add_rule_old_moves : forall B rho s i,
  bs_step (add_rule B rho) s (Some i) = bs_step B s i.
Proof. reflexivity. Qed.

Lemma brun_add_rule : forall B rho tr s,
  brun (add_rule B rho) (map Some tr) s = brun B tr s.
Proof. intros B rho tr. induction tr as [| i rest IH]; intro s; simpl; [reflexivity | apply IH]. Qed.

(** The base with a record written into its state: the reading is g of
    the base state, under any price list. *)
Definition encoded (B : Base) (c : bs_mv B -> nat) (g : bs_st B -> bool)
    : AxSys bool two_pre :=
  mk_axsys bool two_pre (bs_st B) (bs_mv B) (bs_step B) c g.

(** An added rule that lowers the encoding breaks permanence, whatever the
    prices. *)
Theorem added_rule_lowers : forall B rho g s c,
  g s = true -> g (rho s) = false ->
  ~ ax_grows (X := encoded (add_rule B rho) c g).
Proof.
  intros B rho g s c Hs Hr H. specialize (H s None).
  unfold bp_le in H. simpl in H. rewrite Hs, Hr in H. discriminate.
Qed.

(** A free added rule that raises the encoding breaks the toll. *)
Theorem added_free_rule_prints : forall B rho g s c,
  c None = 0 -> g s = false -> g (rho s) = true ->
  ~ ax_a2 (X := encoded (add_rule B rho) c g).
Proof.
  intros B rho g s c Hc Hs Hr H.
  assert (Hex : ax_exits (X := encoded (add_rule B rho) c g) s None).
  { unfold ax_exits, bp_le. simpl. rewrite Hs, Hr. discriminate. }
  specialize (H s None Hex). simpl in H. lia.
Qed.

(** A free added rule that moves the encoding either way puts the encoded
    record outside the class, for every choice of starts. *)
Theorem encoded_record_not_thiele : forall B rho g s c,
  c None = 0 -> g (rho s) <> g s ->
  forall starts, ~ ax_thiele (encoded (add_rule B rho) c g) starts.
Proof.
  intros B rho g s c Hc Hne starts [Ha [Hg _]].
  destruct (g s) eqn:Es, (g (rho s)) eqn:Er; try (apply Hne; reflexivity).
  - exact (added_rule_lowers B rho g s c Es Er Hg).
  - exact (added_free_rule_prints B rho g s c Hc Es Er Ha).
Qed.

(** In any class of bases closed under adding a rule from its repertoire,
    a record encoded in the base state is not held by the model: the class
    holds a base that keeps every old move and has one more, free, that
    lowers the encoding, and with it the encoded record is not a Thiele
    machine under any price list and any starts. *)
Theorem only_simulate :
  forall (C : Base -> Prop) (R : forall B : Base, (bs_st B -> bs_st B) -> Prop),
  (forall B rho, C B -> R B rho -> C (add_rule B rho)) ->
  forall B (g : bs_st B -> bool) rho s,
    C B -> R B rho -> g s = true -> g (rho s) = false ->
    C (add_rule B rho) /\
    (forall s' i, bs_step (add_rule B rho) s' (Some i) = bs_step B s' i) /\
    g (bs_step (add_rule B rho) s None) = false /\
    (forall c starts, ~ ax_thiele (encoded (add_rule B rho) c g) starts).
Proof.
  intros C R Hclosed B g rho s HC HR Hs Hr.
  split; [exact (Hclosed B rho HC HR) |]. split; [reflexivity |].
  split; [exact Hr |].
  intros c starts [_ [Hg _]]. exact (added_rule_lowers B rho g s c Hs Hr Hg).
Qed.

(** The lifted record survives every added rule: no base move, old or new,
    touches it, and the lift of the extended base is still a member. *)
Theorem lift_survives_added_rules : forall B start e rho,
  reaches B start e ->
  ax_thiele (lift (add_rule B rho) e) (lstart (add_rule B rho) start) /\
  (forall p m, lrec (add_rule B rho) (lstep (add_rule B rho) e p (LBase m)) =
               lrec (add_rule B rho) p).
Proof.
  intros B start e rho [s0 [tr [Hs He]]]. split.
  - apply lift_is_thiele. exists s0, (map Some tr). split; [exact Hs |].
    rewrite brun_add_rule. exact He.
  - intros [[b r] l] m. reflexivity.
Qed.

(** * A finite base cannot carry its own price *)

(** A base that keeps its own running total in its state, under one price
    per move, has every move free when its states can be listed. *)
Theorem finite_base_cannot_carry_its_price :
  forall (B : Base) (c : bs_mv B -> nat) (mu : bs_st B -> nat),
  (forall s i, mu (bs_step B s i) = mu s + c i) ->
  forall (s0 : bs_st B) (all : list (bs_st B)), (forall s, In s all) ->
  forall i, c i = 0.
Proof.
  intros B c mu Hmu s0 all Hall i.
  assert (Hmax : exists s, forall t, In t (s0 :: all) -> mu t <= mu s).
  { generalize (s0 :: all) as l. induction l as [| a l IH].
    - exists s0. intros t [].
    - destruct IH as [s Hs]. destruct (Compare_dec.le_lt_dec (mu a) (mu s)) as [Hle | Hlt].
      + exists s. intros t [<- | Ht]; [exact Hle | apply Hs; exact Ht].
      + exists a. intros t [<- | Ht]; [lia | pose proof (Hs t Ht); lia]. }
  destruct Hmax as [s Hs].
  pose proof (Hs (bs_step B s i) (or_intror (Hall _))) as H1.
  rewrite Hmu in H1. lia.
Qed.

(** So a finite base with the certify move added as one more rule, priced
    1 while its own moves are free, has no running total in its state.
    The lift keeps that total beside the base, in a coordinate with
    endlessly many values. *)
Corollary finite_base_cannot_carry_the_lift_price :
  forall (B : Base) (rho : bs_st B -> bs_st B) (s0 : bs_st B) (all : list (bs_st B)),
  (forall s, In s all) ->
  ~ exists mu : bs_st B -> nat, forall s m,
      mu (bs_step (add_rule B rho) s m) =
      mu s + match m with None => 1 | Some _ => 0 end.
Proof.
  intros B rho s0 all Hall [mu Hmu].
  pose proof (finite_base_cannot_carry_its_price (add_rule B rho)
                (fun m => match m with None => 1 | Some _ => 0 end) mu Hmu s0 all Hall None)
    as H.
  discriminate H.
Qed.

Print Assumptions lift_is_thiele.
Print Assumptions lift_record_established.
Print Assumptions lift_raise_is_paid.
Print Assumptions lift_shadow.
Print Assumptions lift_ledger_is_total.
Print Assumptions lift_base_moves_conservative.
Print Assumptions lift_collision.
Print Assumptions lift_record_independent.
Print Assumptions lift_ledger_independent.
Print Assumptions lift_no_verifier.
Print Assumptions lift_full_state_decides.
Print Assumptions lift_every_window_printed.
Print Assumptions ax_lift_is_thiele.
Print Assumptions added_rule_lowers.
Print Assumptions added_free_rule_prints.
Print Assumptions encoded_record_not_thiele.
Print Assumptions only_simulate.
Print Assumptions lift_survives_added_rules.
Print Assumptions finite_base_cannot_carry_its_price.
Print Assumptions finite_base_cannot_carry_the_lift_price.
