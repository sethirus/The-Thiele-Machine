(** ShadowTuring: the kernel's Turing-machine model as a base.

    The model is ProperSubsumption's: a table [TM_Delta] from (state,
    symbol) to an optional transition, one step [tm_step] that returns None
    where the table has no entry.  As a base it has one move, the step,
    with a halted configuration staying put.

    Results (closed):
      tm_lift_is_thiele         every Turing machine, at any event it
                                reaches, lifts to a Thiele machine.
      tm_lift_no_verifier       its base transcript never decides whether
                                the record was raised.
      tm_add_extends, tm_add_step_agrees, tm_added_rule_fires
                                filling one empty entry of a table keeps
                                every old entry and every old step, and the
                                new entry fires where the old machine halted.
      tm_record_not_held        any record written into the configuration
                                that one transition can lower is lowered by
                                a table that agrees with the old one
                                wherever the old one is defined; with that
                                table the encoded record fails permanence
                                under any prices.
      tm_checked_rubbed_out     "checked" under the head, where the machine
                                halts: one added rule rubs it out.
      tm_checked_printed_unchecked
                                and one added rule prints it without any
                                check; with the step free, as in Turing's
                                model, that breaks the toll.

    Scope: a Turing machine and its lift compute the same functions; this
    is about the record, not about what is computable. *)

From Coq Require Import List Bool Arith.PeanoNat Lia.
Import ListNotations.
From Kernel Require Import AxCore AxThiele ProperSubsumption.
From Kernel Require Import ShadowLift.
Import ProperSubsumption.

Definition tm_next_conf (delta : TM_Delta) (c : TM_Config) : TM_Config :=
  match tm_step delta c with Some c' => c' | None => c end.

Definition tm_base (delta : TM_Delta) : Base :=
  mk_base TM_Config unit (fun c _ => tm_next_conf delta c).

Corollary tm_lift_is_thiele : forall delta start e,
  reaches (tm_base delta) start e ->
  ax_thiele (lift (tm_base delta) e) (lstart (tm_base delta) start).
Proof. intros. apply lift_is_thiele. assumption. Qed.

Corollary tm_lift_no_verifier : forall delta start e,
  reaches (tm_base delta) start e ->
  ~ exists V, ver_sound (tm_base delta) start e V /\ ver_complete (tm_base delta) start e V.
Proof. intros. apply lift_no_verifier. assumption. Qed.

(** Filling the entry (q, a) of a table. *)
Definition tm_add (delta : TM_Delta) (q : TM_State) (a : Symbol) (t : TM_Transition)
    : TM_Delta :=
  fun q' a' => if Nat.eqb q' q && Nat.eqb a' a then Some t else delta q' a'.

Definition tm_apply (t : TM_Transition) (c : TM_Config) : TM_Config :=
  {| tm_state := tm_next t;
     tm_tape := move_tape (tm_move t) (write_tape (tm_write t) (tm_tape c)) |}.

Theorem tm_add_extends : forall delta q a t, delta q a = None ->
  forall q' a', delta q' a' <> None -> tm_add delta q a t q' a' = delta q' a'.
Proof.
  intros delta q a t Hn q' a' Hd. unfold tm_add.
  destruct (Nat.eqb q' q && Nat.eqb a' a) eqn:E; [| reflexivity].
  apply andb_true_iff in E. destruct E as [E1 E2].
  apply Nat.eqb_eq in E1. apply Nat.eqb_eq in E2. subst. contradiction.
Qed.

Theorem tm_add_step_agrees : forall delta q a t c, delta q a = None ->
  delta (tm_state c) (tape_head (tm_tape c)) <> None ->
  tm_step (tm_add delta q a t) c = tm_step delta c.
Proof.
  intros delta q a t c Hn Hd. unfold tm_step. rewrite (tm_add_extends delta q a t Hn _ _ Hd).
  reflexivity.
Qed.

Theorem tm_added_rule_fires : forall delta t c,
  tm_step (tm_add delta (tm_state c) (tape_head (tm_tape c)) t) c = Some (tm_apply t c).
Proof. intros delta t c. unfold tm_step, tm_add. rewrite !Nat.eqb_refl. reflexivity. Qed.

(** A record written into the configuration is not held by the model. *)
Theorem tm_record_not_held : forall delta (g : TM_Config -> bool) c t,
  delta (tm_state c) (tape_head (tm_tape c)) = None ->
  g c = true -> g (tm_apply t c) = false ->
  (forall q' a', delta q' a' <> None ->
     tm_add delta (tm_state c) (tape_head (tm_tape c)) t q' a' = delta q' a') /\
  tm_step (tm_add delta (tm_state c) (tape_head (tm_tape c)) t) c = Some (tm_apply t c) /\
  (forall (price : unit -> nat) starts,
     ~ ax_thiele (encoded (tm_base (tm_add delta (tm_state c) (tape_head (tm_tape c)) t))
                   price g) starts).
Proof.
  intros delta g c t Hn Hg Hl.
  split; [apply (tm_add_extends delta _ _ t Hn) |].
  split; [apply tm_added_rule_fires |].
  intros price starts [_ [Hgrow _]]. specialize (Hgrow c tt).
  unfold bp_le in Hgrow. simpl in Hgrow. unfold tm_next_conf in Hgrow.
  rewrite tm_added_rule_fires, Hg, Hl in Hgrow. discriminate.
Qed.

(** "checked" is the symbol chk under the head. *)
Definition checked (chk : Symbol) (c : TM_Config) : bool :=
  Nat.eqb (tape_head (tm_tape c)) chk.

Definition rub (q : TM_State) : TM_Transition :=
  {| tm_write := blank; tm_move := Stay; tm_next := q |}.

Definition print (chk : Symbol) (q : TM_State) : TM_Transition :=
  {| tm_write := chk; tm_move := Stay; tm_next := q |}.

(** Where a machine halts on "checked", one added rule rubs it out. *)
Theorem tm_checked_rubbed_out : forall delta chk c,
  chk <> blank -> delta (tm_state c) (tape_head (tm_tape c)) = None ->
  checked chk c = true ->
  (forall q' a', delta q' a' <> None ->
     tm_add delta (tm_state c) (tape_head (tm_tape c)) (rub (tm_state c)) q' a' = delta q' a') /\
  exists c', tm_step (tm_add delta (tm_state c) (tape_head (tm_tape c)) (rub (tm_state c))) c
               = Some c' /\ checked chk c' = false /\ tm_state c' = tm_state c.
Proof.
  intros delta chk c Hb Hn Hc.
  split; [apply (tm_add_extends delta _ _ _ Hn) |].
  exists (tm_apply (rub (tm_state c)) c). split; [apply tm_added_rule_fires |].
  split; [| reflexivity].
  unfold checked, tm_apply, rub. simpl. destruct chk as [| k]; [exfalso; apply Hb; reflexivity | reflexivity].
Qed.

(** Where a machine halts without "checked", one added rule prints it, and
    no check runs; with the step free the encoded record breaks the toll. *)
Theorem tm_checked_printed_unchecked : forall delta chk c,
  delta (tm_state c) (tape_head (tm_tape c)) = None ->
  checked chk c = false ->
  (forall q' a', delta q' a' <> None ->
     tm_add delta (tm_state c) (tape_head (tm_tape c)) (print chk (tm_state c)) q' a'
       = delta q' a') /\
  (exists c', tm_step (tm_add delta (tm_state c) (tape_head (tm_tape c)) (print chk (tm_state c))) c
                = Some c' /\ checked chk c' = true) /\
  ~ ax_a2 (X := encoded (tm_base (tm_add delta (tm_state c) (tape_head (tm_tape c))
                                   (print chk (tm_state c))))
                 (fun _ => 0) (checked chk)).
Proof.
  intros delta chk c Hn Hc.
  assert (Hup : checked chk (tm_apply (print chk (tm_state c)) c) = true).
  { unfold checked, tm_apply, print. simpl. apply Nat.eqb_refl. }
  split; [apply (tm_add_extends delta _ _ _ Hn) |].
  split; [exists (tm_apply (print chk (tm_state c)) c); split; [apply tm_added_rule_fires | exact Hup] |].
  intro Ha.
  assert (Hex : ax_exits (X := encoded (tm_base (tm_add delta (tm_state c) (tape_head (tm_tape c))
                                   (print chk (tm_state c)))) (fun _ => 0) (checked chk)) c tt).
  { unfold ax_exits, bp_le. simpl. unfold tm_next_conf. rewrite tm_added_rule_fires, Hup, Hc.
    discriminate. }
  specialize (Ha c tt Hex). simpl in Ha. lia.
Qed.

Print Assumptions tm_lift_is_thiele.
Print Assumptions tm_lift_no_verifier.
Print Assumptions tm_add_extends.
Print Assumptions tm_add_step_agrees.
Print Assumptions tm_added_rule_fires.
Print Assumptions tm_record_not_held.
Print Assumptions tm_checked_rubbed_out.
Print Assumptions tm_checked_printed_unchecked.
