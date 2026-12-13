(* SCOPE NOTE: standalone proof scope. For Claims 73c and 73d the states,
   chances and steps are written out here with whole-number and rational
   weights; the thermal chances of a bath and the physical reading of a
   reshuffle as a lossless step stay on the page and in ch20_heat_floor.py. *)
(* Chapter twenty: a driver that breaks the heat floor, and why a warm finite
   bath cannot reset exactly.

   Part one, the driver (Claim 73c).  A whole state is (memory, bath spin,
   driver), three bits.  The memory and the bath spin start fair and
   independent and the driver is memory XOR bath.  Weights are counted in
   quarters over the eight states.  The step
       U (m, b, d) = (m XOR b XOR d, b, d)
   undoes itself, so it loses nothing; it leaves the bath spin and the driver
   alone, so no energy moves whatever the bath's energies are; and it sets the
   memory to 0 on every start that can occur.  The driver is independent of
   the memory and of the bath taken one at a time, but not of the two taken
   together.

     driver_step_undoes_itself          U (U s) = s
     driver_step_one_to_one             different starts, different finishes
     driver_step_keeps_bath_and_driver  bath spin and driver unchanged
     driver_moves_no_heat               the bath's mean energy is unchanged,
                                        for every energy assignment
     driver_resets_the_memory           the memory reads 0 on every start that
                                        occurs; before, it was fair
     driver_apart_from_each             memory/driver, bath/driver and
                                        memory/bath are independent, exactly
     driver_not_apart_from_the_pair     at every one of the eight states the
                                        joint chance differs from the product
                                        of the pair's chance and the driver's
     bath_and_driver_tell_the_memory    m = b XOR d on every start that occurs

   Part two, no exact reset (Claim 73d, first sentence and the count after it).
   States are (memory, bath state i) with i < b.  A step W gives each start s
   and finish t a weight W s t >= 0; it keeps the even spread when every
   finish receives total transition weight one.  Only that and the weights
   being nonnegative are used below, so the floor holds whether or not each
   start's weights add to one.

     one_to_one_cannot_reset            a one-to-one step on the 2b states
                                        leaves some start at memory one
     wrong_finish_floor                 if every start has chance at least u,
                                        a step keeping the even spread leaves
                                        chance at least b u on memory one
     no_exact_reset_from_a_full_bath    memory chances and bath chances all
                                        positive and independent: the chance
                                        left on memory one is positive *)

From Coq Require Import Bool List Arith Lia ZArith QArith.
Import ListNotations.

Module DriverControl.
Local Open Scope nat_scope.

Definition state : Type := (bool * bool * bool)%type.
Definition mem (s : state) : bool := fst (fst s).
Definition bath (s : state) : bool := snd (fst s).
Definition drv (s : state) : bool := snd s.

Definition step (s : state) : state :=
  let '(m, b, d) := s in (xorb m (xorb b d), b, d).

Definition bits : list bool := [false; true].
Definition all8 : list state :=
  flat_map (fun m => flat_map (fun b => map (fun d => (m, b, d)) bits) bits) bits.

(* Starting weight in quarters: memory and bath fair and independent, the
   driver their XOR. *)
Definition start (s : state) : nat :=
  let '(m, b, d) := s in if Bool.eqb d (xorb m b) then 1 else 0.

(* Total weight of the states satisfying P. *)
Definition mass (w : state -> nat) (P : state -> bool) : nat :=
  fold_right (fun s acc => (if P s then w s else 0) + acc) 0 all8.

Definition state_eqb (s t : state) : bool :=
  Bool.eqb (mem s) (mem t) && Bool.eqb (bath s) (bath t) && Bool.eqb (drv s) (drv t).

(* Weight after the step: everything that lands on t. *)
Definition after (t : state) : nat := mass start (fun s => state_eqb (step s) t).

Theorem driver_step_undoes_itself s : step (step s) = s.
Proof. destruct s as [[m b] d]; destruct m, b, d; reflexivity. Qed.

Theorem driver_step_one_to_one s t : step s = step t -> s = t.
Proof.
  intros H. rewrite <- (driver_step_undoes_itself s), <- (driver_step_undoes_itself t).
  rewrite H. reflexivity.
Qed.

Theorem driver_step_keeps_bath_and_driver s :
  bath (step s) = bath s /\ drv (step s) = drv s.
Proof. destruct s as [[m b] d]; split; reflexivity. Qed.

(* Mean bath energy in quarters, before and after, for any energies. *)
Definition energy (w : state -> nat) (E : bool -> Z) : Z :=
  fold_right (fun s acc => (Z.of_nat (w s) * E (bath s) + acc)%Z) 0%Z all8.

Lemma after_is_start_of_step t : after t = start (step t).
Proof. destruct t as [[m b] d]; destruct m, b, d; reflexivity. Qed.

Theorem driver_moves_no_heat (E : bool -> Z) : energy after E = energy start E.
Proof.
  unfold energy. cbn [all8 bits flat_map map fold_right app].
  rewrite !after_is_start_of_step. cbn [start step xorb Bool.eqb bath fst snd Z.of_nat].
  ring.
Qed.

Theorem driver_resets_the_memory :
  (forall s, start s = 1 -> mem (step s) = false) /\
  mass start (fun s => negb (mem s)) = 2 /\ mass start mem = 2 /\
  mass after (fun s => negb (mem s)) = 4 /\ mass after mem = 0.
Proof.
  split; [|vm_compute; repeat split].
  intros [[m b] d]. destruct m, b, d; cbv; congruence.
Qed.

(* Independence, in quarters: chance(x, y) = chance(x) chance(y) reads
   4 w(x, y) = w(x) w(y) when the total weight is 4. *)
Theorem driver_apart_from_each :
  mass start (fun _ => true) = 4 /\
  (forall u v, 4 * mass start (fun s => Bool.eqb (mem s) u && Bool.eqb (drv s) v)
               = mass start (fun s => Bool.eqb (mem s) u) * mass start (fun s => Bool.eqb (drv s) v)) /\
  (forall u v, 4 * mass start (fun s => Bool.eqb (bath s) u && Bool.eqb (drv s) v)
               = mass start (fun s => Bool.eqb (bath s) u) * mass start (fun s => Bool.eqb (drv s) v)) /\
  (forall u v, 4 * mass start (fun s => Bool.eqb (mem s) u && Bool.eqb (bath s) v)
               = mass start (fun s => Bool.eqb (mem s) u) * mass start (fun s => Bool.eqb (bath s) v)).
Proof. split; [reflexivity|]. repeat split; intros [] []; reflexivity. Qed.

Theorem driver_not_apart_from_the_pair u v x :
  4 * mass start (fun s => Bool.eqb (mem s) u && Bool.eqb (bath s) v && Bool.eqb (drv s) x)
  <> mass start (fun s => Bool.eqb (mem s) u && Bool.eqb (bath s) v)
     * mass start (fun s => Bool.eqb (drv s) x).
Proof. destruct u, v, x; cbv; lia. Qed.

Theorem bath_and_driver_tell_the_memory s : start s = 1 -> mem s = xorb (bath s) (drv s).
Proof. destruct s as [[m b] d]; destruct m, b, d; cbv; congruence. Qed.

End DriverControl.

Module ExactReset.
Open Scope Q_scope.

Definition st : Type := (bool * nat)%type.  (* memory, bath state *)
Definition states (b : nat) : list st :=
  map (pair false) (seq 0 b) ++ map (pair true) (seq 0 b).
Definition wrong (b : nat) : list st := map (pair true) (seq 0 b).

Fixpoint qsum {A : Type} (l : list A) (f : A -> Q) : Q :=
  match l with [] => 0 | x :: r => f x + qsum r f end.

(* The chance on memory one after a step W from the starting chances p. *)
Definition final_wrong (b : nat) (p : st -> Q) (W : st -> st -> Q) : Q :=
  qsum (states b) (fun s => p s * qsum (wrong b) (W s)).

(* --- finite sums --- *)

Lemma qsum_ext {A} (l : list A) f g : (forall x, In x l -> f x == g x) -> qsum l f == qsum l g.
Proof.
  induction l as [|x l IH]; intros H; simpl; [reflexivity|].
  rewrite (H x (or_introl eq_refl)), IH; [reflexivity|intros y Y; apply H; right; exact Y].
Qed.

Lemma qsum_le {A} (l : list A) f g : (forall x, In x l -> f x <= g x) -> qsum l f <= qsum l g.
Proof.
  induction l as [|x l IH]; intros H; simpl; [apply Qle_refl|].
  apply Qplus_le_compat; [apply H; left; reflexivity|apply IH; intros y Y; apply H; right; exact Y].
Qed.

Lemma qsum_nonneg {A} (l : list A) f : (forall x, In x l -> 0 <= f x) -> 0 <= qsum l f.
Proof.
  induction l as [|x l IH]; intros H; simpl; [apply Qle_refl|].
  apply Qle_trans with (0 + 0); [rewrite Qplus_0_l; apply Qle_refl|].
  apply Qplus_le_compat; [apply H; left; reflexivity|apply IH; intros y Y; apply H; right; exact Y].
Qed.

Lemma qsum_plus {A} (l : list A) f g : qsum l (fun x => f x + g x) == qsum l f + qsum l g.
Proof. induction l as [|x l IH]; simpl; [reflexivity|]. rewrite IH. ring. Qed.

Lemma qsum_scale {A} (l : list A) c f : qsum l (fun x => c * f x) == c * qsum l f.
Proof. induction l as [|x l IH]; simpl; [ring|]. rewrite IH. ring. Qed.

Lemma qsum_swap {A B} (l1 : list A) (l2 : list B) (W : A -> B -> Q) :
  qsum l1 (fun s => qsum l2 (W s)) == qsum l2 (fun t => qsum l1 (fun s => W s t)).
Proof.
  induction l1 as [|s l1 IH]; simpl.
  - induction l2 as [|t l2 IH2]; simpl; [reflexivity|]. rewrite <- IH2. ring.
  - rewrite IH, <- qsum_plus. reflexivity.
Qed.

Lemma qsum_one {A} (l : list A) : qsum l (fun _ => 1) == inject_Z (Z.of_nat (length l)).
Proof.
  induction l as [|x l IH]; cbn [qsum length]; [reflexivity|].
  rewrite IH, Nat2Z.inj_succ. unfold Z.succ. rewrite inject_Z_plus. ring.
Qed.

Lemma qsum_pos_exists {A} (l : list A) f : 0 < qsum l f -> exists x, In x l /\ 0 < f x.
Proof.
  induction l as [|x l IH]; simpl; intros H; [apply Qlt_irrefl in H; contradiction|].
  destruct (Qlt_le_dec 0 (f x)) as [P|P]; [exists x; split; [left; reflexivity|exact P]|].
  destruct IH as [y [Y F]]; [|exists y; split; [right; exact Y|exact F]].
  apply Qlt_le_trans with (f x + qsum l f); [exact H|].
  rewrite <- (Qplus_0_l (qsum l f)) at 2. apply Qplus_le_compat; [exact P|apply Qle_refl].
Qed.

Lemma qsum_pos {A} (l : list A) f g : (forall x, In x l -> 0 < f x) ->
  (forall x, In x l -> 0 <= g x) -> (exists x, In x l /\ 0 < g x) ->
  0 < qsum l (fun x => f x * g x).
Proof.
  induction l as [|x l IH]; intros F G [y [Y P]]; [contradiction|]. simpl.
  destruct Y as [E|Y].
  - subst y. apply Qlt_le_trans with (f x * g x + 0).
    + rewrite Qplus_0_r. apply Qmult_lt_0_compat; [apply F; left; reflexivity|exact P].
    + apply Qplus_le_compat; [apply Qle_refl|].
      apply qsum_nonneg. intros z Z. apply Qmult_le_0_compat.
      * apply Qlt_le_weak, F; right; exact Z.
      * apply G; right; exact Z.
  - apply Qle_lt_trans with (0 + 0); [rewrite Qplus_0_l; apply Qle_refl|].
    rewrite (Qplus_comm (f x * g x)). apply Qplus_lt_le_compat.
    + apply IH; [intros z Z; apply F; right; exact Z|intros z Z; apply G; right; exact Z|].
      exists y; split; assumption.
    + apply Qmult_le_0_compat; [apply Qlt_le_weak, F; left; reflexivity|apply G; left; reflexivity].
Qed.

Lemma wrong_in_states b t : In t (wrong b) -> In t (states b).
Proof. intros H. unfold states. apply in_or_app. right. exact H. Qed.

Lemma length_wrong b : length (wrong b) = b.
Proof. unfold wrong. rewrite map_length, seq_length. reflexivity. Qed.

(* --- the weighted count --- *)

Theorem wrong_finish_floor b (p : st -> Q) (W : st -> st -> Q) (u : Q) :
  (forall s t, In s (states b) -> In t (states b) -> 0 <= W s t) ->
  (forall t, In t (states b) -> qsum (states b) (fun s => W s t) == 1) ->
  (forall s, In s (states b) -> u <= p s) ->
  inject_Z (Z.of_nat b) * u <= final_wrong b p W.
Proof.
  intros Hnn Hspread Hu. unfold final_wrong.
  apply Qle_trans with (qsum (states b) (fun s => u * qsum (wrong b) (W s))).
  - rewrite qsum_scale, qsum_swap.
    rewrite (qsum_ext (wrong b) _ (fun _ => 1)).
    + rewrite qsum_one, length_wrong. rewrite Qmult_comm. apply Qle_refl.
    + intros t T. apply Hspread, wrong_in_states, T.
  - apply qsum_le. intros s S. apply Qmult_le_compat_r; [apply Hu, S|].
    apply qsum_nonneg. intros t T. apply Hnn; [exact S|apply wrong_in_states, T].
Qed.

Theorem no_exact_reset_from_a_full_bath b (q : bool -> Q) (g : nat -> Q) (W : st -> st -> Q) :
  (0 < b)%nat -> 0 < q false -> 0 < q true -> (forall i, (i < b)%nat -> 0 < g i) ->
  (forall s t, In s (states b) -> In t (states b) -> 0 <= W s t) ->
  (forall t, In t (states b) -> qsum (states b) (fun s => W s t) == 1) ->
  0 < final_wrong b (fun s => q (fst s) * g (snd s)) W.
Proof.
  intros Hb Q0 Q1 Hg Hnn Hspread. unfold final_wrong.
  assert (Pos : forall s, In s (states b) -> 0 < q (fst s) * g (snd s)).
  { intros [m i] S. unfold states in S. apply in_app_or in S.
    assert (I : (i < b)%nat) by (destruct S as [S|S]; apply in_map_iff in S;
      destruct S as [j [E J]]; inversion E; subst; apply in_seq in J; lia).
    apply Qmult_lt_0_compat; [destruct m; assumption|apply Hg, I]. }
  apply qsum_pos.
  - exact Pos.
  - intros s S. apply qsum_nonneg. intros t T. apply Hnn; [exact S|apply wrong_in_states, T].
  - apply qsum_pos_exists. rewrite qsum_swap.
    rewrite (qsum_ext (wrong b) _ (fun _ => 1)).
    + rewrite qsum_one, length_wrong. unfold Qlt. simpl. lia.
    + intros t T. apply Hspread, wrong_in_states, T.
Qed.

(* --- the one-to-one count --- *)

Lemma nodup_map_on {A B} (f : A -> B) l : NoDup l ->
  (forall x y, In x l -> In y l -> f x = f y -> x = y) -> NoDup (map f l).
Proof.
  induction l as [|x l IH]; intros N I; simpl; [constructor|].
  inversion N as [|? ? Nx Nl]; subst. constructor.
  - intros M. apply in_map_iff in M. destruct M as [y [E Y]].
    assert (y = x) by (apply I; [right; exact Y|left; reflexivity|exact E]). subst. contradiction.
  - apply IH; [exact Nl|]. intros a c Ha Hc. apply I; right; assumption.
Qed.

Lemma nodup_app {A} (l1 l2 : list A) : NoDup l1 -> NoDup l2 ->
  (forall x, In x l1 -> ~ In x l2) -> NoDup (l1 ++ l2).
Proof.
  induction l1 as [|x l1 IH]; intros N1 N2 D; simpl; [exact N2|].
  inversion N1 as [|? ? Nx Nl]; subst. constructor.
  - intros M. apply in_app_or in M. destruct M as [M|M]; [contradiction|].
    apply (D x); [left; reflexivity|exact M].
  - apply IH; [exact Nl|exact N2|]. intros y Y. apply D. right. exact Y.
Qed.

Lemma states_nodup b : NoDup (states b).
Proof.
  unfold states. apply nodup_app.
  - apply nodup_map_on; [apply seq_NoDup|]. intros x y _ _ E. inversion E. reflexivity.
  - apply nodup_map_on; [apply seq_NoDup|]. intros x y _ _ E. inversion E. reflexivity.
  - intros x X Y. apply in_map_iff in X, Y. destruct X as [i [<- _]]. destruct Y as [j [E _]].
    discriminate E.
Qed.

Theorem one_to_one_cannot_reset b (f : st -> st) :
  (0 < b)%nat ->
  (forall s, In s (states b) -> In (f s) (states b)) ->
  (forall s t, In s (states b) -> In t (states b) -> f s = f t -> s = t) ->
  exists s, In s (states b) /\ fst (f s) = true.
Proof.
  intros Hb Into Inj.
  destruct (existsb (fun s => fst (f s)) (states b)) eqn:E.
  - apply existsb_exists in E. exact E.
  - exfalso.
    assert (All : forall s, In s (states b) -> fst (f s) = false).
    { intros s S. destruct (fst (f s)) eqn:F; [|reflexivity].
      assert (existsb (fun s => fst (f s)) (states b) = true)
        by (apply existsb_exists; exists s; split; assumption). congruence. }
    assert (Inc : incl (map f (states b)) (map (pair false) (seq 0 b))).
    { intros y Y. apply in_map_iff in Y. destruct Y as [s [<- S]].
      pose proof (Into s S) as T. pose proof (All s S) as F.
      unfold states in T. apply in_app_or in T. destruct T as [T|T]; [exact T|].
      apply in_map_iff in T. destruct T as [j [E' _]]. rewrite <- E' in F. discriminate F. }
    pose proof (NoDup_incl_length (nodup_map_on f _ (states_nodup b) Inj) Inc) as L.
    unfold states in L. rewrite !map_length, app_length, !map_length, !seq_length in L. lia.
Qed.

End ExactReset.

Print Assumptions DriverControl.driver_step_undoes_itself.
Print Assumptions DriverControl.driver_step_one_to_one.
Print Assumptions DriverControl.driver_step_keeps_bath_and_driver.
Print Assumptions DriverControl.driver_moves_no_heat.
Print Assumptions DriverControl.driver_resets_the_memory.
Print Assumptions DriverControl.driver_apart_from_each.
Print Assumptions DriverControl.driver_not_apart_from_the_pair.
Print Assumptions DriverControl.bath_and_driver_tell_the_memory.
Print Assumptions ExactReset.one_to_one_cannot_reset.
Print Assumptions ExactReset.wrong_finish_floor.
Print Assumptions ExactReset.no_exact_reset_from_a_full_bath.
