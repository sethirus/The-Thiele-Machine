(** The closed world, with and without noise, is one theorem.

    Closed.v starts from a finite world whose moves lose nothing.  The
    spec's noisy section starts from a world whose step is a table of
    chances that keeps the even spread: every row and every column sums
    to one (ThesisConsequences.v, entry_needs_infinite_yes).  This file
    shows that the first is the case of the second where every chance is
    0 or 1, and proves the first result of Closed.v again through the
    noisy theorem.

      a_lossless_move_is_a_step         the 0/1 table of any move is a
                                        table of chances
      a_lossless_move_keeps_even        the 0/1 table of a move that loses
                                        nothing keeps the even spread
      a_lossless_move_cannot_raise      through the noisy theorem: in a
                                        finite world whose reading stays,
                                        a move that loses nothing never
                                        raises the reading
      the_closed_world_through_noise    the first result of Closed.v,
                                        proved through the noisy theorem
      a_table_is_a_diagonal_channel     the noisy no-entry theorem on a
                                        finite set, proved through the
                                        quantum one (QuantumVisits.v,
                                        positive_unital_no_entry) applied
                                        to the map a table gives on
                                        diagonal inputs *)
From Coq Require Import Reals Lra Lia List.
From Kernel Require Import PermanentCertificationEntropy AxCore AxMerge AxThiele.
Require Import HeatChecks NoisyVisits QuantumVisits ThesisConsequences.
Import ListNotations.
Open Scope R_scope.

(** A list with no repeats, all of whose members are equal, has at most
    one member. *)
Lemma at_most_one {U : Type} (l : list U) :
  NoDup l -> (forall a b, In a l -> In b l -> a = b) -> (length l <= 1)%nat.
Proof.
  destruct l as [|x [|y l]]; simpl; intros nd same; try lia.
  exfalso. inversion nd as [|? ? notin]; subst.
  apply notin. left. symmetry. apply same; simpl; auto.
Qed.

(** If exactly one member of a list with no repeats passes a test, the
    test passes one member. *)
Lemma exactly_one {U : Type} (l : list U) (t : U -> bool) (x : U) :
  NoDup l -> In x l -> t x = true ->
  (forall y, In y l -> t y = true -> y = x) -> length (filter t l) = 1%nat.
Proof.
  intros nd inx tx only.
  assert (le : (length (filter t l) <= 1)%nat).
  { apply at_most_one; [apply NoDup_filter, nd|].
    intros a b ina inb. apply filter_In in ina, inb.
    rewrite (only a (proj1 ina) (proj2 ina)), (only b (proj1 inb) (proj2 inb)).
    reflexivity. }
  assert (ge : In x (filter t l)) by (apply filter_In; auto).
  destruct (filter t l) as [|? [|? ?]]; simpl in *; [contradiction|reflexivity|lia].
Qed.

(** A finite list of a type's members, with no repeats, through a map
    that loses nothing, is all of the type again. *)
Lemma onto {U : Type} (dec : forall a b : U, {a = b} + {a <> b})
  (all : list U) (f : U -> U) :
  NoDup all -> (forall x, In x all) -> (forall a b, f a = f b -> a = b) ->
  forall y, exists x, f x = y.
Proof.
  intros nd every inj y.
  assert (cover : incl all (map f all)).
  { assert (nd' : NoDup (map f all)) by (apply FinFun.Injective_map_NoDup; [exact inj|exact nd]).
    assert (len : length (map f all) = length all) by apply map_length.
    intros z _. destruct (in_dec dec z (map f all)) as [k|k]; [exact k|].
    exfalso.
    assert (sub : incl (z :: map f all) all) by (intros w _; apply every).
    pose proof (NoDup_incl_length (NoDup_cons z k nd') sub) as bad.
    simpl in bad. lia. }
  destruct (proj1 (in_map_iff f all y) (cover y (every y))) as [x [fx _]].
  exists x. exact fx.
Qed.

Section Table.

Variable A : Type.
Variable P : BPre A.
Variable X : AxSys A P.

Notation St := (ax_state A P X).
Notation I := (ax_instr A P X).
Notation step := (ax_step A P X).
Notation read := (ax_rec A P X).

Variable all : list St.
Variable eq_dec : forall a b : St, {a = b} + {a <> b}.

Lemma bp_le_dec (x y : A) : {bp_le P x y} + {~ bp_le P x y}.
Proof. unfold bp_le. destruct (bp_leb A P x y); [left; reflexivity | right; discriminate]. Defined.

Definition hit (y : St) (s : St) : bool := if eq_dec y s then true else false.

(** The table of chances of a move: 1 where it goes, 0 elsewhere. *)
Definition table (i : I) (s t : St) : R := if eq_dec (step s i) t then 1 else 0.

Lemma table_as_count (i : I) (s : St) :
  rsum all (table i s) = INR (length (filter (hit (step s i)) all)) * 1.
Proof.
  rewrite <- rsum_indicator. apply rsum_ext_in. intros t _.
  unfold table, hit. destruct (eq_dec (step s i) t); reflexivity.
Qed.

Lemma column_as_count (i : I) (t : St) :
  rsum all (fun s => table i s t) =
  INR (length (filter (fun s => hit t (step s i)) all)) * 1.
Proof.
  rewrite <- rsum_indicator. apply rsum_ext_in. intros s _.
  unfold table, hit.
  destruct (eq_dec (step s i) t), (eq_dec t (step s i)); congruence.
Qed.

Theorem a_lossless_move_is_a_step (finite : ax_finite X all) (i : I) :
  ThesisConsequences.step (table i).
Proof.
  destruct finite as [nd every]. split.
  - intros s t. unfold table. destruct (eq_dec (step s i) t); lra.
  - intros s. apply (listed_sum all); auto.
    + intros t. unfold table. destruct (eq_dec (step s i) t); lra.
    + rewrite table_as_count.
      rewrite (exactly_one all _ (step s i) nd (every _)).
      * simpl. lra.
      * unfold hit. destruct (eq_dec (step s i) (step s i)); congruence.
      * intros y _ hy. unfold hit in hy. destruct (eq_dec (step s i) y); congruence.
Qed.

Theorem a_lossless_move_keeps_even (finite : ax_finite X all) (i : I) :
  ax_step_injective X i -> keeps_even (table i).
Proof.
  destruct finite as [nd every]. intros inj t.
  destruct (onto eq_dec all (fun s => step s i) nd every inj t) as [x fx].
  apply (listed_sum all); auto.
  - intros s. unfold table. destruct (eq_dec (step s i) t); lra.
  - rewrite column_as_count.
    rewrite (exactly_one all _ x nd (every x)).
    + simpl. lra.
    + unfold hit. destruct (eq_dec t (step x i)); congruence.
    + intros y _ hy. unfold hit in hy. destruct (eq_dec t (step y i)) as [e|]; [|discriminate].
      apply inj. congruence.
Qed.

(** Through the noisy theorem: in a finite world whose reading stays, a
    move that loses nothing never raises the reading. *)
Theorem a_lossless_move_cannot_raise (finite : ax_finite X all) (i : I) (s : St) :
  ax_grows (X:=X) -> ax_step_injective X i -> ~ ax_exits s i.
Proof.
  intros grows inj out.
  set (Y := fun x => bp_le P (read (step s i)) (read x)).
  apply (entry_needs_infinite_yes (table i) Y).
  - exact (a_lossless_move_is_a_step finite i).
  - exact (a_lossless_move_keeps_even finite i inj).
  - intros x y inx outy. unfold table. destruct (eq_dec (step x i) y) as [e|]; [|reflexivity].
    exfalso. apply outy. unfold Y. subst y.
    eapply bp_le_trans; [exact inx|apply grows].
  - exists s, (step s i). split; [exact out|]. split; [apply bp_le_refl|].
    unfold table. destruct (eq_dec (step s i) (step s i)); [lra|congruence].
  - exists (filter (fun x => if bp_le_dec (read (step s i)) (read x) then true else false) all).
    intros x. rewrite filter_In. unfold Y.
    destruct (bp_le_dec (read (step s i)) (read x)) as [b|b]; split.
    + intros _. split; [apply (proj2 finite)|reflexivity].
    + intros _. exact b.
    + intros k. contradiction.
    + intros [_ k]. discriminate.
Qed.

(** The first result of Closed.v, proved through the noisy theorem: a
    closed, finite, lossless world whose reading stays never raises it. *)
Theorem the_closed_world_through_noise (finite : ax_finite X all)
  (starts : St -> Prop) :
  ax_grows (X:=X) -> (forall i, ax_step_injective X i) -> ~ ax_distinction X starts.
Proof.
  intros grows apart [s [tr [_ up]]]. apply up. clear up.
  revert s. induction tr as [|i tr IH]; intros s; simpl; [apply bp_le_refl|].
  eapply bp_le_trans; [apply IH|].
  destruct (bp_le_dec (read (step s i)) (read s)) as [back|out]; [exact back|].
  exfalso. exact (a_lossless_move_cannot_raise finite i s grows (apart i) out).
Qed.

End Table.

(** No state lies in both parts of a list with no repeats. *)
Lemma apart_parts {U : Type} (Y N : list U) (o : U) :
  NoDup (Y ++ N) -> In o Y -> In o N -> False.
Proof.
  induction Y as [|a Y IH]; simpl; [tauto|].
  intros nd [e|k] n; inversion nd as [|? ? notin rest]; subst.
  - apply notin. apply in_or_app. right. exact n.
  - exact (IH rest k n).
Qed.

(** The noisy theorem on a finite set as the diagonal case of the
    quantum one.  A table of chances whose rows and columns sum to one
    and which never leaves the part Y gives a linear, positive, unital
    map from diagonal inputs to the weight on Y.  The quantum theorem
    then forbids every entry into Y. *)
Theorem a_table_is_a_diagonal_channel {U : Type} (Y N : list U)
  (nd : NoDup (Y ++ N)) (complete : forall i, In i (Y ++ N))
  (T : U -> U -> R) (nn : forall i j, 0 <= T i j)
  (rows : forall i, rsum (Y ++ N) (T i) = 1)
  (cols : forall j, rsum (Y ++ N) (fun i => T i j) = 1)
  (closed : forall i j, In i Y -> In j N -> T i j = 0) :
  forall o y, In o N -> In y Y -> T o y = 0.
Proof.
  assert (app : forall (l m : list U) g, rsum (l ++ m) g = rsum l g + rsum m g).
  { induction l as [|a l IH]; intros m g; simpl; [ring|rewrite IH; ring]. }
  set (F := fun a : U -> R => rsum (Y ++ N) (fun i => a i * rsum Y (T i))).
  assert (Funit : forall i, F (QuantumVisits.unit i) = rsum Y (T i)).
  { intros i. unfold F.
    rewrite (rsum_ext_in (Y ++ N) _
               (fun k => if NoisyVisits.dec i k then rsum Y (T i) else 0)).
    - apply NoisyVisits.diagonal; [exact nd|apply complete].
    - intros k _. unfold QuantumVisits.unit.
      destruct (NoisyVisits.dec i k); [subst; ring|ring]. }
  assert (lin : forall u v c, F (fun j => u j + c * v j) = F u + c * F v).
  { intros u v c. unfold F. rewrite <- rsum_scal, <- rsum_plus.
    apply rsum_ext_in. intros. ring. }
  assert (stays : forall i, In i Y -> F (QuantumVisits.unit i) = 1).
  { intros i hi. rewrite Funit. rewrite <- (rows i), app.
    rewrite (rsum_zero N (T i)); [ring|].
    intros j hj. apply closed; assumption. }
  assert (unital : F (fun _ => 1) = INR (length Y)).
  { unfold F.
    rewrite (rsum_ext_in (Y ++ N) _ (fun i => rsum Y (fun j => T i j)))
      by (intros; rewrite Rmult_1_l; reflexivity).
    rewrite rsum_swap.
    rewrite (rsum_ext_in Y _ (fun _ => 1)) by (intros j _; apply cols).
    rewrite sum_constant. ring. }
  assert (positive : forall i, 0 <= F (QuantumVisits.unit i)).
  { intros i. rewrite Funit. apply rsum_nonneg. intros j. apply nn. }
  intros o y ho hy.
  assert (oout : forall i, In i Y -> QuantumVisits.unit o i = 0).
  { intros i hi. unfold QuantumVisits.unit. destruct (NoisyVisits.dec o i) as [e|]; [|reflexivity].
    subst. exfalso. exact (apart_parts Y N i nd hi ho). }
  pose proof (positive_unital_no_entry F lin Y N nd complete positive unital stays
                (QuantumVisits.unit o) oout) as none.
  rewrite Funit in none.
  destruct (Rle_lt_or_eq_dec 0 (T o y) (nn o y)) as [pos|zero]; [|lra].
  exfalso. assert (0 < rsum Y (T o)).
  { apply rsum_pos_witness; [intros; apply nn|]. exists y. split; assumption. }
  lra.
Qed.

Print Assumptions a_lossless_move_is_a_step.
Print Assumptions a_lossless_move_keeps_even.
Print Assumptions a_lossless_move_cannot_raise.
Print Assumptions the_closed_world_through_noise.
Print Assumptions a_table_is_a_diagonal_channel.
