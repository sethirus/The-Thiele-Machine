(* SCOPE NOTE: standalone proof scope.  A check written beside the book: it
   uses only the Coq standard library and does not import the foundation
   chain. *)
(** A price per button against a price per transition.
   Standalone, Coq 8.18 standard library only, no axioms.

   A machine: states S, buttons I, a total step S -> I -> S (the book's machines), and a predicate saying
   which steps settle something.  For a reading into a preorder that is "the reading after is not at or
   below the reading before"; for the box it is "no before, yes after".  Results:

   least_transition_price        a price per transition obeys the toll iff it is at least e, where e is
                                 one on a settling step and zero elsewhere; so e is the least one.
   button_toll_iff_above_cstar   a price per button obeys the toll iff it is at least cstar, the largest
                                 value of e over the states (a list that covers them); cstar is the least.
   exists_adjunction             the general form: a price per button sits above a price per transition
                                 at every step iff it sits above that price's largest value per button.
   cstar_over_settling_states    cstar(i) is the largest e over the states where i settles (0 if none).
   clerk_*                       chapter seven's clerk on any window on steps (not only on states):
                                 a collision rules out an exact price; without one the "some member"
                                 price is exact; every price meeting the floor overcharges at least the
                                 shadowed steps of a run, and the "some member" price exactly that many.
   button_is_clerk_on_move_name  a price per button is a clerk price for the window that shows the move's
                                 name and nothing of the state; its "some member" price is cstar
                                 (p_ex_on_move_name_is_cstar); its window clashes exactly when some button
                                 settles at one state and not at another (move_name_collision_iff).
   button_least_overcharge,
   cstar_overcharge_exact        along any run every price per button obeying the toll pays at least the
                                 raises plus the presses of settle-capable buttons that settle nothing, and
                                 cstar pays exactly that.
   button_floor_and_capable_ceiling_leave_cstar
                                 the floor with the ceiling "never more than one per press of a button that
                                 can settle something" leaves exactly cstar.
   run_ceiling_iff_step_ceiling  the run ceiling (total <= raises) is the one-step ceiling.
   button_floor_ceiling_iff_homogeneous
                                 a price per button meets floor and ceiling iff every button settles at
                                 every state or at none.
   box_no_button_price           on a box, no price per button meets both once any step settles.
   monotone_finite_button_fails  for any reading into a preorder that never goes back, on finitely many
                                 states: a button that settles somewhere fails to settle at a state that
                                 pressing it again reaches; so no price per button meets both.
   counter_is_the_box            with a price per transition, the exact price is kept by the box itself:
                                 a finite machine can hold its own receipt (the per-button opposite is
                                 nec_f_finite_counter_charges_nothing in the book's development).
   local_bennett_misses          chapter zero's 4 -> 5a -> 5b machine: the step that settles merges nothing,
                                 so a merge price charged per step misses it; charged per move it does not.
   three_states_per_button       chapter nineteen's machine: per button, (R1) with (R6) has no solution, and
                                 floor with ceiling has none.
   one_move_is_a_clock           with one move and one price on it, a run of n ticks costs n times it. *)

From Coq Require Import List Arith Lia Bool.
Import ListNotations.

Section Machine.

Variables (S I : Type).
Variable step : S -> I -> S.
Variable settles : S -> I -> bool.

Definition e (s : S) (i : I) : nat := if settles s i then 1 else 0.

Definition toll_t (t : S -> I -> nat) : Prop := forall s i, settles s i = true -> 1 <= t s i.
Definition per_button (c : I -> nat) : S -> I -> nat := fun _ i => c i.
Definition toll_b (c : I -> nat) : Prop := forall s i, settles s i = true -> 1 <= c i.

Lemma toll_b_is_lifted_toll_t : forall c, toll_b c <-> toll_t (per_button c).
Proof. intro c; unfold toll_b, toll_t, per_button; tauto. Qed.

Theorem least_transition_price : forall t, toll_t t <-> (forall s i, e s i <= t s i).
Proof.
  intro t; unfold toll_t, e; split.
  - intros H s i. destruct (settles s i) eqn:E; [apply H; exact E | lia].
  - intros H s i E. specialize (H s i). rewrite E in H. exact H.
Qed.

(** ** Finitely many states, listed *)

Variable states : list S.
Hypothesis covers : forall s, In s states.

Definition sup_b (f : S -> I -> nat) (i : I) : nat := list_max (map (fun s => f s i) states).

Theorem exists_adjunction : forall (f : S -> I -> nat) (c : I -> nat),
  (forall s i, f s i <= c i) <-> (forall i, sup_b f i <= c i).
Proof.
  intros f c; unfold sup_b; split.
  - intros H i. apply list_max_le. apply Forall_forall. intros x Hx.
    apply in_map_iff in Hx. destruct Hx as [s [<- _]]. apply H.
  - intros H s i. specialize (H i). apply list_max_le in H.
    rewrite Forall_forall in H. apply H. apply in_map_iff. exists s. split; [reflexivity | apply covers].
Qed.

Definition cstar (i : I) : nat := sup_b e i.

Theorem button_toll_iff_above_cstar : forall c, toll_b c <-> (forall i, cstar i <= c i).
Proof.
  intro c. rewrite toll_b_is_lifted_toll_t, least_transition_price. unfold per_button, cstar.
  apply exists_adjunction.
Qed.

Theorem cstar_obeys_toll : toll_b cstar.
Proof. apply button_toll_iff_above_cstar. intro i. lia. Qed.

Lemma list_max_01 : forall l, Forall (fun k => k <= 1) l -> list_max l <= 1.
Proof. intros l H. apply list_max_le. exact H. Qed.

Lemma cstar_le_1 : forall i, cstar i <= 1.
Proof.
  intro i. unfold cstar, sup_b. apply list_max_01. apply Forall_forall. intros x Hx.
  apply in_map_iff in Hx. destruct Hx as [s [<- _]]. unfold e. destruct (settles s i); lia.
Qed.

Lemma cstar_pos_iff : forall i, 1 <= cstar i <-> exists s, settles s i = true.
Proof.
  intro i. split.
  - intro H. destruct (existsb (fun s => settles s i) states) eqn:E.
    + apply existsb_exists in E. destruct E as [s [_ Hs]]. exists s. exact Hs.
    + exfalso. assert (Hle : cstar i <= 0).
      { unfold cstar, sup_b. apply list_max_le. apply Forall_forall. intros x Hx.
        apply in_map_iff in Hx. destruct Hx as [s [<- Hs]]. unfold e.
        destruct (settles s i) eqn:Es; [| lia].
        assert (Hex : existsb (fun s => settles s i) states = true)
          by (apply existsb_exists; exists s; split; assumption).
        rewrite Hex in E. discriminate. }
      lia.
  - intros [s Hs]. pose proof (cstar_obeys_toll s i Hs). exact H.
Qed.

(** The reader's formula: the least price on a button is the largest least price per transition, taken
    over the states where the button settles something, with 0 when there are none. *)
Lemma max_e_filter : forall i (l : list S),
  list_max (map (fun s => e s i) l) = list_max (map (fun s => e s i) (filter (fun s => settles s i) l)).
Proof.
  intros i l. induction l as [| a l IH]; simpl; [reflexivity |].
  destruct (settles a i) eqn:E; simpl.
  - rewrite <- IH. reflexivity.
  - unfold e at 1. rewrite E. simpl. exact IH.
Qed.

Theorem cstar_over_settling_states : forall i,
  cstar i = list_max (map (fun s => e s i) (filter (fun s => settles s i) states)).
Proof. intro i. unfold cstar, sup_b. apply max_e_filter. Qed.

(** ** Runs, the overcharge, and the ceiling *)

Fixpoint run_cost (t : S -> I -> nat) (s : S) (tr : list I) : nat :=
  match tr with [] => 0 | i :: r => t s i + run_cost t (step s i) r end.

Fixpoint raises (s : S) (tr : list I) : nat :=
  match tr with [] => 0 | i :: r => e s i + raises (step s i) r end.

Definition ceiling_t (t : S -> I -> nat) : Prop := forall s i, t s i <= e s i.

Theorem run_ceiling_iff_step_ceiling : forall t,
  (forall s tr, run_cost t s tr <= raises s tr) <-> ceiling_t t.
Proof.
  intro t; split.
  - intros H s i. specialize (H s [i]). simpl in H. lia.
  - intros H s tr. revert s. induction tr as [| i r IH]; intro s; simpl; [lia |].
    specialize (H s i). specialize (IH (step s i)). lia.
Qed.

Definition homogeneous (i : I) : Prop := forall s s', settles s i = settles s' i.

Theorem button_floor_ceiling_iff_homogeneous :
  (exists c, toll_b c /\ ceiling_t (per_button c)) <-> (forall i, homogeneous i).
Proof.
  split.
  - intros [c [Hf Hc]] i s s'. unfold ceiling_t, per_button, e in Hc.
    destruct (settles s i) eqn:E1, (settles s' i) eqn:E2; try reflexivity.
    + pose proof (Hf s i E1). specialize (Hc s' i). rewrite E2 in Hc. lia.
    + pose proof (Hf s' i E2). specialize (Hc s i). rewrite E1 in Hc. lia.
  - intro Hh. exists cstar. split; [apply cstar_obeys_toll |].
    intros s i. unfold per_button.
    destruct (settles s i) eqn:E.
    + unfold e. rewrite E. apply cstar_le_1.
    + assert (H0 : ~ 1 <= cstar i).
      { intro H1. apply cstar_pos_iff in H1. destruct H1 as [s' Hs'].
        rewrite (Hh i s' s), E in Hs'. discriminate. }
      lia.
Qed.

(** ** Chapter seven's clerk on a window on steps *)

Section Clerk.

Variable W : Type.
Variable view : S -> I -> W.
Variable W_eqb : W -> W -> bool.
Hypothesis W_eqb_spec : forall a b, W_eqb a b = true <-> a = b.
Variable moves : list I.
Hypothesis covers_moves : forall i, In i moves.

Definition clerk_cost (p : W -> nat) : S -> I -> nat := fun s i => p (view s i).

Definition never_overcharges (t : S -> I -> nat) : Prop :=
  forall s i, settles s i = false -> t s i = 0.

Definition collision : Prop :=
  exists s1 i1 s2 i2, view s1 i1 = view s2 i2 /\ settles s1 i1 = true /\ settles s2 i2 = false.

Theorem clerk_collision_overcharges : collision ->
  forall p, toll_t (clerk_cost p) -> exists s i, settles s i = false /\ 1 <= clerk_cost p s i.
Proof.
  intros [s1 [i1 [s2 [i2 [Hv [H1 H2]]]]]] p Hf. exists s2, i2. split; [exact H2 |].
  unfold clerk_cost. rewrite <- Hv. apply (Hf s1 i1 H1).
Qed.

(** The "some member" price: one on a tray holding a settling step. *)
Definition in_settling_tray (w : W) : bool :=
  existsb (fun s => existsb (fun i => W_eqb (view s i) w && settles s i) moves) states.

Definition p_ex (w : W) : nat := if in_settling_tray w then 1 else 0.

Lemma in_settling_tray_iff : forall w,
  in_settling_tray w = true <-> exists s i, view s i = w /\ settles s i = true.
Proof.
  intro w. unfold in_settling_tray. rewrite existsb_exists. split.
  - intros [s [_ H]]. apply existsb_exists in H. destruct H as [i [_ H]].
    apply andb_true_iff in H. destruct H as [H1 H2]. apply W_eqb_spec in H1. exists s, i. auto.
  - intros [s [i [H1 H2]]]. exists s. split; [apply covers |].
    apply existsb_exists. exists i. split; [apply covers_moves |].
    apply andb_true_iff. split; [apply W_eqb_spec; exact H1 | exact H2].
Qed.

Theorem p_ex_meets_floor : toll_t (clerk_cost p_ex).
Proof.
  intros s i H. unfold clerk_cost, p_ex.
  assert (Ht : in_settling_tray (view s i) = true) by (apply in_settling_tray_iff; exists s, i; auto).
  rewrite Ht. lia.
Qed.

Theorem p_ex_least : forall p, toll_t (clerk_cost p) -> forall w, p_ex w <= p w.
Proof.
  intros p Hf w. unfold p_ex. destruct (in_settling_tray w) eqn:E; [| lia].
  apply in_settling_tray_iff in E. destruct E as [s [i [<- H]]]. apply (Hf s i H).
Qed.

Theorem clerk_exact_iff_no_collision :
  (exists p, toll_t (clerk_cost p) /\ never_overcharges (clerk_cost p)) <-> ~ collision.
Proof.
  split.
  - intros [p [Hf Hn]] Hc. destruct (clerk_collision_overcharges Hc p Hf) as [s [i [H0 H1]]].
    specialize (Hn s i H0). lia.
  - intro Hnc. exists p_ex. split; [apply p_ex_meets_floor |].
    intros s i H0. unfold clerk_cost, p_ex. destruct (in_settling_tray (view s i)) eqn:E; [| reflexivity].
    exfalso. apply Hnc. apply in_settling_tray_iff in E. destruct E as [s' [i' [Hv H1]]].
    exists s', i', s, i. auto.
Qed.

Definition shadowed (s : S) (i : I) : nat :=
  if settles s i then 0 else if in_settling_tray (view s i) then 1 else 0.

Fixpoint shadows (s : S) (tr : list I) : nat :=
  match tr with [] => 0 | i :: r => shadowed s i + shadows (step s i) r end.

Theorem clerk_least_overcharge : forall p, toll_t (clerk_cost p) ->
  forall s tr, raises s tr + shadows s tr <= run_cost (clerk_cost p) s tr.
Proof.
  intros p Hf s tr. revert s. induction tr as [| i r IH]; intro s; simpl; [lia |].
  specialize (IH (step s i)). unfold e, shadowed.
  destruct (settles s i) eqn:E.
  - pose proof (Hf s i E). lia.
  - destruct (in_settling_tray (view s i)) eqn:T; [| lia].
    pose proof (p_ex_least p Hf (view s i)) as Hl. unfold p_ex in Hl. rewrite T in Hl.
    unfold clerk_cost at 1. lia.
Qed.

Theorem p_ex_overcharge_exact : forall s tr,
  run_cost (clerk_cost p_ex) s tr = raises s tr + shadows s tr.
Proof.
  intros s tr. revert s. induction tr as [| i r IH]; intro s; simpl; [lia |].
  rewrite IH. unfold clerk_cost, p_ex, e, shadowed.
  destruct (settles s i) eqn:E.
  - assert (Ht : in_settling_tray (view s i) = true) by (apply in_settling_tray_iff; exists s, i; auto).
    rewrite Ht. lia.
  - destruct (in_settling_tray (view s i)); lia.
Qed.

End Clerk.

(** The window that shows the move's name and nothing of the state. *)
Section MoveName.

Variable I_eqb : I -> I -> bool.
Hypothesis I_eqb_spec : forall a b, I_eqb a b = true <-> a = b.
Variable moves : list I.
Hypothesis covers_moves : forall i, In i moves.

Definition move_name (s : S) (i : I) : I := i.

Lemma forallb_false_witness : forall (f : S -> bool) (l : list S),
  forallb f l = false -> exists x, In x l /\ f x = false.
Proof.
  intros f l. induction l as [| a l IH]; simpl; [discriminate |].
  intro H. destruct (f a) eqn:Ea; simpl in H.
  - destruct (IH H) as [x [Hx Hf]]. exists x. auto.
  - exists a. auto.
Qed.

Theorem button_is_clerk_on_move_name : forall c, per_button c = clerk_cost I move_name c.
Proof. reflexivity. Qed.

Theorem p_ex_on_move_name_is_cstar : forall i, p_ex I move_name I_eqb moves i = cstar i.
Proof.
  intro i. unfold p_ex.
  destruct (in_settling_tray I move_name I_eqb moves i) eqn:E.
  - apply (in_settling_tray_iff I move_name I_eqb I_eqb_spec moves covers_moves) in E.
    destruct E as [s [i' [Hv Hs]]]. unfold move_name in Hv. subst i'.
    assert (H1 : 1 <= cstar i) by (apply cstar_pos_iff; exists s; exact Hs).
    pose proof (cstar_le_1 i). lia.
  - destruct (Nat.eq_dec (cstar i) 0) as [Z | NZ]; [lia |].
    assert (H1 : 1 <= cstar i) by lia. apply cstar_pos_iff in H1. destruct H1 as [s Hs].
    assert (Ht : in_settling_tray I move_name I_eqb moves i = true).
    { apply (in_settling_tray_iff I move_name I_eqb I_eqb_spec moves covers_moves).
      exists s, i. auto. }
    rewrite Ht in E. discriminate.
Qed.

(** On the move-name window a collision is exactly a button that settles at one state and not at another. *)
Theorem move_name_collision_iff : collision I move_name <-> exists i, ~ homogeneous i.
Proof.
  unfold collision, move_name, homogeneous. split.
  - intros [s1 [i1 [s2 [i2 [-> [H1 H2]]]]]]. exists i2. intro H. rewrite (H s1 s2), H2 in H1. discriminate.
  - intros [i Hn]. destruct (existsb (fun s => settles s i) states) eqn:E1.
    + apply existsb_exists in E1. destruct E1 as [s1 [_ H1]].
      destruct (forallb (fun s => settles s i) states) eqn:E2.
      * exfalso. apply Hn. intros s s'. rewrite forallb_forall in E2.
        rewrite (E2 s (covers s)), (E2 s' (covers s')). reflexivity.
      * destruct (forallb_false_witness (fun s => settles s i) states E2) as [s2 [_ H2]].
        exists s1, i, s2, i. auto.
    + exfalso. apply Hn. intros s s'.
      assert (A : forall x, settles x i = false).
      { intro x. destruct (settles x i) eqn:Ex; [| reflexivity].
        assert (existsb (fun s => settles s i) states = true) by (apply existsb_exists; exists x; auto).
        congruence. }
      rewrite (A s), (A s'). reflexivity.
Qed.

(** Along any run, every price per button that obeys the toll overcharges at least once for every press of
    a button that settles somewhere but settles nothing there, and the cheapest list overcharges exactly
    that many. *)
Lemma run_cost_ext : forall t t', (forall s i, t s i = t' s i) -> forall s tr, run_cost t s tr = run_cost t' s tr.
Proof.
  intros t t' H s tr. revert s. induction tr as [| i r IH]; intro s; simpl; [reflexivity |].
  rewrite H, IH. reflexivity.
Qed.

Theorem button_least_overcharge : forall c, toll_b c -> forall s tr,
  raises s tr + shadows I move_name I_eqb moves s tr <= run_cost (per_button c) s tr.
Proof.
  intros c Hc s tr. rewrite button_is_clerk_on_move_name.
  apply (clerk_least_overcharge I move_name I_eqb I_eqb_spec moves covers_moves c).
  apply toll_b_is_lifted_toll_t. exact Hc.
Qed.

Theorem cstar_overcharge_exact : forall s tr,
  run_cost (per_button cstar) s tr = raises s tr + shadows I move_name I_eqb moves s tr.
Proof.
  intros s tr. rewrite <- (p_ex_overcharge_exact I move_name I_eqb I_eqb_spec moves covers_moves s tr).
  apply run_cost_ext. intros s' i. unfold per_button, clerk_cost, move_name.
  symmetry. apply p_ex_on_move_name_is_cstar.
Qed.

(** The ceiling a price per button can meet: a run never pays more than one for each press of a button
    that can settle something.  With the floor it leaves exactly the cheapest list. *)
Fixpoint capable (tr : list I) : nat := match tr with [] => 0 | i :: r => cstar i + capable r end.

Theorem button_floor_and_capable_ceiling_leave_cstar : forall (s0 : S) c,
  (toll_b c /\ forall s tr, run_cost (per_button c) s tr <= capable tr) <-> (forall i, c i = cstar i).
Proof.
  intros s0 c. split.
  - intros [Hf Hc] i. pose proof (proj1 (button_toll_iff_above_cstar c) Hf i) as H1.
    specialize (Hc s0 [i]). simpl in Hc. unfold per_button in Hc. lia.
  - intro H. split.
    + apply button_toll_iff_above_cstar. intro i. rewrite H. lia.
    + intros s tr. revert s. induction tr as [| i r IH]; intro s; simpl; [lia |].
      unfold per_button at 1. rewrite H. specialize (IH (step s i)). lia.
Qed.

End MoveName.

End Machine.

(** * The box: no price per button meets floor and ceiling once anything settles *)

Section Box.

Variables (S I : Type).
Variable step : S -> I -> S.
Variable rd : S -> bool.
Variable states : list S.
Hypothesis covers : forall s, In s states.

Definition box_settles (s : S) (i : I) : bool := negb (rd s) && rd (step s i).

Theorem box_no_button_price : (exists s i, box_settles s i = true) ->
  ~ exists c, toll_b S I box_settles c /\ ceiling_t S I box_settles (per_button S I c).
Proof.
  intros [s [i H]] Hc0.
  pose proof (proj1 (button_floor_ceiling_iff_homogeneous S I box_settles states covers) Hc0) as Hc.
  specialize (Hc i s (step s i)). rewrite H in Hc.
  unfold box_settles in H, Hc. apply andb_true_iff in H. destruct H as [_ H2].
  rewrite H2 in Hc. simpl in Hc. discriminate.
Qed.

End Box.

(** * Any reading into a preorder that never goes back, on finitely many states *)

Section Monotone.

Variables (St I R : Type).
Variable step : St -> I -> St.
Variable le : R -> R -> Prop.
Hypothesis le_refl : forall x, le x x.
Hypothesis le_trans : forall x y z, le x y -> le y z -> le x z.
Hypothesis le_dec : forall x y, {le x y} + {~ le x y}.
Variable rd : St -> R.
Hypothesis never_back : forall s i, le (rd s) (rd (step s i)).
Variable states : list St.
Hypothesis covers : forall s, In s states.

Definition p_settles (s : St) (i : I) : bool := if le_dec (rd (step s i)) (rd s) then false else true.

Fixpoint press (i : I) (k : nat) (s : St) : St :=
  match k with 0 => s | S k' => step (press i k' s) i end.

Lemma press_chain : forall i s a d, le (rd (press i a s)) (rd (press i (a + d) s)).
Proof.
  intros i s a d. induction d as [| d IH].
  - rewrite Nat.add_0_r. apply le_refl.
  - rewrite Nat.add_succ_r. simpl. eapply le_trans; [exact IH | apply never_back].
Qed.

Lemma press_distinct : forall i s n,
  (forall k, k < n -> p_settles (press i k s) i = true) ->
  forall a b, a < b -> b <= n -> press i a s <> press i b s.
Proof.
  intros i s n Hall a b Hab Hbn Heq.
  assert (Hset : p_settles (press i a s) i = true) by (apply Hall; lia).
  unfold p_settles in Hset. destruct (le_dec (rd (step (press i a s) i)) (rd (press i a s))) as [_ | Hn];
    [discriminate |].
  apply Hn. replace (step (press i a s) i) with (press i (S a) s) by reflexivity.
  pose proof (press_chain i s (S a) (b - S a)) as Hc. replace (S a + (b - S a)) with b in Hc by lia.
  rewrite <- Heq in Hc. exact Hc.
Qed.

Fixpoint pts (i : I) (s : St) (k : nat) : list St :=
  match k with 0 => [press i 0 s] | S k' => press i (S k') s :: pts i s k' end.

Lemma pts_in : forall i s k x, In x (pts i s k) -> exists j, j <= k /\ x = press i j s.
Proof.
  intros i s k. induction k as [| k IH]; intros x Hx; simpl in Hx.
  - destruct Hx as [<- | []]. exists 0. split; [lia | reflexivity].
  - destruct Hx as [<- | Hx]; [exists (S k); split; [lia | reflexivity] |].
    destruct (IH x Hx) as [j [Hj ->]]. exists j. split; [lia | reflexivity].
Qed.

Lemma pts_length : forall i s k, length (pts i s k) = S k.
Proof. intros i s k. induction k; simpl; auto. Qed.

Lemma pts_nodup : forall i s n,
  (forall k, k < n -> p_settles (press i k s) i = true) -> NoDup (pts i s n).
Proof.
  intros i s n Hall. assert (Hd := press_distinct i s n Hall).
  assert (G : forall k, k <= n -> NoDup (pts i s k)).
  { induction k as [| k IH]; intro Hk; simpl.
    - constructor; [intros [] | constructor].
    - constructor; [| apply IH; lia].
      intro Hin. destruct (pts_in i s k _ Hin) as [j [Hj Heq]].
      apply (Hd j (S k)); [lia | lia | symmetry; exact Heq]. }
  apply G. lia.
Qed.

(** A button that settles at s stops settling within as many presses as there are states. *)
Theorem monotone_finite_button_fails : forall i s, p_settles s i = true ->
  exists k, k <= length states /\ p_settles (press i k s) i = false.
Proof.
  intros i s _.
  destruct (existsb (fun k => negb (p_settles (press i k s) i)) (seq 0 (length states))) eqn:E.
  - apply existsb_exists in E. destruct E as [k [Hk Hn]]. apply in_seq in Hk.
    exists k. split; [lia |]. apply negb_true_iff in Hn. exact Hn.
  - exfalso.
    assert (Hall : forall k, k < length states -> p_settles (press i k s) i = true).
    { intros k Hk. destruct (p_settles (press i k s) i) eqn:Ek; [reflexivity |].
      assert (existsb (fun k => negb (p_settles (press i k s) i)) (seq 0 (length states)) = true).
      { apply existsb_exists. exists k. split; [apply in_seq; lia | rewrite Ek; reflexivity]. }
      congruence. }
    pose proof (pts_nodup i s (length states) Hall) as Hnd.
    assert (Hinc : incl (pts i s (length states)) states) by (intros x _; apply covers).
    pose proof (NoDup_incl_length Hnd Hinc) as Hlen. rewrite pts_length in Hlen. lia.
Qed.

Theorem monotone_finite_no_button_price : (exists s i, p_settles s i = true) ->
  ~ exists c, toll_b St I p_settles c /\ ceiling_t St I p_settles (per_button St I c).
Proof.
  intros [s [i H]] Hc0.
  pose proof (proj1 (button_floor_ceiling_iff_homogeneous St I p_settles states covers) Hc0) as Hc.
  destruct (monotone_finite_button_fails i s H) as [k [_ Hk]].
  specialize (Hc i s (press i k s)). rewrite H, Hk in Hc. discriminate.
Qed.

End Monotone.

(** Without a bottom-to-top bound the per-button exact price exists: a count that only climbs. *)
Definition count_step (n : nat) (_ : unit) : nat := S n.
Definition count_settles (n : nat) (_ : unit) : bool := if le_dec (S n) n then false else true.

Theorem endless_count_has_button_price :
  toll_b nat unit count_settles (fun _ => 1) /\
  ceiling_t nat unit count_settles (per_button nat unit (fun _ => 1)).
Proof.
  split.
  - intros s i _. lia.
  - intros s i. unfold per_button, e, count_settles. destruct (le_dec (S s) s); [lia | lia].
Qed.

(** * With a price per transition, a finite machine holds its own receipt: the box is the counter *)

Section Receipt.

Variables (S I : Type).
Variable step : S -> I -> S.
Variable rd : S -> bool.
Hypothesis stays : forall s i, rd s = true -> rd (step s i) = true.

Theorem counter_is_the_box : forall s i,
  Nat.b2n (rd (step s i)) = Nat.b2n (rd s) + e S I (box_settles S I step rd) s i.
Proof.
  intros s i. unfold e, box_settles.
  destruct (rd s) eqn:E0; simpl.
  - rewrite (stays s i E0). reflexivity.
  - destruct (rd (step s i)); reflexivity.
Qed.

End Receipt.

(** The latch keeps its receipt in two states, with a paid step.  Its one move: from NO to YES, and
    from YES it stays at YES. *)
Definition latch (b : bool) (_ : unit) : bool :=
  match b with false => true | true => true end.

Theorem latch_receipt_two_states :
  (forall b i, Nat.b2n (latch b i) = Nat.b2n b + e bool unit (box_settles bool unit latch (fun b => b)) b i)
  /\ e bool unit (box_settles bool unit latch (fun b => b)) false tt = 1.
Proof.
  split; [| reflexivity].
  apply (counter_is_the_box bool unit latch (fun b => b)). intros s i _. destruct s; reflexivity.
Qed.

(** * Bennett's rule charged per step misses the settling step; charged per move it does not *)

Inductive pg : Type := four | fiveA | fiveB.
Definition pg_step (s : pg) (_ : unit) : pg :=
  match s with four => fiveA | fiveA => fiveB | fiveB => fiveB end.
Definition pg_done (s : pg) : bool := match s with four => false | _ => true end.
Definition pg_eqb (a b : pg) : bool :=
  match a, b with four, four | fiveA, fiveA | fiveB, fiveB => true | _, _ => false end.
Definition pg_all : list pg := [four; fiveA; fiveB].

(** How many states land where s lands. *)
Definition pile (s : pg) : nat :=
  length (filter (fun u => pg_eqb (pg_step u tt) (pg_step s tt)) pg_all).

Definition local_bennett (s : pg) (_ : unit) : nat := if Nat.leb 2 (pile s) then 1 else 0.
Definition move_bennett (_ : unit) : nat := 1.

Theorem local_bennett_misses :
  (forall s i, pg_done s = true -> pg_done (pg_step s i) = true) /\
  box_settles pg unit pg_step pg_done four tt = true /\
  pg_step fiveA tt = pg_step fiveB tt /\ fiveA <> fiveB /\
  pile four = 1 /\
  ~ toll_t pg unit (box_settles pg unit pg_step pg_done) local_bennett /\
  toll_b pg unit (box_settles pg unit pg_step pg_done) move_bennett.
Proof.
  split; [intros [] [] H; try discriminate; reflexivity |].
  split; [reflexivity |]. split; [reflexivity |]. split; [discriminate |]. split; [reflexivity |].
  split.
  - intro H. specialize (H four tt eq_refl). vm_compute in H. lia.
  - intros s i _. unfold move_bennett. lia.
Qed.

(** * Chapter nineteen's three states, priced per button *)

Inductive t3 : Type := blank | once | twice.
Inductive mv3 : Type := flip | smooth.
Definition t3_step (s : t3) (m : mv3) : t3 :=
  match m, s with
  | flip, blank => once | flip, x => x
  | smooth, blank => blank | smooth, _ => twice
  end.
Definition t3_yes (s : t3) : bool := match s with blank => false | _ => true end.
Definition t3_settles := box_settles t3 mv3 t3_step t3_yes.

Theorem three_states_per_button :
  (~ exists c : mv3 -> nat,
       (forall s m, t3_step s m = s -> c m = 0) /\ c flip = 1) /\
  (~ exists c : mv3 -> nat,
       toll_b t3 mv3 t3_settles c /\ ceiling_t t3 mv3 t3_settles (per_button t3 mv3 c)).
Proof.
  split.
  - intros [c [H1 H6]]. specialize (H1 once flip eq_refl). congruence.
  - apply (box_no_button_price t3 mv3 t3_step t3_yes [blank; once; twice]).
    + intros []; simpl; auto.
    + exists blank, flip. reflexivity.
Qed.

(** * One move, one price: a clock *)

Theorem one_move_is_a_clock : forall (S : Type) (f : S -> unit -> S) (c : unit -> nat) (s : S) (n : nat),
  run_cost S unit f (per_button S unit c) s (repeat tt n) = n * c tt.
Proof.
  intros S f c s n. revert s. induction n as [| n IH]; intro s; simpl; [reflexivity |].
  unfold per_button at 1. rewrite IH. lia.
Qed.

Print Assumptions least_transition_price.
Print Assumptions button_toll_iff_above_cstar.
Print Assumptions cstar_over_settling_states.
Print Assumptions clerk_exact_iff_no_collision.
Print Assumptions clerk_least_overcharge.
Print Assumptions p_ex_overcharge_exact.
Print Assumptions p_ex_on_move_name_is_cstar.
Print Assumptions move_name_collision_iff.
Print Assumptions run_ceiling_iff_step_ceiling.
Print Assumptions button_floor_ceiling_iff_homogeneous.
Print Assumptions box_no_button_price.
Print Assumptions monotone_finite_no_button_price.
Print Assumptions endless_count_has_button_price.
Print Assumptions latch_receipt_two_states.
Print Assumptions local_bennett_misses.
Print Assumptions three_states_per_button.
Print Assumptions one_move_is_a_clock.
Print Assumptions button_least_overcharge.
Print Assumptions cstar_overcharge_exact.
Print Assumptions button_floor_and_capable_ceiling_leave_cstar.
