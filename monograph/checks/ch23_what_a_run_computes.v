(* SCOPE NOTE: standalone proof scope. A check written beside the book: it states its own
   machine, moves, prices and readings as hypotheses and uses only the Coq standard library,
   so it does not import the foundation chain. *)
(* Chapter twenty-three: what a run computes is what it settles.

   A machine is a set of places and some moves, each move sending every place to a next one.
   A question is any yes-or-no question about where the machine is.  Its answer is kept from
   a place when every look from there on, along any run, agrees with the look now.

     what_is_kept_stays_kept            no move takes a kept answer back
     kept_is_what_every_later_look_agrees_on
     a_run_settles_something_exactly_when_there_is_no_way_back
                                        a run from x to y leaves some answer kept at y that
                                        was still open at x exactly when no run leads from y
                                        back to x
     a_move_settles_something_exactly_when_it_cannot_be_undone
     with_every_move_undone_there_is_always_a_way_back
     with_every_move_undone_nothing_is_settled
                                        a machine in which every move has a move that takes
                                        it back settles nothing, on any number of places
     a_machine_that_stops_and_stays_lands_two_on_one
     what_is_kept_grows_exactly_where_there_is_no_way_back
     any_record_that_stays_rises_only_where_there_is_no_way_back
                                        whatever record anybody keeps on the machine, if no
                                        move lowers it, it rises only on such a run
     a_record_that_stays_is_made_of_kept_questions
     it_is_a_thiele_machine_exactly_when
                                        the machine, read through what is kept, meets the
                                        three lines of the definition exactly when the moves
                                        with no way back are priced and some run from a start
                                        has no way back
     at_no_price_it_keeps_every_line_but_the_toll
     a_late_look_can_rely_on_it_exactly_when_it_is_kept
                                        with one rule: from some tick on every look agrees
                                        exactly when the answer is kept from some tick on
     with_one_rule_a_run_computes_something_exactly_when_its_start_never_comes_back
     with_no_two_arrows_meeting_there_is_always_a_way_back
     with_no_two_arrows_meeting_nothing_is_settled
     a_move_with_no_way_back_lands_two_on_one
     with_no_two_arrows_meeting_the_machine_comes_back_to_its_start_again_and_again
     the_stopping_definition_is_a_box_that_goes_up_and_stays
     a_run_that_stops_later_than_it_starts_raised_the_box
     a_figure_once_printed_is_kept
     what_turings_machine_computes_is_boxes_that_stay
     the_limit_definition_is_a_box_that_goes_up_and_stays *)
From Coq Require Import List Arith Lia.
Import ListNotations.

(* ---------- any machine, any moves ---------- *)
Section Machine.
  Variable X : Type.
  Variable M : Type.
  Variable step : M -> X -> X.

  Inductive reach : X -> X -> Prop :=
  | here : forall x, reach x x
  | further : forall m x y, reach (step m x) y -> reach x y.

  Lemma reach_trans : forall x y z, reach x y -> reach y z -> reach x z.
  Proof.
    intros x y z Hxy. induction Hxy as [x | m x y _ IH]; intro Hyz.
    - exact Hyz.
    - apply (further m). apply IH. exact Hyz.
  Qed.

  Lemma reach_step : forall m x, reach x (step m x).
  Proof. intros m x. apply (further m). apply here. Qed.

  (* The answer to Q is kept from x: every later look agrees with the look at x. *)
  Definition kept (Q : X -> Prop) (x : X) : Prop :=
    forall y, reach x y -> (Q y <-> Q x).

  (* The answer to Q is still open at x: some later look disagrees with the look at x. *)
  Definition unsettled (Q : X -> Prop) (x : X) : Prop :=
    exists y, reach x y /\ ~ (Q y <-> Q x).

  Lemma unsettled_is_not_kept : forall Q x, unsettled Q x -> ~ kept Q x.
  Proof. intros Q x [y [Hy Hne]] K. apply Hne. apply K. exact Hy. Qed.

  Theorem what_is_kept_stays_kept : forall Q m x, kept Q x -> kept Q (step m x).
  Proof.
    intros Q m x K y Hy.
    pose proof (K y (further m x y Hy)) as A.
    pose proof (K (step m x) (reach_step m x)) as B.
    tauto.
  Qed.

  Lemma kept_along : forall Q x y, reach x y -> kept Q x -> kept Q y.
  Proof.
    intros Q x y H. induction H as [x | m x y _ IH]; intro K.
    - exact K.
    - apply IH. apply what_is_kept_stays_kept. exact K.
  Qed.

  Theorem kept_is_what_every_later_look_agrees_on : forall Q x,
    kept Q x <-> (forall y z, reach x y -> reach x z -> (Q y <-> Q z)).
  Proof.
    intros Q x. split.
    - intros K y z Hy Hz. pose proof (K y Hy). pose proof (K z Hz). tauto.
    - intros H y Hy. apply H; [exact Hy | apply here].
  Qed.

  Theorem a_run_settles_something_exactly_when_there_is_no_way_back : forall x y,
    reach x y ->
    ((exists Q, unsettled Q x /\ kept Q y) <-> ~ reach y x).
  Proof.
    intros x y Hxy. split.
    - intros [Q [[z [Hxz Hne]] Ky]] Hyx. apply Hne.
      pose proof (Ky z (reach_trans y x z Hyx Hxz)) as A.
      pose proof (Ky x Hyx) as B.
      tauto.
    - intro Hno. exists (fun z => reach z x). split.
      + exists y. split; [exact Hxy |]. intros [_ H2]. apply Hno. apply H2. apply here.
      + intros z Hyz. split; intro H.
        * apply (reach_trans y z x); assumption.
        * exfalso. apply Hno. exact H.
  Qed.

  Corollary a_move_settles_something_exactly_when_it_cannot_be_undone : forall m x,
    (exists Q, unsettled Q x /\ kept Q (step m x)) <-> ~ reach (step m x) x.
  Proof.
    intros m x. apply a_run_settles_something_exactly_when_there_is_no_way_back.
    apply reach_step.
  Qed.

  (* Everything kept at y was already kept at x exactly when there is a way back. *)
  Theorem what_is_kept_grows_exactly_where_there_is_no_way_back : forall x y,
    reach x y ->
    ((forall Q, kept Q y -> kept Q x) <-> reach y x).
  Proof.
    intros x y Hxy. split.
    - intro H.
      assert (K : kept (fun z => reach y z) x).
      { apply H. intros z Hyz. split; intro; [apply here | exact Hyz]. }
      apply (K y Hxy). apply here.
    - intros Hyx Q K. apply (kept_along Q y x Hyx K).
  Qed.

  (* A machine built so that every move has a move that takes it back. *)
  Theorem with_every_move_undone_there_is_always_a_way_back :
    (forall m x, exists m', step m' (step m x) = x) ->
    forall x y, reach x y -> reach y x.
  Proof.
    intros U x y H. induction H as [x | m x y _ IH].
    - apply here.
    - apply (reach_trans y (step m x) x); [exact IH |].
      destruct (U m x) as [m' E]. apply (further m'). rewrite E. apply here.
  Qed.

  Theorem with_every_move_undone_nothing_is_settled :
    (forall m x, exists m', step m' (step m x) = x) ->
    forall x y, reach x y -> ~ (exists Q, unsettled Q x /\ kept Q y).
  Proof.
    intros U x y Hxy H.
    apply (proj1 (a_run_settles_something_exactly_when_there_is_no_way_back x y Hxy) H).
    apply with_every_move_undone_there_is_always_a_way_back; assumption.
  Qed.

  (* A record anybody keeps on the machine, in any order, that no move lowers. *)
  Section AnyRecord.
    Variable A : Type.
    Variable le : A -> A -> Prop.
    Hypothesis le_refl : forall a, le a a.
    Hypothesis le_trans : forall a b c, le a b -> le b c -> le a c.
    Variable r : X -> A.
    Hypothesis never_lowered : forall m x, le (r x) (r (step m x)).

    Lemma record_along : forall x y, reach x y -> le (r x) (r y).
    Proof.
      intros x y H. induction H as [x | m x y _ IH].
      - apply le_refl.
      - apply (le_trans _ (r (step m x))); [apply never_lowered | exact IH].
    Qed.

    Theorem any_record_that_stays_rises_only_where_there_is_no_way_back : forall x y,
      reach x y -> ~ le (r y) (r x) -> ~ reach y x.
    Proof. intros x y _ Hrise Hback. apply Hrise. apply record_along. exact Hback. Qed.

    Theorem a_record_that_stays_is_made_of_kept_questions : forall a x,
      le a (r x) -> kept (fun z => le a (r z)) x.
    Proof.
      intros a x Ha y Hy. split; intro H.
      - exact Ha.
      - apply (le_trans _ (r x)); [exact Ha | apply record_along; exact Hy].
    Qed.
  End AnyRecord.

  (* The machine read through what is kept.  x is below y when everything kept at x is kept
     at y.  The three lines are the definition's: the toll, a record no move lowers, and a
     run from a start that raises it. *)
  Variable price : M -> nat.
  Variable start : X -> Prop.

  Definition below (x y : X) : Prop := forall Q, kept Q x -> kept Q y.
  Definition never_lowers : Prop := forall m x, below x (step m x).
  Definition toll : Prop := forall m x, ~ below (step m x) x -> price m >= 1.
  Definition some_run_raises_it : Prop :=
    exists s y, start s /\ reach s y /\ ~ below y s.
  Definition thiele : Prop := toll /\ never_lowers /\ some_run_raises_it.

  Lemma below_refl : forall x, below x x.
  Proof. intros x Q K. exact K. Qed.

  Lemma below_trans : forall x y z, below x y -> below y z -> below x z.
  Proof. intros x y z A B Q K. apply B. apply A. exact K. Qed.

  Theorem the_kept_record_is_never_lowered : never_lowers.
  Proof. intros m x Q K. apply what_is_kept_stays_kept. exact K. Qed.

  Lemma below_back : forall x y, reach x y -> (below y x <-> reach y x).
  Proof. intros x y H. apply what_is_kept_grows_exactly_where_there_is_no_way_back. exact H. Qed.

  Theorem it_is_a_thiele_machine_exactly_when :
    thiele <->
    ((forall m x, ~ reach (step m x) x -> price m >= 1) /\
     (exists s y, start s /\ reach s y /\ ~ reach y s)).
  Proof.
    split.
    - intros [T [_ [s [y [Hs [Hsy Hup]]]]]]. split.
      + intros m x Hno. apply (T m x). intro B. apply Hno.
        apply (proj1 (below_back x (step m x) (reach_step m x))). exact B.
      + exists s, y. split; [exact Hs | split; [exact Hsy |]].
        intro Hback. apply Hup. apply (proj2 (below_back s y Hsy)). exact Hback.
    - intros [T [s [y [Hs [Hsy Hno]]]]]. split; [| split].
      + intros m x Hup. apply (T m x). intro Hback. apply Hup.
        apply (proj2 (below_back x (step m x) (reach_step m x))). exact Hback.
      + apply the_kept_record_is_never_lowered.
      + exists s, y. split; [exact Hs | split; [exact Hsy |]].
        intro B. apply Hno. apply (proj1 (below_back s y Hsy)). exact B.
  Qed.

  (* Set every price to nothing.  The record is still never lowered, and if any run from a
     start raises it, the one line that fails is the toll. *)
  Theorem at_no_price_it_keeps_every_line_but_the_toll :
    (forall m, price m = 0) -> some_run_raises_it -> never_lowers /\ ~ toll.
  Proof.
    intros Hzero [s [y [_ [Hsy Hup]]]]. split.
    - apply the_kept_record_is_never_lowered.
    - intro T.
      assert (Hnn : forall a b, reach a b -> ~ ~ below b a).
      { intros a b H. induction H as [a | m a b _ IH].
        - intro N. apply N. apply below_refl.
        - intro N. apply IH. intro B1.
          assert (N2 : ~ ~ below (step m a) a).
          { intro N3. pose proof (T m a N3) as P. rewrite Hzero in P. lia. }
          apply N2. intro B2. apply N. apply (below_trans b (step m a) a); assumption. }
      apply (Hnn s y Hsy). exact Hup.
  Qed.
End Machine.

Arguments reach {X M} step x y.
Arguments here {X M} step x.
Arguments further {X M} step m x y _.
Arguments kept {X M} step Q x.
Arguments unsettled {X M} step Q x.

(* ---------- one rule ---------- *)
Section OneRule.
  Variable X : Type.
  Variable f : X -> X.

  Fixpoint iter (n : nat) (x : X) : X :=
    match n with
    | 0 => x
    | S k => iter k (f x)
    end.

  Definition one (_ : unit) : X -> X := f.

  Lemma iter_S : forall n x, iter (S n) x = f (iter n x).
  Proof. induction n; intro x; simpl; [reflexivity |]. rewrite <- IHn. reflexivity. Qed.

  Lemma iter_add : forall a b x, iter (a + b) x = iter b (iter a x).
  Proof. induction a; intros b x; simpl; [reflexivity | apply IHa]. Qed.

  Lemma reach_one : forall x y, reach one x y <-> exists n, y = iter n x.
  Proof.
    intros x y. split.
    - intro H. induction H as [x | m x y _ [n Hn]].
      + exists 0. reflexivity.
      + exists (S n). exact Hn.
    - intros [n Hn]. subst y. revert x. induction n; intro x; simpl.
      + apply here.
      + apply (further one tt). apply IHn.
  Qed.

  Lemma kept_one : forall Q x, kept one Q x <-> (forall n, Q (iter n x) <-> Q x).
  Proof.
    intros Q x. split.
    - intros K n. apply K. apply reach_one. exists n. reflexivity.
    - intros H y Hy. apply reach_one in Hy. destruct Hy as [n Hn]. subst y. apply H.
  Qed.

  (* Whoever looks late enough can rely on the answer: from some tick on, every look agrees. *)
  Definition relied (Q : X -> Prop) (s : X) : Prop :=
    exists T, forall t, T <= t -> (Q (iter t s) <-> Q (iter T s)).

  Theorem a_late_look_can_rely_on_it_exactly_when_it_is_kept : forall Q s,
    relied Q s <-> exists T, kept one Q (iter T s).
  Proof.
    intros Q s. split.
    - intros [T H]. exists T. apply kept_one. intro n.
      rewrite <- iter_add. apply H. lia.
    - intros [T K]. exists T. intros t Ht.
      replace t with (T + (t - T)) by lia. rewrite iter_add.
      apply (proj1 (kept_one Q (iter T s)) K).
  Qed.

  Lemma iter_loop : forall n s, iter n s = s -> forall k, iter (k * n) s = s.
  Proof.
    intros n s H. induction k; simpl; [reflexivity |].
    rewrite iter_add. rewrite H. exact IHk.
  Qed.

  Theorem with_one_rule_a_run_computes_something_exactly_when_its_start_never_comes_back :
    forall s,
      (exists Q T, unsettled one Q s /\ kept one Q (iter T s)) <->
      (forall n, 1 <= n -> iter n s <> s).
  Proof.
    intro s. split.
    - intros [Q [T [U K]]] n Hn Hloop.
      assert (Hsy : reach one s (iter T s)) by (apply reach_one; exists T; reflexivity).
      apply (proj1 (a_run_settles_something_exactly_when_there_is_no_way_back
                      X unit one s (iter T s) Hsy)).
      + exists Q. split; assumption.
      + apply reach_one. exists (T * n - T).
        rewrite <- iter_add. replace (T + (T * n - T)) with (T * n) by nia.
        symmetry. apply iter_loop. exact Hloop.
    - intro Hnever.
      assert (Hno : ~ reach one (iter 1 s) s).
      { intro H. apply reach_one in H. destruct H as [n Hn].
        apply (Hnever (1 + n)); [lia |]. rewrite iter_add. symmetry. exact Hn. }
      assert (Hsy : reach one s (iter 1 s)) by (apply reach_one; exists 1; reflexivity).
      destruct (proj2 (a_run_settles_something_exactly_when_there_is_no_way_back
                         X unit one s (iter 1 s) Hsy) Hno) as [Q [U K]].
      exists Q, 1. split; assumption.
  Qed.
End OneRule.

Arguments iter {X} f n x.
Arguments one {X} f _ _.
Arguments relied {X} f Q s.

(* ---------- finitely many places ---------- *)
Section Finite.
  Variable X : Type.
  Hypothesis eq_dec : forall a b : X, {a = b} + {a <> b}.
  Variable all : list X.
  Hypothesis all_in : forall x, In x all.

  Lemma NoDup_snoc : forall (l : list X) a, NoDup l -> ~ In a l -> NoDup (l ++ [a]).
  Proof.
    induction l; intros b Hnd Hnin; simpl.
    - constructor; [auto | constructor].
    - inversion Hnd; subst. constructor.
      + intro Hin. apply in_app_or in Hin. destruct Hin as [Hin | [<- | []]].
        * contradiction.
        * apply Hnin. simpl; auto.
      + apply IHl; auto. intro. apply Hnin. simpl; auto.
  Qed.

  Lemma nodup_or_collision : forall (g : nat -> X) m,
    NoDup (map g (seq 0 m)) \/ exists i j, i < j /\ j < m /\ g j = g i.
  Proof.
    intros g m. induction m.
    - left. constructor.
    - rewrite seq_S, map_app. simpl.
      destruct (In_dec eq_dec (g m) (map g (seq 0 m))) as [Hin | Hnin].
      + right. apply in_map_iff in Hin. destruct Hin as [i [Hgi Hi]]. apply in_seq in Hi.
        exists i, m. split; [lia | split; [lia | auto]].
      + destruct IHm as [Hnd | [i [j [Hij [Hj Hg]]]]].
        * left. apply NoDup_snoc; auto.
        * right. exists i, j. split; [lia | split; [lia | auto]].
  Qed.

  Section OneMap.
    Variable g : X -> X.
    Hypothesis g_inj : forall a b, g a = g b -> a = b.

    Lemma iter_inj : forall n a b, iter g n a = iter g n b -> a = b.
    Proof. induction n; intros a b H; simpl in H; [exact H |]. apply g_inj. apply IHn. exact H. Qed.

    Lemma comes_back : forall x, exists p, 1 <= p /\ iter g p x = x.
    Proof.
      intro x.
      destruct (nodup_or_collision (fun i => iter g i x) (S (length all)))
        as [Hnd | [i [j [Hij [_ Heq]]]]].
      - exfalso.
        assert (Hlen : length (map (fun i => iter g i x) (seq 0 (S (length all)))) <= length all).
        { apply NoDup_incl_length; [exact Hnd |]. intros a _. apply all_in. }
        rewrite map_length, seq_length in Hlen. lia.
      - exists (j - i). split; [lia |].
        apply (iter_inj i). rewrite <- iter_add.
        replace (j - i + i) with j by lia. exact Heq.
    Qed.
  End OneMap.

  Variable M : Type.
  Variable step : M -> X -> X.

  Lemma reach_iter : forall m n x, reach step x (iter (step m) n x).
  Proof.
    intros m n. induction n; intro x; simpl.
    - apply here.
    - apply (further step m). apply IHn.
  Qed.

  Theorem with_no_two_arrows_meeting_there_is_always_a_way_back :
    (forall m a b, step m a = step m b -> a = b) ->
    forall x y, reach step x y -> reach step y x.
  Proof.
    intros Hinj x y H. induction H as [x | m x y _ IH].
    - apply here.
    - apply (reach_trans X M step y (step m x) x); [exact IH |].
      destruct (comes_back (step m) (Hinj m) x) as [p [Hp Hloop]].
      destruct p as [| p]; [lia |]. simpl in Hloop.
      rewrite <- Hloop at 2. apply reach_iter.
  Qed.

  Corollary with_no_two_arrows_meeting_nothing_is_settled :
    (forall m a b, step m a = step m b -> a = b) ->
    forall x y, reach step x y ->
      ~ (exists Q, unsettled step Q x /\ kept step Q y).
  Proof.
    intros Hinj x y Hxy Hex.
    apply (proj1 (a_run_settles_something_exactly_when_there_is_no_way_back X M step x y Hxy) Hex).
    apply with_no_two_arrows_meeting_there_is_always_a_way_back; assumption.
  Qed.

  Lemma hit_or_not : forall (g : X -> X) a l,
    (exists b, In b l /\ a <> b /\ g a = g b) \/ (forall b, In b l -> g a = g b -> a = b).
  Proof.
    intros g a l. induction l as [| c l IH].
    - right. intros b [].
    - destruct IH as [[b [Hb [Hne He]]] | Hall].
      + left. exists b. split; [right; exact Hb | split; assumption].
      + destruct (eq_dec (g a) (g c)) as [He | Hne].
        * destruct (eq_dec a c) as [Hac | Hac].
          -- right. intros b [<- | Hb] Hg; [exact Hac | apply Hall; assumption].
          -- left. exists c. split; [left; reflexivity | split; assumption].
        * right. intros b [<- | Hb] Hg; [contradiction | apply Hall; assumption].
  Qed.

  Lemma one_to_one_or_collision : forall (g : X -> X) l,
    (exists a b, a <> b /\ g a = g b) \/
    (forall a b, In a l -> In b l -> g a = g b -> a = b).
  Proof.
    intros g l. induction l as [| c l IH].
    - right. intros a b [].
    - destruct IH as [Hc | Hall]; [left; exact Hc |].
      destruct (hit_or_not g c l) as [[b [_ [Hne He]]] | Hc].
      + left. exists c, b. split; assumption.
      + right. intros a b [<- | Ha] [<- | Hb] Hg.
        * reflexivity.
        * apply Hc; assumption.
        * symmetry. apply Hc; [exact Ha | symmetry; exact Hg].
        * apply Hall; assumption.
  Qed.

  Theorem a_move_with_no_way_back_lands_two_on_one : forall m x,
    ~ reach step (step m x) x -> exists a b, a <> b /\ step m a = step m b.
  Proof.
    intros m x Hno.
    destruct (one_to_one_or_collision (step m) all) as [Hc | Hinj]; [exact Hc |].
    exfalso. apply Hno.
    assert (Hi : forall a b, step m a = step m b -> a = b).
    { intros a b. apply Hinj; apply all_in. }
    destruct (comes_back (step m) Hi x) as [p [Hp Hloop]].
    destruct p as [| p]; [lia |]. simpl in Hloop.
    rewrite <- Hloop at 2. apply reach_iter.
  Qed.

  Theorem with_no_two_arrows_meeting_the_machine_comes_back_to_its_start_again_and_again :
    forall g : X -> X, (forall a b, g a = g b -> a = b) ->
    forall s, exists p, 1 <= p /\ forall k, iter g (k * p) s = s.
  Proof.
    intros g Hinj s. destruct (comes_back g Hinj s) as [p [Hp Hloop]].
    exists p. split; [exact Hp |]. apply iter_loop. exact Hloop.
  Qed.
End Finite.

(* ---------- the stopping definition ---------- *)
Section Stopping.
  Variable X A : Type.
  Variable next : X -> option X.   (* None: the machine has stopped *)
  Variable out : X -> A.

  Definition go (x : X) : X := match next x with Some y => y | None => x end.
  Definition stopped (x : X) : Prop := next x = None.
  Definition stops_with (s : X) (a : A) : Prop :=
    exists T, stopped (iter go T s) /\ out (iter go T s) = a.
  Definition stop_box (a : A) (x : X) : Prop := stopped x /\ out x = a.

  Lemma stopped_stays : forall n x, stopped x -> iter go n x = x.
  Proof.
    induction n; intros x H; simpl; [reflexivity |].
    assert (E : go x = x) by (unfold go; rewrite H; reflexivity).
    rewrite E. apply IHn. exact H.
  Qed.

  Theorem the_stopping_definition_is_a_box_that_goes_up_and_stays : forall s a,
    stops_with s a <->
    exists T, stop_box a (iter go T s) /\ kept (one go) (stop_box a) (iter go T s).
  Proof.
    intros s a. split.
    - intros [T [Hs Ho]]. exists T. split; [split; assumption |].
      apply kept_one. intro n. rewrite (stopped_stays n _ Hs). tauto.
    - intros [T [[Hs Ho] _]]. exists T. split; assumption.
  Qed.

  Theorem a_run_that_stops_later_than_it_starts_raised_the_box : forall s a,
    ~ stopped s -> stops_with s a -> unsettled (one go) (stop_box a) s.
  Proof.
    intros s a Hns [T [Hs Ho]]. exists (iter go T s). split.
    - apply reach_one. exists T. reflexivity.
    - intros [H _]. apply Hns. apply H. split; assumption.
  Qed.
End Stopping.

(* ---------- Turing's definition of 1936: the figures printed, in order ---------- *)
Section Figures.
  Variable X F : Type.
  Variable f : X -> X.
  Variable figs : X -> list F.     (* the figures printed so far, in order *)
  (* His tables never rub a figure out. *)
  Hypothesis no_figure_is_unprinted : forall x, exists more, figs (f x) = figs x ++ more.

  Definition begins (w : list F) (x : X) : Prop := exists rest, figs x = w ++ rest.

  Lemma begins_step : forall w x, begins w x -> begins w (f x).
  Proof.
    intros w x [rest H]. destruct (no_figure_is_unprinted x) as [more Hm].
    exists (rest ++ more). rewrite Hm, H, app_assoc. reflexivity.
  Qed.

  Lemma begins_iter : forall w n x, begins w x -> begins w (iter f n x).
  Proof.
    intros w n. induction n; intros x H; simpl; [exact H |].
    apply IHn. apply begins_step. exact H.
  Qed.

  Theorem a_figure_once_printed_is_kept : forall w x,
    begins w x -> kept (one f) (begins w) x.
  Proof.
    intros w x H. apply kept_one. intro n. split; intro; [exact H | apply begins_iter; exact H].
  Qed.

  Theorem what_turings_machine_computes_is_boxes_that_stay : forall s w,
    (exists T, begins w (iter f T s)) <->
    (exists T, begins w (iter f T s) /\ kept (one f) (begins w) (iter f T s)).
  Proof.
    intros s w. split.
    - intros [T H]. exists T. split; [exact H | apply a_figure_once_printed_is_kept; exact H].
    - intros [T [H _]]. exists T. exact H.
  Qed.
End Figures.

(* ---------- the limit definition: guesses that change only so many times ---------- *)
Section Limit.
  Variable X A : Type.
  Variable f : X -> X.
  Variable guess : X -> A.

  Definition in_the_limit (s : X) (a : A) : Prop :=
    exists T, forall t, T <= t -> guess (iter f t s) = a.

  Theorem the_limit_definition_is_a_box_that_goes_up_and_stays : forall s a,
    in_the_limit s a <->
    exists T, guess (iter f T s) = a /\ kept (one f) (fun x => guess x = a) (iter f T s).
  Proof.
    intros s a. split.
    - intros [T H]. exists T. split; [apply H; lia |].
      apply kept_one. intro n. rewrite <- iter_add.
      split; intro; apply H; lia.
    - intros [T [Ha K]]. exists T. intros t Ht.
      replace t with (T + (t - T)) by lia. rewrite iter_add.
      apply (proj1 (kept_one X f _ _) K). exact Ha.
  Qed.
End Limit.

(* ---------- stopping and staying ---------- *)
(* A machine that steps to a place and then stands still there has landed two places on one:
   the place it came from and the place it stands on. *)
Theorem a_machine_that_stops_and_stays_lands_two_on_one :
  forall (X : Type) (f : X -> X) (x : X),
    f x <> x -> f (f x) = f x -> exists a b, a <> b /\ f a = f b.
Proof.
  intros X f x Hmove Hstay. exists x, (f x). split.
  - intro E. apply Hmove. symmetry. exact E.
  - symmetry. exact Hstay.
Qed.

Print Assumptions what_is_kept_stays_kept.
Print Assumptions kept_is_what_every_later_look_agrees_on.
Print Assumptions a_run_settles_something_exactly_when_there_is_no_way_back.
Print Assumptions a_move_settles_something_exactly_when_it_cannot_be_undone.
Print Assumptions with_every_move_undone_there_is_always_a_way_back.
Print Assumptions with_every_move_undone_nothing_is_settled.
Print Assumptions a_machine_that_stops_and_stays_lands_two_on_one.
Print Assumptions what_is_kept_grows_exactly_where_there_is_no_way_back.
Print Assumptions any_record_that_stays_rises_only_where_there_is_no_way_back.
Print Assumptions a_record_that_stays_is_made_of_kept_questions.
Print Assumptions it_is_a_thiele_machine_exactly_when.
Print Assumptions at_no_price_it_keeps_every_line_but_the_toll.
Print Assumptions a_late_look_can_rely_on_it_exactly_when_it_is_kept.
Print Assumptions with_one_rule_a_run_computes_something_exactly_when_its_start_never_comes_back.
Print Assumptions with_no_two_arrows_meeting_there_is_always_a_way_back.
Print Assumptions with_no_two_arrows_meeting_nothing_is_settled.
Print Assumptions a_move_with_no_way_back_lands_two_on_one.
Print Assumptions with_no_two_arrows_meeting_the_machine_comes_back_to_its_start_again_and_again.
Print Assumptions the_stopping_definition_is_a_box_that_goes_up_and_stays.
Print Assumptions a_run_that_stops_later_than_it_starts_raised_the_box.
Print Assumptions a_figure_once_printed_is_kept.
Print Assumptions what_turings_machine_computes_is_boxes_that_stay.
Print Assumptions the_limit_definition_is_a_box_that_goes_up_and_stays.

Module DeclaredInterface.
Section Outcomes.
Variable O : Type.
Definition guarantee (possible correct : O -> Prop) := forall o, possible o -> correct o.
Definition newly (before after correct : O -> Prop) :=
  (exists o, before o /\ ~ correct o) /\ guarantee after correct.
Theorem same_guarantees_iff_same_outcomes (a b : O -> Prop) :
  (forall C, guarantee a C <-> guarantee b C) <-> (forall o, a o <-> b o).
Proof.
  unfold guarantee. split.
  - intros H o. split; [apply (proj2 (H b)) | apply (proj1 (H a))]; auto.
  - intros H C. split; intros G o Ho; apply G; apply H; assumption.
Qed.
Theorem newly_invariant (a b a' b' C : O -> Prop) :
  (forall o, a o <-> a' o) -> (forall o, b o <-> b' o) ->
  (newly a b C <-> newly a' b' C).
Proof.
  intros A B. unfold newly. rewrite (proj2 (same_guarantees_iff_same_outcomes b b') B C).
  split; intros [[o [Ho Hbad]] G]; split; auto; exists o; split; auto; apply A; auto.
Qed.
End Outcomes.

Section Histories.
Variables X Y I O : Type.
Variable step : X -> I -> X.
Variable next : Y -> I -> Y.
Variable read : X -> O.
Variable look : Y -> O.
Variable project : Y -> X.
Hypothesis moves_commute : forall y i, project (next y i) = step (project y) i.
Hypothesis reads_commute : forall y, look y = read (project y).

Fixpoint run {S} (f : S -> I -> S) s (moves : list I) :=
  match moves with [] => s | i :: rest => run f (f s i) rest end.
Lemma project_run y moves : project (run next y moves) = run step (project y) moves.
Proof. revert y. induction moves; intros; simpl; auto. rewrite IHmoves, moves_commute. reflexivity. Qed.
Theorem same_reads_on_every_continuation y moves :
  look (run next y moves) = read (run step (project y) moves).
Proof. rewrite reads_commute, project_run. reflexivity. Qed.
Theorem permitted_observations_agree y (allowed : list I -> Prop) o :
  (exists tr, allowed tr /\ look (run next y tr) = o) <->
  (exists tr, allowed tr /\ read (run step (project y) tr) = o).
Proof. split; intros [tr [H E]]; exists tr; split; auto;
  rewrite same_reads_on_every_continuation in *; auto. Qed.
End Histories.

Section Memory.
Variables X H I O : Type.
Variable step : X -> I -> X.
Variable update : X -> H -> I -> H.
Variable read : X -> O.
Definition paired (s : X*H) i := (step (fst s) i, update (fst s) (snd s) i).
Theorem unused_memory (s : X*H) allowed o :
  (exists tr, allowed tr /\ read (fst (run _ paired s tr)) = o) <->
  (exists tr, allowed tr /\ read (run _ step (fst s) tr) = o).
Proof. apply (@permitted_observations_agree X (X*H) I O step paired read
  (fun s => read (fst s)) fst); reflexivity. Qed.
End Memory.

Definition sample (s : bool * option bool) :=
  (negb (fst s), match snd s with Some v => Some v | None => Some (negb (fst s)) end).
Theorem timed_gate b :
  fst (sample (b,None)) = negb b /\ fst (sample (sample (b,None))) = b /\
  forall n, snd (Nat.iter (S n) sample (b,None)) = Some (negb b).
Proof.
  split; [reflexivity|]. split; [destruct b; reflexivity|].
  intro n. induction n; [reflexivity|].
  change (snd (sample (Nat.iter (S n) sample (b,None))) = Some (negb b)).
  change ((match snd (Nat.iter (S n) sample (b,None)) with Some v => Some v | None => Some (negb (fst (Nat.iter (S n) sample (b,None)))) end) = Some (negb b)).
  rewrite IHn. reflexivity.
Qed.

Theorem prefix_read {A} (p later : list A) : firstn (length p) (p ++ later) = p.
Proof. induction p; simpl; congruence. Qed.
Definition eventually (x : nat -> bool) b := exists n, forall k, n <= k -> x k = b.
Theorem no_finite_zero_prefix_guarantees_the_limit n :
  exists x y, (forall k, k < n -> x k = y k) /\ eventually x false /\ eventually y true.
Proof.
  (* SAFE: the all-zero stream is one side of the counterexample. The other
     agrees for the first n ticks and then gives the opposite answer forever. *)
  exists (fun _ => false), (fun k => Nat.leb n k). split.
  - intros k Hk. symmetry. now apply Nat.leb_gt.
  - split; exists n; intros; [reflexivity | now apply Nat.leb_le].
Qed.
End DeclaredInterface.
Print Assumptions DeclaredInterface.same_guarantees_iff_same_outcomes.
Print Assumptions DeclaredInterface.newly_invariant.
Print Assumptions DeclaredInterface.unused_memory.
Print Assumptions DeclaredInterface.timed_gate.
Print Assumptions DeclaredInterface.prefix_read.
Print Assumptions DeclaredInterface.no_finite_zero_prefix_guarantees_the_limit.

(* The caller chooses the next button. A reply can include its modeled price.
   Commands are matched at completed presses, allowing internal tape work. *)
Module FiniteTrialCode.
Section Dialogues.
Context {Button Reading Reply : Type}.
Record Desk (S : Type) := {
  look : S -> Reading;
  press : S -> Button -> S;
  receipt : S -> Button -> Reply
}.
Arguments look {S} _ _.
Arguments press {S} _ _ _.
Arguments receipt {S} _ _ _.

Fixpoint later {S} (d : Desk S) (s : S) (w : list Button)
  : list (Reply * Reading) :=
  match w with
  | nil => nil
  | i :: rest =>
    let t := press d s i in
    (receipt d s i, look d t) :: later d t rest
  end.
Definition dialogue {S} (d : Desk S) (s : S) (w : list Button) :=
  (look d s, later d s w).
Definition same_trials {S} (d : Desk S) (s t : S) :=
  forall w, dialogue d s w = dialogue d t w.

Theorem same_trials_step {S} (d : Desk S) (s t : S) (i : Button) :
  same_trials d s t ->
  look d s = look d t /\ receipt d s i = receipt d t i /\
  same_trials d (press d s i) (press d t i).
Proof.
  intros H. pose proof (H nil) as H0. pose proof (H (i :: nil)) as H1.
  unfold dialogue in H0, H1. simpl in H0, H1.
  split; [congruence|]. split; [congruence|].
  intro w. pose proof (H (i :: w)) as Hw.
  unfold dialogue in Hw |- *. simpl in Hw. congruence.
Qed.

Theorem matching_buttons_preserve_trials {S} (d : Desk S) (related : S -> S -> Prop)
    (read_match : forall s t, related s t -> look d s = look d t)
    (reply_match : forall s t i, related s t -> receipt d s i = receipt d t i)
    (land_match : forall s t i, related s t -> related (press d s i) (press d t i)) :
  forall s t, related s t -> same_trials d s t.
Proof.
  assert (H : forall w s t, related s t -> later d s w = later d t w).
  { induction w as [|i rest IH]; intros s t Hst; simpl; [reflexivity|].
    pose proof (land_match s t i Hst) as Hnext.
    rewrite (reply_match s t i Hst), (read_match _ _ Hnext), (IH _ _ Hnext).
    reflexivity. }
  intros s t Hst w. unfold dialogue. now rewrite (read_match _ _ Hst), (H w _ _ Hst).
Qed.

Section Encoding.
Context {S Code : Type} (source : Desk S) (machine : Desk Code) (encode : S -> Code).
Hypothesis read_code : forall s, look machine (encode s) = look source s.
Hypothesis next_code : forall s i, press machine (encode s) i = encode (press source s i).
Hypothesis receipt_code : forall s i, receipt machine (encode s) i = receipt source s i.

Theorem coded_dialogue : forall w s,
  dialogue machine (encode s) w = dialogue source s w.
Proof.
  intros w. assert (H : forall s, later machine (encode s) w = later source s w).
  { induction w as [|i rest IH]; intro s; simpl; [reflexivity|].
    rewrite next_code, receipt_code, read_code, IH. reflexivity. }
  intro s. unfold dialogue. now rewrite read_code, H.
Qed.
End Encoding.

Theorem differing_trial_forbids_shared_code {S Code} (d : Desk S)
    (encode : S -> Code) (predict : Code -> list Button -> Reading * list (Reply * Reading))
    (faithful : forall s w, predict (encode s) w = dialogue d s w) :
  forall s t w, dialogue d s w <> dialogue d t w -> encode s <> encode t.
Proof.
  intros s t w distinguish equal. apply distinguish.
  rewrite <- (faithful s w), <- (faithful t w), equal. reflexivity.
Qed.
Section ReplayHistory.
Context {S Input : Type} (d : Desk S) (start : Input -> S).
Fixpoint after_word (s : S) (w : list Button) : S :=
  match w with
  | nil => s
  | i :: rest => after_word (press d s i) rest
  end.

Lemma after_one_more s w i :
  after_word s (w ++ i :: nil) = press d (after_word s w) i.
Proof. revert s. induction w; intros; simpl; [reflexivity|apply IHw]. Qed.

(* Storing only the named start and the buttons so far suffices.  read_back
   and reply_back are obtained on paper from the last entry of a finite
   dialogue, or its initial reading for an empty history. *)
Variable read_back : Input -> list Button -> Reading.
Variable reply_back : Input -> list Button -> Button -> Reply.
Hypothesis read_back_ok : forall x w,
  read_back x w = look d (after_word (start x) w).
Hypothesis reply_back_ok : forall x w i,
  reply_back x w i = receipt d (after_word (start x) w) i.
Definition journal : Desk (Input * list Button) :=
  {| look := fun h => read_back (fst h) (snd h);
     press := fun h i => (fst h, snd h ++ i :: nil);
     receipt := fun h i => reply_back (fst h) (snd h) i |}.

Theorem saved_commands_replay x w :
  forall h, dialogue journal (x,h) w = dialogue d (after_word (start x) h) w.
Proof.
  assert (H : forall h, later journal (x,h) w = later d (after_word (start x) h) w).
  { induction w as [|i rest IH]; intro h; simpl; [reflexivity|].
    rewrite reply_back_ok, read_back_ok, IH, after_one_more. reflexivity. }
  intro h. unfold dialogue. simpl. now rewrite H, read_back_ok.
Qed.
End ReplayHistory.
End Dialogues.
End FiniteTrialCode.
Print Assumptions FiniteTrialCode.coded_dialogue.
Print Assumptions FiniteTrialCode.same_trials_step.
Print Assumptions FiniteTrialCode.differing_trial_forbids_shared_code.
Print Assumptions FiniteTrialCode.saved_commands_replay.
Print Assumptions FiniteTrialCode.matching_buttons_preserve_trials.
