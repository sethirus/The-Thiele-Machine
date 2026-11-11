(* SCOPE NOTE: standalone proof scope. A short check written beside the book: it states its own
   motions and forces as definitions and hypotheses on the Coq standard library alone, and does not
   import the foundation chain. *)
(** Newton's mechanics, both sides: when it forgets, and when it never does.

    The chapter "Heat" says classical mechanics carries each exact state
    forward to exactly one next state and could carry it back.  That needs a
    condition on the force, and this file proves both sides of it on Coq's
    standard real numbers.

    The side where it fails.  John D. Norton's dome (Philosophy of Science
    75(5), 2008): a unit mass on a dome obeys r'' = sqrt r, r its distance
    from the top along the surface.  The mass resting on the top, and the
    mass sent up with just the right speed so that it reaches the top at time
    T and stays, r(t) = (T - t)^4 / 144 up to T and 0 after, both obey it at
    every moment.  They start apart and are the same from T on, place and
    speed ([the_dome_merges]): two exact states land on one.  Norton's own
    reading runs forward: one mass resting on the top can stay forever or
    slide off at any time T, and both obey the law ([the_dome_branches]).
    The force sqrt r has no Lipschitz bound near the top: however big a
    number K you pick, and however close to the top you look, some place
    there has a force more than K times its distance from the top
    ([the_dome_force_has_no_bound_near_the_top]).

    The side where it holds.  Say the force has a Lipschitz bound near each
    state a motion passes through: for some distance around that state, in
    the time and in every place and speed, the change in the force is at
    most a fixed multiple L of the change in places and speeds, adding up
    the coordinate differences.  Then two motions over the same stretch of
    time that agree in every place and every speed at one moment agree at
    every moment of it, before and after ([newton_never_forgets_locally]).
    It holds in any number of coordinates, so for any number of bodies in
    space, with a force that may depend on the time, every place and every
    speed.  The force is the push per unit of mass, so masses are folded
    into it.  A bound on bounded sets, or one bound everywhere, is a special
    case ([newton_never_forgets], [newton_never_forgets_with_one_bound]).
    Said the book's way, no two such motions are in different states at one
    time and the same state at another ([newton_never_merges]).  The plain
    one-body form, x'' = F x with |F x - F y| <= L |x - y|, is
    [one_body_never_forgets].  On a line, a force whose rate of change with
    place is itself continuous has such a bound near every place, so it
    never forgets either ([one_body_with_a_smooth_force_never_forgets]).

    The proof uses no integrals.  On a stretch of time short enough that L
    times its length is small, the mean value theorem bounds the biggest gap
    between the two motions by half of itself, so the gap is zero
    ([short_stretch]).  Stretch after stretch covers any bounded stretch
    ([forward]).  And the last moment up to which the gap has stayed closed
    can't come before the end, because near that moment the force's bound
    keeps the gap closed a little longer ([gap_stays_closed]).

    The two sides fit: the theorem and the dome's merge together prove again
    that the dome's force has no Lipschitz bound near the top
    ([the_merge_and_the_theorem_agree], [the_merge_and_the_local_theorem_agree]).

    What this file doesn't prove.  That a motion exists from every state: it
    proves there is at most one, forward and back, and "exactly one next
    state" needs both; existence under such a bound is the Picard-Lindelof
    theorem, not proved here.  And that in more than one coordinate a force
    whose rates of change are continuous has a Lipschitz bound near every
    state: that is proved here on a line only.

    The last part ties this file to the one on the rational numbers: there,
    with no axioms, the same two dome motions are checked at every rational
    time; here that rational statement is derived from the real one
    ([the_rational_dome_follows_from_the_real_one]). *)

From Coq Require Import Reals Lra Lia QArith Qabs Qreals.
Open Scope R_scope.

(** * Part one: the dome *)

(** ** Derivatives from a square bound *)

Lemma abs_le_split : forall x y, Rabs x <= y -> - y <= x <= y.
Proof. intros x y H. unfold Rabs in H. destruct (Rcase_abs x); lra. Qed.

Lemma sq_nonneg : forall x, 0 <= x * x.
Proof. intro x. destruct (Rle_dec 0 x); nra. Qed.

Lemma abs_square : forall h, h * h = Rabs h * Rabs h.
Proof. intro h. rewrite <- Rabs_mult. rewrite Rabs_right; [reflexivity | apply Rle_ge, sq_nonneg]. Qed.

(** If, near t, the change in f differs from l times the step by at most a
    constant times the step squared, then l is the derivative of f at t, in
    the standard library's sense. *)
Lemma derivative_from_square_bound : forall f t l C, 0 <= C ->
  (forall h, Rabs h <= 1 -> Rabs (f (t + h) - f t - l * h) <= C * (h * h)) ->
  derivable_pt_lim f t l.
Proof.
  intros f t l C HC Hb eps Heps.
  assert (Hc : 0 < C + 1 + eps) by lra.
  assert (Hd : 0 < eps / (C + 1 + eps)) by (apply Rdiv_lt_0_compat; lra).
  exists (mkposreal _ Hd). intros h Hh0 Hh. simpl in Hh.
  assert (Ed : eps / (C + 1 + eps) * (C + 1 + eps) = eps) by (field; lra).
  assert (Hd1 : eps / (C + 1 + eps) <= 1) by nra.
  assert (HCd : C * (eps / (C + 1 + eps)) < eps) by nra.
  assert (Ha : 0 < Rabs h) by (apply Rabs_pos_lt; exact Hh0).
  assert (HCh : C * Rabs h < eps) by nra.
  assert (HX := Hb h ltac:(lra)).
  rewrite abs_square in HX.
  replace ((f (t + h) - f t) / h - l) with ((f (t + h) - f t - l * h) * / h) by (field; exact Hh0).
  rewrite Rabs_mult, Rabs_inv.
  apply (Rmult_lt_reg_r (Rabs h)); [exact Ha |].
  rewrite Rmult_assoc, Rinv_l, Rmult_1_r by lra.
  nra.
Qed.

(** ** The pieces *)

Definition pos (x : R) : R := if Rlt_le_dec 0 x then x else 0.

Lemma pos_cases : forall x, (0 < x /\ pos x = x) \/ (x <= 0 /\ pos x = 0).
Proof. intro x. unfold pos. destruct (Rlt_le_dec 0 x); [left | right]; auto. Qed.

Lemma pos_nonneg : forall x, 0 <= pos x.
Proof. intro x. destruct (pos_cases x) as [[H E] | [H E]]; rewrite E; lra. Qed.

Lemma pos_above : forall x, 0 < x -> pos x = x.
Proof. intros x H. destruct (pos_cases x) as [[_ E] | [H' _]]; [exact E | lra]. Qed.

Lemma pos_below : forall x, x <= 0 -> pos x = 0.
Proof. intros x H. destruct (pos_cases x) as [[H' _] | [_ E]]; [lra | exact E]. Qed.

Definition P2 (x : R) : R := pos x * pos x.
Definition P3 (x : R) : R := pos x * pos x * pos x.
Definition P4 (x : R) : R := pos x * pos x * pos x * pos x.

Lemma P2_nonneg : forall x, 0 <= P2 x.
Proof. intro x. unfold P2. assert (H := pos_nonneg x). nra. Qed.

Lemma P3_square_bound : forall u w, Rabs (w - u) <= 1 ->
  Rabs (P3 w - P3 u - 3 * P2 u * (w - u)) <= 3 * (Rabs u + 1) * ((w - u) * (w - u)).
Proof.
  intros u w Hd. apply abs_le_split in Hd. apply Rabs_le.
  unfold P3, P2.
  assert (D2 := sq_nonneg (w - u)).
  destruct (pos_cases u) as [[Hu Eu] | [Hu Eu]]; destruct (pos_cases w) as [[Hw Ew] | [Hw Ew]];
    rewrite Eu, Ew.
  - rewrite Rabs_right by lra.
    replace (w * w * w - u * u * u - 3 * (u * u) * (w - u))
      with ((w - u) * (w - u) * (w + 2 * u)) by ring.
    assert (0 <= w + 2 * u <= 3 * (u + 1)) by lra. nra.
  - rewrite Rabs_right by lra.
    assert (Q1 : 0 <= 3 * w * w - 3 * u * w + u * u) by nra.
    assert (Q2 : 0 <= u * (3 * w * w - 3 * u * w + u * u)) by nra.
    assert (Q3 : 0 <= 0 * 0 * 0 - u * u * u - 3 * (u * u) * (w - u)) by nra.
    nra.
  - rewrite Rabs_left1 by lra.
    assert (w <= w - u) by lra. assert (w - u <= 1) by lra.
    assert (w * w <= (w - u) * (w - u)) by nra.
    assert (w * w * w <= w * w) by nra.
    nra.
  - rewrite Rabs_left1 by lra. nra.
Qed.

Lemma P4_square_bound : forall u w, Rabs (w - u) <= 1 ->
  Rabs (P4 w - P4 u - 4 * P3 u * (w - u)) <= 6 * (Rabs u + 1) * (Rabs u + 1) * ((w - u) * (w - u)).
Proof.
  intros u w Hd. apply abs_le_split in Hd. apply Rabs_le.
  unfold P4, P3.
  assert (D2 := sq_nonneg (w - u)).
  destruct (pos_cases u) as [[Hu Eu] | [Hu Eu]]; destruct (pos_cases w) as [[Hw Ew] | [Hw Ew]];
    rewrite Eu, Ew.
  - rewrite Rabs_right by lra.
    replace (w * w * w * w - u * u * u * u - 4 * (u * u * u) * (w - u))
      with ((w - u) * (w - u) * (w * w + 2 * u * w + 3 * u * u)) by ring.
    assert (Y0 : 0 <= w * w + 2 * u * w + 3 * u * u) by nra.
    assert (Y1 : w * w + 2 * u * w + 3 * u * u <= 6 * (u + 1) * (u + 1)) by nra.
    nra.
  - rewrite Rabs_right by lra.
    assert (Q1 := sq_nonneg (u * (2 * w - u))).
    assert (Q2 : 0 <= 0 * 0 * 0 * 0 - u * u * u * u - 4 * (u * u * u) * (w - u)) by nra.
    assert (Q3 : 4 * (u * u) <= 6 * (u + 1) * (u + 1)) by nra.
    nra.
  - rewrite Rabs_left1 by lra.
    assert (w <= w - u) by lra. assert (w - u <= 1) by lra.
    assert (w * w <= (w - u) * (w - u)) by nra.
    assert (w * w <= 1) by nra.
    assert (w * w * w * w <= w * w) by nra.
    assert (1 <= 6 * (- u + 1) * (- u + 1)) by nra.
    nra.
  - rewrite Rabs_left1 by lra. nra.
Qed.

(** ** The motions *)

(** A motion of the unit mass on the dome: at every moment the place changes
    at the speed, and the speed changes at sqrt of the place.  Norton's
    r'' = sqrt r, with Coq's own square root and Coq's own derivative. *)
Definition dome_motion (r v : R -> R) : Prop :=
  forall t, derivable_pt_lim r t (v t) /\ derivable_pt_lim v t (sqrt (r t)).

(** Saying it without a square root changes nothing over the reals: for r
    zero or more, sqrt r = a exactly when a is zero or more and squares to r,
    and a number that squares to r makes r zero or more. *)
Theorem the_root_is_the_number_that_squares_to_it : forall r a,
  0 <= r -> (sqrt r = a <-> (0 <= a /\ a * a = r)).
Proof.
  intros r a Hr. split.
  - intros <-. split; [apply sqrt_pos | apply sqrt_sqrt; exact Hr].
  - intros [Ha Har]. apply sqrt_lem_1; [exact Hr | exact Ha | exact Har].
Qed.

Theorem a_square_is_never_below_zero : forall r a, a * a = r -> 0 <= r.
Proof. intros r a <-. apply sq_nonneg. Qed.

(* SAFE: place 0 is the top of the dome, so this constant is a motion. *)
Definition rest (t : R) : R := 0.
Definition rise (T t : R) : R := P4 (T - t) / 144.
Definition rise_speed (T t : R) : R := - P3 (T - t) / 36.
Definition rise_push (T t : R) : R := P2 (T - t) / 12.
Definition slide (T t : R) : R := P4 (t - T) / 144.
Definition slide_speed (T t : R) : R := P3 (t - T) / 36.
Definition slide_push (T t : R) : R := P2 (t - T) / 12.

Lemma rest_has_derivative : forall t, derivable_pt_lim rest t 0.
Proof.
  intro t. apply (derivative_from_square_bound rest t 0 0); [lra |].
  intros h _. unfold rest. replace (0 - 0 - 0 * h) with 0 by ring. rewrite Rabs_R0. lra.
Qed.

Theorem resting_is_a_motion : dome_motion rest rest.
Proof.
  intro t. split; [apply rest_has_derivative |]. unfold rest at 2. rewrite sqrt_0.
  apply rest_has_derivative.
Qed.

Lemma root_of_rise : forall T t, sqrt (rise T t) = rise_push T t.
Proof.
  intros T t. unfold rise, rise_push, P4, P2. apply sqrt_lem_1.
  - assert (H := sq_nonneg (pos (T - t) * pos (T - t))). unfold Rdiv. nra.
  - assert (H := sq_nonneg (pos (T - t))). unfold Rdiv. nra.
  - field.
Qed.

Lemma root_of_slide : forall T t, sqrt (slide T t) = slide_push T t.
Proof.
  intros T t. unfold slide, slide_push, P4, P2. apply sqrt_lem_1.
  - assert (H := sq_nonneg (pos (t - T) * pos (t - T))). unfold Rdiv. nra.
  - assert (H := sq_nonneg (pos (t - T))). unfold Rdiv. nra.
  - field.
Qed.

Lemma rise_has_derivative : forall T t, derivable_pt_lim (rise T) t (rise_speed T t).
Proof.
  intros T t.
  apply (derivative_from_square_bound _ t _ (6 * (Rabs (T - t) + 1) * (Rabs (T - t) + 1) / 144)).
  - assert (H := Rabs_pos (T - t)). unfold Rdiv. nra.
  - intros h Hh.
    assert (Hw : Rabs (T - (t + h) - (T - t)) <= 1).
    { replace (T - (t + h) - (T - t)) with (- h) by ring. rewrite Rabs_Ropp. exact Hh. }
    assert (B := P4_square_bound (T - t) (T - (t + h)) Hw).
    unfold rise, rise_speed.
    replace (P4 (T - (t + h)) / 144 - P4 (T - t) / 144 - - P3 (T - t) / 36 * h)
      with ((P4 (T - (t + h)) - P4 (T - t) - 4 * P3 (T - t) * (T - (t + h) - (T - t))) * / 144)
      by field.
    rewrite Rabs_mult, (Rabs_right (/ 144)) by lra.
    replace ((T - (t + h) - (T - t)) * (T - (t + h) - (T - t))) with (h * h) in B by ring.
    unfold Rdiv. nra.
Qed.

Lemma rise_speed_has_derivative : forall T t, derivable_pt_lim (rise_speed T) t (rise_push T t).
Proof.
  intros T t.
  apply (derivative_from_square_bound _ t _ (3 * (Rabs (T - t) + 1) / 36)).
  - assert (H := Rabs_pos (T - t)). unfold Rdiv. nra.
  - intros h Hh.
    assert (Hw : Rabs (T - (t + h) - (T - t)) <= 1).
    { replace (T - (t + h) - (T - t)) with (- h) by ring. rewrite Rabs_Ropp. exact Hh. }
    assert (B := P3_square_bound (T - t) (T - (t + h)) Hw).
    unfold rise_speed, rise_push.
    replace (- P3 (T - (t + h)) / 36 - - P3 (T - t) / 36 - P2 (T - t) / 12 * h)
      with ((P3 (T - (t + h)) - P3 (T - t) - 3 * P2 (T - t) * (T - (t + h) - (T - t))) * - / 36)
      by field.
    rewrite Rabs_mult, (Rabs_left (- / 36)) by lra.
    replace ((T - (t + h) - (T - t)) * (T - (t + h) - (T - t))) with (h * h) in B by ring.
    unfold Rdiv. nra.
Qed.

Lemma slide_has_derivative : forall T t, derivable_pt_lim (slide T) t (slide_speed T t).
Proof.
  intros T t.
  apply (derivative_from_square_bound _ t _ (6 * (Rabs (t - T) + 1) * (Rabs (t - T) + 1) / 144)).
  - assert (H := Rabs_pos (t - T)). unfold Rdiv. nra.
  - intros h Hh.
    assert (Hw : Rabs (t + h - T - (t - T)) <= 1).
    { replace (t + h - T - (t - T)) with h by ring. exact Hh. }
    assert (B := P4_square_bound (t - T) (t + h - T) Hw).
    unfold slide, slide_speed. replace (t + h - T) with (t + h - T) by ring.
    replace (P4 (t + h - T) / 144 - P4 (t - T) / 144 - P3 (t - T) / 36 * h)
      with ((P4 (t + h - T) - P4 (t - T) - 4 * P3 (t - T) * (t + h - T - (t - T))) * / 144)
      by field.
    rewrite Rabs_mult, (Rabs_right (/ 144)) by lra.
    replace ((t + h - T - (t - T)) * (t + h - T - (t - T))) with (h * h) in B by ring.
    unfold Rdiv. nra.
Qed.

Lemma slide_speed_has_derivative : forall T t, derivable_pt_lim (slide_speed T) t (slide_push T t).
Proof.
  intros T t.
  apply (derivative_from_square_bound _ t _ (3 * (Rabs (t - T) + 1) / 36)).
  - assert (H := Rabs_pos (t - T)). unfold Rdiv. nra.
  - intros h Hh.
    assert (Hw : Rabs (t + h - T - (t - T)) <= 1).
    { replace (t + h - T - (t - T)) with h by ring. exact Hh. }
    assert (B := P3_square_bound (t - T) (t + h - T) Hw).
    unfold slide_speed, slide_push.
    replace (P3 (t + h - T) / 36 - P3 (t - T) / 36 - P2 (t - T) / 12 * h)
      with ((P3 (t + h - T) - P3 (t - T) - 3 * P2 (t - T) * (t + h - T - (t - T))) * / 36)
      by field.
    rewrite Rabs_mult, (Rabs_right (/ 36)) by lra.
    replace ((t + h - T - (t - T)) * (t + h - T - (t - T))) with (h * h) in B by ring.
    unfold Rdiv. nra.
Qed.

Theorem rising_is_a_motion : forall T, dome_motion (rise T) (rise_speed T).
Proof.
  intros T t. split; [apply rise_has_derivative |].
  rewrite root_of_rise. apply rise_speed_has_derivative.
Qed.

Theorem sliding_is_a_motion : forall T, dome_motion (slide T) (slide_speed T).
Proof.
  intros T t. split; [apply slide_has_derivative |].
  rewrite root_of_slide. apply slide_speed_has_derivative.
Qed.

Theorem the_roads_are_apart_before_T : forall T t, t < T ->
  rise T t <> rest t /\ rise_speed T t <> rest t.
Proof.
  intros T t Ht. unfold rise, rise_speed, rest, P4, P3.
  rewrite (pos_above (T - t)) by lra.
  assert (H1 : 0 < T - t) by lra.
  assert (H2 : 0 < (T - t) * (T - t)) by nra.
  assert (H3 : 0 < (T - t) * (T - t) * (T - t)) by nra.
  assert (H4 : 0 < (T - t) * (T - t) * (T - t) * (T - t)) by nra.
  split; unfold Rdiv; intro E; nra.
Qed.

Theorem from_T_on_the_roads_are_one : forall T t, T <= t ->
  rise T t = rest t /\ rise_speed T t = rest t.
Proof.
  intros T t Ht. unfold rise, rise_speed, rest, P4, P3.
  rewrite (pos_below (T - t)) by lra. split; field.
Qed.

(** Two motions, each obeying r'' = sqrt r at every moment, apart at time 0
    and the same from time T on. *)
Theorem the_dome_merges : forall T, 0 < T ->
  dome_motion rest rest /\ dome_motion (rise T) (rise_speed T) /\
  (rise T 0 <> rest 0 /\ rise_speed T 0 <> rest 0) /\
  (forall t, T <= t -> rise T t = rest t /\ rise_speed T t = rest t).
Proof.
  intros T HT. split; [exact resting_is_a_motion |].
  split; [exact (rising_is_a_motion T) |].
  split; [exact (the_roads_are_apart_before_T T 0 HT) |].
  exact (from_T_on_the_roads_are_one T).
Qed.

(** Norton's reading: from one state, resting on the top, two motions. *)
Theorem the_dome_branches : forall T, 0 < T ->
  dome_motion rest rest /\ dome_motion (slide T) (slide_speed T) /\
  (forall t, t <= T -> slide T t = rest t /\ slide_speed T t = rest t) /\
  (forall t, T < t -> slide T t <> rest t /\ slide_speed T t <> rest t).
Proof.
  intros T HT. split; [exact resting_is_a_motion |].
  split; [exact (sliding_is_a_motion T) |]. split.
  - intros t Ht. unfold slide, slide_speed, rest, P4, P3.
    rewrite (pos_below (t - T)) by lra. split; field.
  - intros t Ht. unfold slide, slide_speed, rest, P4, P3.
    rewrite (pos_above (t - T)) by lra.
    assert (H1 : 0 < t - T) by lra.
    assert (H2 : 0 < (t - T) * (t - T)) by nra.
    assert (H3 : 0 < (t - T) * (t - T) * (t - T)) by nra.
    assert (H4 : 0 < (t - T) * (t - T) * (t - T) * (t - T)) by nra.
    split; unfold Rdiv; intro E; nra.
Qed.

(** However big K, and however close to the top, some place has a force more
    than K times its distance from the top. *)
Theorem the_dome_force_has_no_bound_near_the_top : forall K d, 0 < d ->
  exists x, 0 < x <= d /\ Rabs (sqrt x - sqrt 0) > K * Rabs (x - 0).
Proof.
  intros K d Hd.
  set (K1 := Rabs K + 1 + / d).
  assert (Hid : 0 < / d) by (apply Rinv_0_lt_compat; exact Hd).
  assert (HK : 0 <= Rabs K) by apply Rabs_pos.
  assert (HK1 : 1 <= K1) by (unfold K1; lra).
  assert (HKK : K <= Rabs K) by apply RRle_abs.
  exists (/ (4 * K1 * K1)).
  assert (Hx : 0 < / (4 * K1 * K1)) by (apply Rinv_0_lt_compat; nra).
  assert (Hs : sqrt (/ (4 * K1 * K1)) = / (2 * K1)).
  { apply sqrt_lem_1; [lra | left; apply Rinv_0_lt_compat; lra | field; lra]. }
  split; [split; [exact Hx |] |].
  - (* 1 / (4 K1^2) <= 1 / K1 <= d *)
    assert (E1 : / (4 * K1 * K1) * (4 * K1 * K1) = 1) by (field; lra).
    assert (E2 : / d * d = 1) by (field; lra).
    assert (H1 : / d <= K1) by (unfold K1; lra).
    assert (H2 : / d <= 4 * K1 * K1) by nra.
    assert (H3 : / (4 * K1 * K1) * (4 * K1 * K1) <= d * (4 * K1 * K1)) by nra.
    apply (Rmult_le_reg_r (4 * K1 * K1)); [nra | exact H3].
  - rewrite sqrt_0, !Rminus_0_r, Hs.
    rewrite (Rabs_right (/ (2 * K1))) by (left; apply Rinv_0_lt_compat; lra).
    rewrite (Rabs_right (/ (4 * K1 * K1))) by lra.
    assert (E1 : / (4 * K1 * K1) * (4 * K1 * K1) = 1) by (field; lra).
    assert (E3 : / (2 * K1) * (2 * K1) = 1) by (field; lra).
    assert (E4 : / (2 * K1) = 2 * K1 * / (4 * K1 * K1)) by (field; lra).
    rewrite E4.
    assert (HKl : K < 2 * K1) by (unfold K1; lra).
    apply Rlt_gt. apply Rmult_lt_compat_r; [exact Hx | exact HKl].
Qed.

(** * Part two: with a Lipschitz bound, nothing is ever forgotten *)

(** ** Adding up finitely many numbers *)

Fixpoint total (n : nat) (f : nat -> R) : R :=
  match n with O => 0 | S k => total k f + f k end.

Lemma total_ext : forall n f g, (forall i, (i < n)%nat -> f i = g i) -> total n f = total n g.
Proof.
  induction n as [| n IH]; intros f g H; simpl; [reflexivity |].
  rewrite (IH f g) by (intros; apply H; lia). rewrite (H n) by lia. reflexivity.
Qed.

Lemma total_nonneg : forall n f, (forall i, (i < n)%nat -> 0 <= f i) -> 0 <= total n f.
Proof.
  induction n as [| n IH]; intros f H; simpl; [lra |].
  assert (0 <= total n f) by (apply IH; intros; apply H; lia).
  assert (0 <= f n) by (apply H; lia). lra.
Qed.

Lemma total_le : forall n f g, (forall i, (i < n)%nat -> f i <= g i) -> total n f <= total n g.
Proof.
  induction n as [| n IH]; intros f g H; simpl; [lra |].
  assert (total n f <= total n g) by (apply IH; intros; apply H; lia).
  assert (f n <= g n) by (apply H; lia). lra.
Qed.

Lemma total_const : forall n c, total n (fun _ => c) = INR n * c.
Proof.
  induction n as [| n IH]; intro c; simpl total; [simpl; ring |].
  rewrite IH, S_INR. ring.
Qed.

Lemma total_plus : forall n f g, total n (fun i => f i + g i) = total n f + total n g.
Proof. induction n as [| n IH]; intros f g; simpl; [ring | rewrite IH; ring]. Qed.

Lemma total_split : forall n m f, total (n + m) f = total n f + total m (fun i => f (n + i)%nat).
Proof.
  intros n m f. induction m as [| m IH]; simpl.
  - rewrite Nat.add_0_r. ring.
  - rewrite Nat.add_succ_r. simpl. rewrite IH. ring.
Qed.

Lemma term_le_total : forall n f i, (forall j, (j < n)%nat -> 0 <= f j) -> (i < n)%nat ->
  f i <= total n f.
Proof.
  induction n as [| n IH]; intros f i H Hi; [lia |]. simpl.
  assert (0 <= total n f) by (apply total_nonneg; intros; apply H; lia).
  destruct (Nat.eq_dec i n) as [-> | Ne]; [lra |].
  assert (f i <= total n f) by (apply IH; [intros; apply H; lia | lia]).
  assert (0 <= f n) by (apply H; lia). lra.
Qed.

Lemma total_zero_terms : forall n f, (forall i, (i < n)%nat -> 0 <= f i) -> total n f <= 0 ->
  forall i, (i < n)%nat -> f i = 0.
Proof.
  intros n f H Hz i Hi.
  assert (f i <= total n f) by (apply term_le_total; assumption).
  assert (0 <= f i) by (apply H; exact Hi). lra.
Qed.

Lemma total_continuous : forall n (g : R -> nat -> R) c,
  (forall i, (i < n)%nat -> continuity_pt (fun t => g t i) c) ->
  continuity_pt (fun t => total n (g t)) c.
Proof.
  induction n as [| n IH]; intros g c H; simpl.
  - apply continuity_pt_const. intros x y. reflexivity.
  - apply (continuity_pt_plus (fun t => total n (g t)) (fun t => g t n)).
    + apply IH. intros i Hi. apply H. lia.
    + apply H. lia.
Qed.

(** ** The gap between two motions can't open *)

(** The core, on one stretch of time [a, b].  e t i is the i-th coordinate
    of the gap between two motions at time t, and k t i its rate of change.
    If on the stretch the rates, added up, are at most L times the gap,
    added up, and the gap is zero at a, it is zero on the whole stretch. *)
Section Core.
  Variable n : nat.
  Variables e k : R -> nat -> R.
  Variables L a b : R.
  Hypothesis L_nonneg : 0 <= L.
  Hypothesis e_deriv : forall i t, (i < n)%nat -> a <= t <= b ->
    derivable_pt_lim (fun s => e s i) t (k t i).
  Hypothesis k_bound : forall t, a <= t <= b ->
    total n (fun i => Rabs (k t i)) <= L * total n (fun i => Rabs (e t i)).

  (** A stretch this short is short enough. *)
  Definition stretch : R := / (2 * (INR n * L + 1)).

  Lemma stretch_pos : 0 < stretch.
  Proof.
    unfold stretch. assert (0 <= INR n) by apply pos_INR.
    apply Rinv_0_lt_compat. nra.
  Qed.

  Lemma stretch_small : INR n * L * stretch <= / 2.
  Proof.
    assert (Hn : 0 <= INR n) by apply pos_INR.
    assert (HnL : 0 <= INR n * L) by nra.
    assert (E : stretch * (2 * (INR n * L + 1)) = 1) by (unfold stretch; field; lra).
    assert (Hs := stretch_pos).
    nra.
  Qed.

  Lemma gap_continuous : forall c, a <= c <= b ->
    continuity_pt (fun t => total n (fun i => Rabs (e t i))) c.
  Proof.
    intros c Hc. apply (total_continuous n (fun t i => Rabs (e t i)) c).
    intros i Hi.
    apply (continuity_pt_comp (fun t => e t i) Rabs).
    - apply derivable_continuous_pt. exists (k c i). apply e_deriv; assumption.
    - apply Rcontinuity_abs.
  Qed.

  (** On a short stretch [c, d] that starts with no gap: the biggest gap is
      at most half of itself, so it's zero. *)
  Lemma short_stretch : forall c d, a <= c -> c <= d -> d <= b -> d - c <= stretch ->
    (forall i, (i < n)%nat -> e c i = 0) ->
    forall t, c <= t <= d -> forall i, (i < n)%nat -> e t i = 0.
  Proof.
    intros c d Hac Hcd Hdb Hh Hc0.
    destruct (continuity_ab_maj (fun t => total n (fun i => Rabs (e t i))) c d Hcd) as [s [Hmax Hs]].
    { intros z Hz. apply gap_continuous. lra. }
    set (M := total n (fun i => Rabs (e s i))) in *.
    assert (HM0 : 0 <= M) by (apply total_nonneg; intros; apply Rabs_pos).
    assert (Hsp := stretch_pos).
    assert (Hterm : forall i, (i < n)%nat -> Rabs (e s i) <= L * M * stretch).
    { intros i Hi. destruct (Req_dec s c) as [Esc | Nsc].
      - rewrite Esc, (Hc0 i Hi), Rabs_R0.
        apply Rmult_le_pos; [apply Rmult_le_pos; assumption | lra].
      - assert (Hlt : c < s) by lra.
        destruct (MVT_cor2 (fun z => e z i) (fun z => k z i) c s Hlt) as [xi [Exi Hxi]].
        { intros z Hz. apply e_deriv; [exact Hi | lra]. }
        rewrite (Hc0 i Hi) in Exi.
        assert (Hk1 : Rabs (k xi i) <= total n (fun j => Rabs (k xi j))).
        { apply (term_le_total n (fun j => Rabs (k xi j))); [intros; apply Rabs_pos | exact Hi]. }
        assert (Hk2 := k_bound xi ltac:(lra)).
        assert (Hk3 : total n (fun j => Rabs (e xi j)) <= M) by (apply Hmax; lra).
        assert (Hk4 : Rabs (k xi i) <= L * M) by nra.
        replace (e s i) with (k xi i * (s - c)) by lra.
        rewrite Rabs_mult, (Rabs_right (s - c)) by lra.
        assert (0 <= Rabs (k xi i)) by apply Rabs_pos.
        nra. }
    assert (HM : M <= INR n * L * M * stretch).
    { apply Rle_trans with (total n (fun _ => L * M * stretch)).
      - apply total_le. exact Hterm.
      - rewrite total_const. right; ring. }
    assert (HMz : M <= 0) by (assert (Hs' := stretch_small); nra).
    intros t Ht i Hi.
    assert (Hz : total n (fun j => Rabs (e t j)) <= 0).
    { apply Rle_trans with M; [apply Hmax; exact Ht | exact HMz]. }
    assert (Ez := total_zero_terms n (fun j => Rabs (e t j)) ltac:(intros; apply Rabs_pos) Hz i Hi).
    destruct (Req_dec (e t i) 0) as [E | N]; [exact E |].
    exfalso. apply (Rabs_no_R0 _ N). exact Ez.
  Qed.

  (** Short stretch after short stretch, from a to b. *)
  Lemma forward : (forall i, (i < n)%nat -> e a i = 0) ->
    forall t, a <= t <= b -> forall i, (i < n)%nat -> e t i = 0.
  Proof.
    intros Ha.
    assert (Hsp := stretch_pos).
    assert (Hstep : forall m : nat, forall t, a <= t <= b -> t <= a + INR m * stretch ->
              forall i, (i < n)%nat -> e t i = 0).
    { induction m as [| m IH]; intros t Ht Htm i Hi.
      - simpl in Htm. replace t with a by lra. apply Ha; exact Hi.
      - destruct (Rle_dec t (a + INR m * stretch)) as [Hle | Hgt].
        + apply IH; assumption.
        + assert (Hpos : 0 <= INR m * stretch) by (apply Rmult_le_pos; [apply pos_INR | lra]).
          rewrite S_INR in Htm.
          apply (short_stretch (a + INR m * stretch) t); try lra; try exact Hi.
          intros j Hj. apply IH; [lra | lra | exact Hj]. }
    intros t Ht i Hi.
    destruct (INR_archimed stretch (t - a) Hsp) as [m Hm].
    apply (Hstep m); [exact Ht | lra | exact Hi].
  Qed.
End Core.

(** Running time backward: the derivative of z |-> f (- z). *)
Lemma derivative_backward : forall f s l, derivable_pt_lim f (- s) l ->
  derivable_pt_lim (fun z => f (- z)) s (- l).
Proof.
  intros f s l H.
  assert (Hneg : derivable_pt_lim (fun z => - z) s (-1)).
  { apply (derivable_pt_lim_opp id s 1). apply derivable_pt_lim_id. }
  replace (- l) with (l * -1) by ring.
  apply (derivable_pt_lim_comp (fun z => - z) f s (-1) l Hneg H).
Qed.

(** The same, from the end of the stretch back to its start. *)
Lemma backward : forall n e k L a b, 0 <= L ->
  (forall i t, (i < n)%nat -> a <= t <= b -> derivable_pt_lim (fun s => e s i) t (k t i)) ->
  (forall t, a <= t <= b -> total n (fun i => Rabs (k t i)) <= L * total n (fun i => Rabs (e t i))) ->
  (forall i, (i < n)%nat -> e b i = 0) ->
  forall t, a <= t <= b -> forall i, (i < n)%nat -> e t i = 0.
Proof.
  intros n e k L a b HL Hd Hk Hb t Ht i Hi.
  assert (H := forward n (fun s j => e (- s) j) (fun s j => - k (- s) j) L (- b) (- a) HL).
  replace t with (- - t) by ring.
  apply H; [| | | lra | exact Hi].
  - intros j s Hj Hs. apply (derivative_backward (fun z => e z j) s (k (- s) j)).
    apply Hd; [exact Hj | lra].
  - intros s Hs. rewrite (total_ext n (fun j => Rabs (- k (- s) j)) (fun j => Rabs (k (- s) j)))
      by (intros; apply Rabs_Ropp).
    apply Hk. lra.
  - intros j Hj. replace (- - b) with b by ring. apply Hb; exact Hj.
Qed.

(** ** Closed wherever it can be kept closed for a while, so closed for good *)

Lemma derivable_continuous : forall f t l, derivable_pt_lim f t l -> continuity_pt f t.
Proof. intros f t l H. apply derivable_continuous_pt. exists l. exact H. Qed.

(** From t0 on.  Over a stretch of time (al, be), say that wherever the gap
    is closed, the rates for a while around there are at most some multiple
    of the gap.  Then a gap closed at t0 stays closed after t0.  Take the
    last moment m up to which it has stayed closed.  It is closed at m too,
    because the gap moves continuously.  Around m the rates are bounded by
    the gap, so the core keeps it closed a little past m, and m wasn't the
    last moment after all. *)
Lemma gap_stays_closed_after : forall n e k al be t0,
  al < t0 < be ->
  (forall i t, (i < n)%nat -> al < t < be -> derivable_pt_lim (fun s => e s i) t (k t i)) ->
  (forall s, al < s < be -> (forall i, (i < n)%nat -> e s i = 0) ->
     exists d, 0 < d /\ exists L, 0 <= L /\ forall tau, s - d <= tau <= s + d ->
       total n (fun i => Rabs (k tau i)) <= L * total n (fun i => Rabs (e tau i))) ->
  (forall i, (i < n)%nat -> e t0 i = 0) ->
  forall t, t0 <= t < be -> forall i, (i < n)%nat -> e t i = 0.
Proof.
  intros n e k al be t0 Ht0 Hd Hloc H0 t Ht.
  set (E := fun s => t0 <= s <= t /\
              forall tau, t0 <= tau <= s -> forall i, (i < n)%nat -> e tau i = 0).
  assert (E0 : E t0).
  { split; [lra |]. intros tau Htau i Hi. replace tau with t0 by lra. apply H0. exact Hi. }
  assert (Hbound : bound E) by (exists t; intros s [Hs _]; lra).
  destruct (completeness E Hbound (ex_intro _ t0 E0)) as [m [Hub Hlub]].
  assert (Hm0 : t0 <= m) by (apply Hub; exact E0).
  assert (Hmt : m <= t) by (apply Hlub; intros s [Hs _]; lra).
  (* closed before m *)
  assert (Hbelow : forall tau, t0 <= tau < m -> forall i, (i < n)%nat -> e tau i = 0).
  { intros tau Htau i Hi.
    destruct (Req_dec (e tau i) 0) as [Z | Ne]; [exact Z | exfalso].
    assert (Hup : is_upper_bound E tau).
    { intros s [Hs Hz]. destruct (Rle_dec s tau) as [Hle | Hgt]; [exact Hle |].
      exfalso. apply Ne. apply Hz; [lra | exact Hi]. }
    assert (m <= tau) by (apply Hlub; exact Hup). lra. }
  (* closed at m *)
  assert (Hat : forall i, (i < n)%nat -> e m i = 0).
  { intros i Hi. destruct (Req_dec m t0) as [Em | Nm]; [rewrite Em; apply H0; exact Hi |].
    destruct (Req_dec (e m i) 0) as [Z | Ne]; [exact Z | exfalso].
    assert (Hc : continuity_pt (fun s => e s i) m).
    { apply (derivable_continuous _ m (k m i)). apply Hd; [exact Hi | lra]. }
    destruct (Hc (Rabs (e m i)) (Rabs_pos_lt _ Ne)) as [alp [Halp Hcl]].
    set (tau := Rmax t0 (m - alp / 2)).
    assert (T1 : tau < m) by (unfold tau; apply Rmax_lub_lt; lra).
    assert (T2 : t0 <= tau) by (unfold tau; apply Rmax_l).
    assert (T3 : m - alp / 2 <= tau) by (unfold tau; apply Rmax_r).
    assert (Hz := Hbelow tau ltac:(lra) i Hi).
    assert (Hd' := Hcl tau). simpl in Hd'. unfold R_dist in Hd'.
    rewrite Hz in Hd'. replace (0 - e m i) with (- e m i) in Hd' by ring. rewrite Rabs_Ropp in Hd'.
    assert (Habs : Rabs (tau - m) < alp) by (rewrite Rabs_left by lra; lra).
    assert (Rabs (e m i) < Rabs (e m i)).
    { apply Hd'. split; [split; [exact I | intro Q; lra] | exact Habs]. }
    lra. }
  destruct (Req_dec m t) as [Emt | Nmt].
  - intros i Hi. rewrite <- Emt. apply Hat. exact Hi.
  - exfalso.
    destruct (Hloc m ltac:(lra) Hat) as [d [Hd0 [L [HL Hb]]]].
    set (b' := Rmin (m + d) t).
    assert (B1 : m < b') by (unfold b'; apply Rmin_glb_lt; lra).
    assert (B2 : b' <= t) by (unfold b'; apply Rmin_r).
    assert (B3 : b' <= m + d) by (unfold b'; apply Rmin_l).
    assert (Eb : E b').
    { split; [lra |]. intros tau Htau i Hi.
      destruct (Rlt_le_dec tau m) as [Hl | Hr].
      - apply Hbelow; [lra | exact Hi].
      - apply (forward n e k L m b' HL); try lra; try exact Hi; try exact Hat.
        + intros j z Hj Hz. apply Hd; [exact Hj | lra].
        + intros z Hz. apply Hb. lra. }
    assert (b' <= m) by (apply Hub; exact Eb). lra.
Qed.

(** Before t0 too, by running time backward. *)
Theorem gap_stays_closed : forall n e k al be t0,
  al < t0 < be ->
  (forall i t, (i < n)%nat -> al < t < be -> derivable_pt_lim (fun s => e s i) t (k t i)) ->
  (forall s, al < s < be -> (forall i, (i < n)%nat -> e s i = 0) ->
     exists d, 0 < d /\ exists L, 0 <= L /\ forall tau, s - d <= tau <= s + d ->
       total n (fun i => Rabs (k tau i)) <= L * total n (fun i => Rabs (e tau i))) ->
  (forall i, (i < n)%nat -> e t0 i = 0) ->
  forall t i, al < t < be -> (i < n)%nat -> e t i = 0.
Proof.
  intros n e k al be t0 Ht0 Hd Hloc H0 t i Ht Hi.
  destruct (Rle_dec t0 t) as [Hle | Hgt].
  - apply (gap_stays_closed_after n e k al be t0); try assumption; lra.
  - replace t with (- - t) by ring.
    apply (gap_stays_closed_after n (fun s j => e (- s) j) (fun s j => - k (- s) j) (- be) (- al) (- t0));
      try lra; try exact Hi.
    + intros j s Hj Hs. apply (derivative_backward (fun z => e z j) s (k (- s) j)).
      apply Hd; [exact Hj | lra].
    + intros s Hs Hz. destruct (Hloc (- s) ltac:(lra) Hz) as [d [Hd0 [L [HL Hb]]]].
      exists d. split; [exact Hd0 |]. exists L. split; [exact HL |].
      intros tau Htau.
      rewrite (total_ext n (fun j => Rabs (- k (- tau) j)) (fun j => Rabs (k (- tau) j)))
        by (intros; apply Rabs_Ropp).
      apply Hb. lra.
    + intros j Hj. rewrite Ropp_involutive. apply H0. exact Hj.
Qed.

(** ** Newton's law, any number of coordinates *)

(** A motion over a stretch of time (al, be): x t i is coordinate i of the
    places at time t, v t i its speed, and F t p u i the push (force over
    mass) along coordinate i at time t, when the places are p and the speeds
    u.  At every moment of the stretch each place changes at its speed and
    each speed at its push. *)
Definition newton_on (n : nat) (F : R -> (nat -> R) -> (nat -> R) -> nat -> R)
    (al be : R) (x v : R -> nat -> R) : Prop :=
  forall i t, (i < n)%nat -> al < t < be ->
    derivable_pt_lim (fun s => x s i) t (v t i) /\
    derivable_pt_lim (fun s => v s i) t (F t (x t) (v t) i).

(** A motion for all time. *)
Definition newton (n : nat) (F : R -> (nat -> R) -> (nat -> R) -> nat -> R)
    (x v : R -> nat -> R) : Prop :=
  forall i t, (i < n)%nat ->
    derivable_pt_lim (fun s => x s i) t (v t i) /\
    derivable_pt_lim (fun s => v s i) t (F t (x t) (v t) i).

Lemma newton_is_newton_on : forall n F x v al be, newton n F x v -> newton_on n F al be x v.
Proof. intros n F x v al be H i t Hi _. apply H. exact Hi. Qed.

(** The Lipschitz bound near one state (t, p, u): within some distance r of
    it, in the time and in every place and speed, the pushes at two states
    differ, added up over the coordinates, by at most L times their places'
    and speeds' differences, added up. *)
Definition lipschitz_near (n : nat) (F : R -> (nat -> R) -> (nat -> R) -> nat -> R)
    (t : R) (p u : nat -> R) : Prop :=
  exists r, 0 < r /\ exists L, 0 <= L /\
    forall t' p' u' q' w', Rabs (t' - t) <= r ->
      (forall i, (i < n)%nat -> Rabs (p' i - p i) <= r /\ Rabs (u' i - u i) <= r /\
                               Rabs (q' i - p i) <= r /\ Rabs (w' i - u i) <= r) ->
      total n (fun i => Rabs (F t' p' u' i - F t' q' w' i))
        <= L * (total n (fun i => Rabs (p' i - q' i)) + total n (fun i => Rabs (u' i - w' i))).

(** The Lipschitz bound on bounded sets: for every bound B one L serves at
    all times, places and speeds within B. *)
Definition lipschitz_on_bounded_sets (n : nat) (F : R -> (nat -> R) -> (nat -> R) -> nat -> R) : Prop :=
  forall B, exists L, 0 <= L /\ forall t p u q w, Rabs t <= B ->
    (forall i, (i < n)%nat -> Rabs (p i) <= B /\ Rabs (u i) <= B /\ Rabs (q i) <= B /\ Rabs (w i) <= B) ->
    total n (fun i => Rabs (F t p u i - F t q w i))
      <= L * (total n (fun i => Rabs (p i - q i)) + total n (fun i => Rabs (u i - w i))).

(** The Lipschitz bound with one L everywhere. *)
Definition lipschitz (n : nat) (F : R -> (nat -> R) -> (nat -> R) -> nat -> R) (L : R) : Prop :=
  forall t p u q w,
    total n (fun i => Rabs (F t p u i - F t q w i))
      <= L * (total n (fun i => Rabs (p i - q i)) + total n (fun i => Rabs (u i - w i))).

Lemma lipschitz_is_lipschitz_on_bounded_sets : forall n F L,
  lipschitz n F L -> lipschitz_on_bounded_sets n F.
Proof.
  intros n F L H B. exists (Rabs L). split; [apply Rabs_pos |].
  intros t p u q w _ _.
  apply Rle_trans with (L * (total n (fun i => Rabs (p i - q i)) + total n (fun i => Rabs (u i - w i)))).
  - apply H.
  - apply Rmult_le_compat_r; [| apply RRle_abs].
    assert (0 <= total n (fun i => Rabs (p i - q i))) by (apply total_nonneg; intros; apply Rabs_pos).
    assert (0 <= total n (fun i => Rabs (u i - w i))) by (apply total_nonneg; intros; apply Rabs_pos).
    lra.
Qed.

Lemma near_the_coordinate : forall a b r, Rabs (a - b) <= r -> Rabs a <= Rabs b + r.
Proof.
  intros a b r H. assert (Ht := Rabs_triang b (a - b)).
  replace (b + (a - b)) with a in Ht by ring. lra.
Qed.

Lemma bounded_sets_give_lipschitz_near : forall n F,
  lipschitz_on_bounded_sets n F -> forall t p u, lipschitz_near n F t p u.
Proof.
  intros n F HF t p u.
  set (B := Rabs t + 1 + total n (fun i => Rabs (p i)) + total n (fun i => Rabs (u i))).
  assert (Sp : 0 <= total n (fun i => Rabs (p i))) by (apply total_nonneg; intros; apply Rabs_pos).
  assert (Su : 0 <= total n (fun i => Rabs (u i))) by (apply total_nonneg; intros; apply Rabs_pos).
  destruct (HF B) as [L [HL HLb]].
  exists 1. split; [lra |]. exists L. split; [exact HL |].
  intros t' p' u' q' w' Ht' Hc. apply HLb.
  - assert (H := near_the_coordinate t' t 1 Ht'). unfold B. lra.
  - intros i Hi. destruct (Hc i Hi) as [A1 [A2 [A3 A4]]].
    assert (Pi : Rabs (p i) <= total n (fun j => Rabs (p j)))
      by (apply (term_le_total n (fun j => Rabs (p j))); [intros; apply Rabs_pos | exact Hi]).
    assert (Ui : Rabs (u i) <= total n (fun j => Rabs (u j)))
      by (apply (term_le_total n (fun j => Rabs (u j))); [intros; apply Rabs_pos | exact Hi]).
    assert (G1 := near_the_coordinate _ _ _ A1). assert (G2 := near_the_coordinate _ _ _ A2).
    assert (G3 := near_the_coordinate _ _ _ A3). assert (G4 := near_the_coordinate _ _ _ A4).
    assert (Rabs t >= 0) by (apply Rle_ge, Rabs_pos).
    unfold B. repeat split; lra.
Qed.

Definition pick (j n : nat) (A B : nat -> R) : R := if (j <? n)%nat then A j else B (j - n)%nat.

Lemma pick_low : forall j n A B, (j < n)%nat -> pick j n A B = A j.
Proof. intros j n A B H. unfold pick. destruct (Nat.ltb_spec j n); [reflexivity | lia]. Qed.

Lemma pick_high : forall i n A B, pick (n + i) n A B = B i.
Proof.
  intros i n A B. unfold pick. destruct (Nat.ltb_spec (n + i) n); [lia |].
  f_equal. lia.
Qed.

Lemma total_pick : forall n (A B : nat -> R),
  total (n + n) (fun j => pick j n A B) = total n A + total n B.
Proof.
  intros n A B. rewrite total_split. f_equal.
  - apply total_ext. intros i Hi. apply pick_low. exact Hi.
  - apply total_ext. intros i Hi. apply pick_high.
Qed.

Lemma continuous_small : forall f s r, continuity_pt f s -> f s = 0 -> 0 < r ->
  exists d, 0 < d /\ forall tau, Rabs (tau - s) <= d -> Rabs (f tau) < r.
Proof.
  intros f s r Hc Hs Hr.
  destruct (Hc r Hr) as [alp [Halp H]].
  exists (alp / 2). split; [lra |].
  intros tau Ht. destruct (Req_dec tau s) as [-> | Ne].
  - rewrite Hs, Rabs_R0. exact Hr.
  - assert (Hd := H tau). simpl in Hd. unfold R_dist in Hd. rewrite Hs, Rminus_0_r in Hd.
    apply Hd. split; [split; [exact I | intro Q; apply Ne; symmetry; exact Q] | lra].
Qed.

Lemma continuity_abs_shift : forall f c s, continuity_pt f s ->
  continuity_pt (fun t => Rabs (f t - c)) s.
Proof.
  intros f c s Hf.
  apply (continuity_pt_comp (fun t => f t - c) Rabs).
  - apply (continuity_pt_minus f (fun _ => c)); [exact Hf | apply continuity_pt_const; intros x y; reflexivity].
  - apply Rcontinuity_abs.
Qed.

Lemma cont_plus : forall f g s, continuity_pt f s -> continuity_pt g s ->
  continuity_pt (fun t => f t + g t) s.
Proof. intros f g s Hf Hg. exact (continuity_pt_plus f g s Hf Hg). Qed.

(** The theorem.  Two motions over a stretch of time agree in every place
    and every speed at one moment of it.  The force has a Lipschitz bound
    near each state the first motion passes through.  Then they agree at
    every moment of the stretch, before and after. *)
Theorem newton_never_forgets_locally : forall n F al be x1 v1 x2 v2 t0,
  al < t0 < be -> newton_on n F al be x1 v1 -> newton_on n F al be x2 v2 ->
  (forall t, al < t < be -> lipschitz_near n F t (x1 t) (v1 t)) ->
  (forall i, (i < n)%nat -> x1 t0 i = x2 t0 i /\ v1 t0 i = v2 t0 i) ->
  forall t i, al < t < be -> (i < n)%nat -> x1 t i = x2 t i /\ v1 t i = v2 t i.
Proof.
  intros n F al be x1 v1 x2 v2 t0 Ht0 H1 H2 HF H0.
  set (e := fun s j => pick j n (fun i => x1 s i - x2 s i) (fun i => v1 s i - v2 s i)).
  set (k := fun s j => pick j n (fun i => v1 s i - v2 s i)
                                (fun i => F s (x1 s) (v1 s) i - F s (x2 s) (v2 s) i)).
  assert (Hzero : forall t j, al < t < be -> (j < n + n)%nat -> e t j = 0).
  { intros t j Ht Hj. apply (gap_stays_closed (n + n) e k al be t0 Ht0); try assumption.
    - (* the gap changes at its rate *)
      intros j' t' Hj' Ht'. unfold e, k, pick. destruct (Nat.ltb_spec j' n) as [Hjn | Hjn].
      + apply (derivable_pt_lim_minus (fun s => x1 s j') (fun s => x2 s j'));
          [apply (H1 j' t' Hjn Ht') | apply (H2 j' t' Hjn Ht')].
      + assert (Hjn' : (j' - n < n)%nat) by lia.
        apply (derivable_pt_lim_minus (fun s => v1 s (j' - n)%nat) (fun s => v2 s (j' - n)%nat));
          [apply (H1 _ t' Hjn' Ht') | apply (H2 _ t' Hjn' Ht')].
    - (* where the gap is closed, the rates nearby are bounded by the gap *)
      intros s Hs Hz.
      assert (Hagree : forall i, (i < n)%nat -> x1 s i = x2 s i /\ v1 s i = v2 s i).
      { intros i Hi. split.
        - assert (E := Hz i ltac:(lia)). unfold e in E. rewrite pick_low in E by exact Hi. lra.
        - assert (E := Hz (n + i)%nat ltac:(lia)). unfold e in E. rewrite pick_high in E. lra. }
      destruct (HF s Hs) as [r [Hr [L [HL HLb]]]].
      set (phi := fun tau => total n (fun i => Rabs (x1 tau i - x1 s i))
                           + total n (fun i => Rabs (v1 tau i - v1 s i))
                           + total n (fun i => Rabs (x2 tau i - x1 s i))
                           + total n (fun i => Rabs (v2 tau i - v1 s i))).
      assert (Hphi : continuity_pt phi s).
      { unfold phi. repeat apply cont_plus.
        - apply (total_continuous n (fun tau i => Rabs (x1 tau i - x1 s i))). intros i Hi.
          apply (continuity_abs_shift (fun tau => x1 tau i)).
          apply (derivable_continuous _ s (v1 s i)). apply (H1 i s Hi Hs).
        - apply (total_continuous n (fun tau i => Rabs (v1 tau i - v1 s i))). intros i Hi.
          apply (continuity_abs_shift (fun tau => v1 tau i)).
          apply (derivable_continuous _ s (F s (x1 s) (v1 s) i)). apply (H1 i s Hi Hs).
        - apply (total_continuous n (fun tau i => Rabs (x2 tau i - x1 s i))). intros i Hi.
          apply (continuity_abs_shift (fun tau => x2 tau i)).
          apply (derivable_continuous _ s (v2 s i)). apply (H2 i s Hi Hs).
        - apply (total_continuous n (fun tau i => Rabs (v2 tau i - v1 s i))). intros i Hi.
          apply (continuity_abs_shift (fun tau => v2 tau i)).
          apply (derivable_continuous _ s (F s (x2 s) (v2 s) i)). apply (H2 i s Hi Hs). }
      assert (Hphi0 : phi s = 0).
      { unfold phi.
        rewrite (total_ext n (fun i => Rabs (x1 s i - x1 s i)) (fun _ => 0))
          by (intros; rewrite Rminus_diag_eq, Rabs_R0; reflexivity).
        rewrite (total_ext n (fun i => Rabs (v1 s i - v1 s i)) (fun _ => 0))
          by (intros; rewrite Rminus_diag_eq, Rabs_R0; reflexivity).
        rewrite (total_ext n (fun i => Rabs (x2 s i - x1 s i)) (fun _ => 0))
          by (intros i Hi; destruct (Hagree i Hi) as [A _]; rewrite A, Rminus_diag_eq, Rabs_R0; reflexivity).
        rewrite (total_ext n (fun i => Rabs (v2 s i - v1 s i)) (fun _ => 0))
          by (intros i Hi; destruct (Hagree i Hi) as [_ A]; rewrite A, Rminus_diag_eq, Rabs_R0; reflexivity).
        rewrite total_const. ring. }
      destruct (continuous_small phi s r Hphi Hphi0 Hr) as [d0 [Hd0 Hsmall]].
      exists (Rmin d0 r). split; [apply Rmin_glb_lt; lra |].
      exists (L + 1). split; [lra |].
      intros tau Htau.
      assert (M1 := Rmin_l d0 r). assert (M2 := Rmin_r d0 r).
      assert (Htd : Rabs (tau - s) <= d0) by (apply Rabs_le; lra).
      assert (Htr : Rabs (tau - s) <= r) by (apply Rabs_le; lra).
      assert (Hp := Hsmall tau Htd).
      assert (Hcomp : forall i, (i < n)%nat ->
                Rabs (x1 tau i - x1 s i) <= r /\ Rabs (v1 tau i - v1 s i) <= r /\
                Rabs (x2 tau i - x1 s i) <= r /\ Rabs (v2 tau i - v1 s i) <= r).
      { intros i Hi.
        assert (A1 : Rabs (x1 tau i - x1 s i) <= total n (fun j => Rabs (x1 tau j - x1 s j)))
          by (apply (term_le_total n (fun j => Rabs (x1 tau j - x1 s j))); [intros; apply Rabs_pos | exact Hi]).
        assert (A2 : Rabs (v1 tau i - v1 s i) <= total n (fun j => Rabs (v1 tau j - v1 s j)))
          by (apply (term_le_total n (fun j => Rabs (v1 tau j - v1 s j))); [intros; apply Rabs_pos | exact Hi]).
        assert (A3 : Rabs (x2 tau i - x1 s i) <= total n (fun j => Rabs (x2 tau j - x1 s j)))
          by (apply (term_le_total n (fun j => Rabs (x2 tau j - x1 s j))); [intros; apply Rabs_pos | exact Hi]).
        assert (A4 : Rabs (v2 tau i - v1 s i) <= total n (fun j => Rabs (v2 tau j - v1 s j)))
          by (apply (term_le_total n (fun j => Rabs (v2 tau j - v1 s j))); [intros; apply Rabs_pos | exact Hi]).
        assert (S1 : 0 <= total n (fun j => Rabs (x1 tau j - x1 s j))) by (apply total_nonneg; intros; apply Rabs_pos).
        assert (S2 : 0 <= total n (fun j => Rabs (v1 tau j - v1 s j))) by (apply total_nonneg; intros; apply Rabs_pos).
        assert (S3 : 0 <= total n (fun j => Rabs (x2 tau j - x1 s j))) by (apply total_nonneg; intros; apply Rabs_pos).
        assert (S4 : 0 <= total n (fun j => Rabs (v2 tau j - v1 s j))) by (apply total_nonneg; intros; apply Rabs_pos).
        assert (Hphi_le : phi tau <= Rabs (phi tau)) by apply RRle_abs.
        unfold phi in Hphi_le, Hp. repeat split; lra. }
      specialize (HLb tau (x1 tau) (v1 tau) (x2 tau) (v2 tau) Htr Hcomp).
      unfold e, k.
      rewrite (total_ext (n + n) (fun j => Rabs (pick j n _ _))
                 (fun j => pick j n (fun i => Rabs (v1 tau i - v2 tau i))
                                    (fun i => Rabs (F tau (x1 tau) (v1 tau) i - F tau (x2 tau) (v2 tau) i))))
        by (intros j' _; unfold pick; destruct (j' <? n)%nat; reflexivity).
      rewrite (total_ext (n + n) (fun j => Rabs (pick j n _ _))
                 (fun j => pick j n (fun i => Rabs (x1 tau i - x2 tau i))
                                    (fun i => Rabs (v1 tau i - v2 tau i))))
        by (intros j' _; unfold pick; destruct (j' <? n)%nat; reflexivity).
      rewrite !total_pick.
      assert (S1 : 0 <= total n (fun i => Rabs (x1 tau i - x2 tau i))) by (apply total_nonneg; intros; apply Rabs_pos).
      assert (S2 : 0 <= total n (fun i => Rabs (v1 tau i - v2 tau i))) by (apply total_nonneg; intros; apply Rabs_pos).
      nra.
    - intros j' Hj'. unfold e, pick. destruct (Nat.ltb_spec j' n) as [Hjn | Hjn].
      + destruct (H0 j' Hjn) as [-> _]. ring.
      + destruct (H0 (j' - n)%nat ltac:(lia)) as [_ ->]. ring. }
  intros t i Ht Hi. split.
  - assert (E := Hzero t i Ht ltac:(lia)). unfold e in E. rewrite pick_low in E by exact Hi. lra.
  - assert (E := Hzero t (n + i)%nat Ht ltac:(lia)). unfold e in E. rewrite pick_high in E. lra.
Qed.

(** For motions over all time, with the bound near every state the first
    one passes through. *)
Corollary newton_never_forgets_near_every_state : forall n F x1 v1 x2 v2 t0,
  newton n F x1 v1 -> newton n F x2 v2 ->
  (forall t, lipschitz_near n F t (x1 t) (v1 t)) ->
  (forall i, (i < n)%nat -> x1 t0 i = x2 t0 i /\ v1 t0 i = v2 t0 i) ->
  forall t i, (i < n)%nat -> x1 t i = x2 t i /\ v1 t i = v2 t i.
Proof.
  intros n F x1 v1 x2 v2 t0 H1 H2 HF H0 t i Hi.
  assert (A1 := Rmin_l t0 t). assert (A2 := Rmin_r t0 t).
  assert (A3 := Rmax_l t0 t). assert (A4 := Rmax_r t0 t).
  apply (newton_never_forgets_locally n F (Rmin t0 t - 1) (Rmax t0 t + 1) x1 v1 x2 v2 t0);
    try (apply newton_is_newton_on; assumption); try lra; try exact Hi.
  - intros t' _. apply HF.
  - exact H0.
Qed.

(** With the bound on bounded sets. *)
Theorem newton_never_forgets : forall n F x1 v1 x2 v2 t0,
  lipschitz_on_bounded_sets n F -> newton n F x1 v1 -> newton n F x2 v2 ->
  (forall i, (i < n)%nat -> x1 t0 i = x2 t0 i /\ v1 t0 i = v2 t0 i) ->
  forall t i, (i < n)%nat -> x1 t i = x2 t i /\ v1 t i = v2 t i.
Proof.
  intros n F x1 v1 x2 v2 t0 HF H1 H2 H0.
  apply (newton_never_forgets_near_every_state n F x1 v1 x2 v2 t0 H1 H2); [| exact H0].
  intro t. apply bounded_sets_give_lipschitz_near. exact HF.
Qed.

(** With one bound L for all places and speeds. *)
Corollary newton_never_forgets_with_one_bound : forall n F L x1 v1 x2 v2 t0,
  lipschitz n F L -> newton n F x1 v1 -> newton n F x2 v2 ->
  (forall i, (i < n)%nat -> x1 t0 i = x2 t0 i /\ v1 t0 i = v2 t0 i) ->
  forall t i, (i < n)%nat -> x1 t i = x2 t i /\ v1 t i = v2 t i.
Proof.
  intros n F L x1 v1 x2 v2 t0 HL. apply newton_never_forgets.
  apply (lipschitz_is_lipschitz_on_bounded_sets n F L HL).
Qed.

(** Said the book's way: two different states never land on one.  No two
    motions are in different states at one time and the same state at
    another. *)
Corollary newton_never_merges : forall n F x1 v1 x2 v2,
  newton n F x1 v1 -> newton n F x2 v2 -> (forall t, lipschitz_near n F t (x1 t) (v1 t)) ->
  ~ exists t1 t2 i, (i < n)%nat /\ (x1 t1 i <> x2 t1 i \/ v1 t1 i <> v2 t1 i) /\
       (forall j, (j < n)%nat -> x1 t2 j = x2 t2 j /\ v1 t2 j = v2 t2 j).
Proof.
  intros n F x1 v1 x2 v2 H1 H2 HF [t1 [t2 [i [Hi [Hd Hs]]]]].
  destruct (newton_never_forgets_near_every_state n F x1 v1 x2 v2 t2 H1 H2 HF Hs t1 i Hi) as [E1 E2].
  destruct Hd as [D | D]; contradiction.
Qed.

(** ** One body on a line: x'' = F x *)

Definition one_body (F : R -> R) (x v : R -> R) : Prop :=
  forall t, derivable_pt_lim x t (v t) /\ derivable_pt_lim v t (F (x t)).

Lemma one_body_is_newton : forall F x v,
  one_body F x v -> newton 1 (fun _ p _ _ => F (p 0%nat)) (fun s _ => x s) (fun s _ => v s).
Proof. intros F x v H i t _. exact (H t). Qed.

Lemma one_body_lipschitz_near : forall (F : R -> R) t p u r L, 0 < r -> 0 <= L ->
  (forall x y, Rabs (x - p 0%nat) <= r -> Rabs (y - p 0%nat) <= r -> Rabs (F x - F y) <= L * Rabs (x - y)) ->
  lipschitz_near 1 (fun _ p _ _ => F (p 0%nat)) t p u.
Proof.
  intros F t p u r L Hr HL HF. exists r. split; [exact Hr |]. exists L. split; [exact HL |].
  intros t' p' u' q' w' _ Hc. simpl.
  destruct (Hc 0%nat ltac:(lia)) as [Hp [_ [Hq _]]].
  assert (H := HF (p' 0%nat) (q' 0%nat) Hp Hq).
  assert (0 <= Rabs (u' 0%nat - w' 0%nat)) by apply Rabs_pos.
  nra.
Qed.

Theorem one_body_never_forgets_near_every_place : forall (F : R -> R) x1 v1 x2 v2 t0,
  (forall c, exists r, 0 < r /\ exists L, 0 <= L /\ forall p q, Rabs (p - c) <= r -> Rabs (q - c) <= r ->
     Rabs (F p - F q) <= L * Rabs (p - q)) ->
  one_body F x1 v1 -> one_body F x2 v2 ->
  x1 t0 = x2 t0 -> v1 t0 = v2 t0 ->
  forall t, x1 t = x2 t /\ v1 t = v2 t.
Proof.
  intros F x1 v1 x2 v2 t0 HF H1 H2 Ex Ev t.
  assert (HFn : forall s, lipschitz_near 1 (fun _ p _ _ => F (p 0%nat)) s (fun _ => x1 s) (fun _ => v1 s)).
  { intro s. destruct (HF (x1 s)) as [r [Hr [L [HL HLb]]]].
    apply (one_body_lipschitz_near F s (fun _ => x1 s) (fun _ => v1 s) r L Hr HL). exact HLb. }
  exact (newton_never_forgets_near_every_state 1 (fun _ p _ _ => F (p 0%nat))
           (fun s _ => x1 s) (fun s _ => v1 s) (fun s _ => x2 s) (fun s _ => v2 s) t0
           (one_body_is_newton F x1 v1 H1) (one_body_is_newton F x2 v2 H2) HFn
           (fun _ _ => conj Ex Ev) t 0%nat ltac:(lia)).
Qed.

Theorem one_body_never_forgets_on_bounded_sets : forall (F : R -> R) x1 v1 x2 v2 t0,
  (forall B, exists L, 0 <= L /\ forall p q, Rabs p <= B -> Rabs q <= B ->
     Rabs (F p - F q) <= L * Rabs (p - q)) ->
  one_body F x1 v1 -> one_body F x2 v2 ->
  x1 t0 = x2 t0 -> v1 t0 = v2 t0 ->
  forall t, x1 t = x2 t /\ v1 t = v2 t.
Proof.
  intros F x1 v1 x2 v2 t0 HF. apply one_body_never_forgets_near_every_place.
  intro c. destruct (HF (Rabs c + 1)) as [L [HL HLb]].
  exists 1. split; [lra |]. exists L. split; [exact HL |].
  intros p q Hp Hq. apply HLb.
  - apply near_the_coordinate in Hp. exact Hp.
  - apply near_the_coordinate in Hq. exact Hq.
Qed.

(** The plain form: x'' = F x with |F x - F y| <= L |x - y|. *)
Theorem one_body_never_forgets : forall (F : R -> R) L x1 v1 x2 v2 t0,
  (forall p q, Rabs (F p - F q) <= L * Rabs (p - q)) ->
  one_body F x1 v1 -> one_body F x2 v2 ->
  x1 t0 = x2 t0 -> v1 t0 = v2 t0 ->
  forall t, x1 t = x2 t /\ v1 t = v2 t.
Proof.
  intros F L x1 v1 x2 v2 t0 HF. apply one_body_never_forgets_on_bounded_sets.
  intro B. exists (Rabs L). split; [apply Rabs_pos |]. intros p q _ _.
  apply Rle_trans with (L * Rabs (p - q)); [apply HF |].
  apply Rmult_le_compat_r; [apply Rabs_pos | apply RRle_abs].
Qed.

(** A force on a line whose rate of change with place is itself continuous
    has a Lipschitz bound near every place, by the mean value theorem. *)
Lemma smooth_force_is_lipschitz_near : forall F F' c,
  (forall z, derivable_pt_lim F z (F' z)) -> continuity_pt F' c ->
  exists r, 0 < r /\ exists L, 0 <= L /\ forall p q, Rabs (p - c) <= r -> Rabs (q - c) <= r ->
    Rabs (F p - F q) <= L * Rabs (p - q).
Proof.
  intros F F' c HD Hc.
  destruct (Hc 1 Rlt_0_1) as [alp [Halp H]].
  exists (alp / 2). split; [lra |]. exists (Rabs (F' c) + 1).
  split; [assert (H0 := Rabs_pos (F' c)); lra |].
  assert (Hbd : forall z, Rabs (z - c) < alp -> Rabs (F' z) <= Rabs (F' c) + 1).
  { intros z Hz. destruct (Req_dec z c) as [-> | Ne]; [lra |].
    assert (Hd := H z). simpl in Hd. unfold R_dist in Hd.
    assert (Hlt : Rabs (F' z - F' c) < 1).
    { apply Hd. split; [split; [exact I | intro Q; apply Ne; symmetry; exact Q] | exact Hz]. }
    assert (Ht := Rabs_triang (F' z - F' c) (F' c)).
    replace (F' z - F' c + F' c) with (F' z) in Ht by ring. lra. }
  assert (Hmid : forall a b z, Rabs (a - c) <= alp / 2 -> Rabs (b - c) <= alp / 2 -> a < z < b ->
            Rabs (z - c) < alp).
  { intros a b z Ha Hb Hz. apply abs_le_split in Ha. apply abs_le_split in Hb.
    apply Rabs_def1; lra. }
  intros p q Hp Hq.
  destruct (Rtotal_order p q) as [Hlt | [Heq | Hgt]].
  - destruct (MVT_cor2 F F' p q Hlt (fun z _ => HD z)) as [z [Ez Hz]].
    rewrite Rabs_minus_sym, Ez, Rabs_mult, (Rabs_minus_sym p q).
    apply Rmult_le_compat_r; [apply Rabs_pos | apply Hbd; apply (Hmid p q); assumption].
  - subst. replace (F q - F q) with 0 by ring. replace (q - q) with 0 by ring.
    rewrite Rabs_R0. lra.
  - destruct (MVT_cor2 F F' q p Hgt (fun z _ => HD z)) as [z [Ez Hz]].
    rewrite Ez, Rabs_mult.
    apply Rmult_le_compat_r; [apply Rabs_pos | apply Hbd; apply (Hmid q p); assumption].
Qed.

Theorem one_body_with_a_smooth_force_never_forgets : forall (F F' : R -> R) x1 v1 x2 v2 t0,
  (forall z, derivable_pt_lim F z (F' z)) -> (forall z, continuity_pt F' z) ->
  one_body F x1 v1 -> one_body F x2 v2 ->
  x1 t0 = x2 t0 -> v1 t0 = v2 t0 ->
  forall t, x1 t = x2 t /\ v1 t = v2 t.
Proof.
  intros F F' x1 v1 x2 v2 t0 HD Hc. apply one_body_never_forgets_near_every_place.
  intro c. apply (smooth_force_is_lipschitz_near F F' c HD (Hc c)).
Qed.

(** * Part three: the two sides fit *)

(** The dome's motions are one-body motions with the push sqrt. *)
Lemma dome_motion_is_one_body : forall r v, dome_motion r v -> one_body sqrt r v.
Proof. intros r v H t. exact (H t). Qed.

(** If sqrt had a Lipschitz bound on bounded sets, the theorem would make the
    dome's two motions the same at time 0.  They aren't.  So it has none,
    which is what [the_dome_force_has_no_bound_near_the_top] says directly. *)
Theorem the_merge_and_the_theorem_agree :
  ~ (forall B, exists L, 0 <= L /\ forall p q, Rabs p <= B -> Rabs q <= B ->
       Rabs (sqrt p - sqrt q) <= L * Rabs (p - q)).
Proof.
  intro HF.
  destruct (the_dome_merges 1 ltac:(lra)) as [Hrest [Hrise [[D _] Hsame]]].
  destruct (Hsame 1 ltac:(lra)) as [Ex Ev].
  destruct (one_body_never_forgets_on_bounded_sets sqrt (rise 1) (rise_speed 1) rest rest 1 HF
              (dome_motion_is_one_body _ _ Hrise) (dome_motion_is_one_body _ _ Hrest) Ex Ev 0) as [E _].
  exact (D E).
Qed.

(** The same with the bound asked for only near each place: the merge shows
    some place has none, and the next theorem shows the top is one. *)
Theorem the_merge_and_the_local_theorem_agree :
  ~ (forall c, exists r, 0 < r /\ exists L, 0 <= L /\ forall p q, Rabs (p - c) <= r ->
       Rabs (q - c) <= r -> Rabs (sqrt p - sqrt q) <= L * Rabs (p - q)).
Proof.
  intro HF.
  destruct (the_dome_merges 1 ltac:(lra)) as [Hrest [Hrise [[D _] Hsame]]].
  destruct (Hsame 1 ltac:(lra)) as [Ex Ev].
  destruct (one_body_never_forgets_near_every_place sqrt (rise 1) (rise_speed 1) rest rest 1 HF
              (dome_motion_is_one_body _ _ Hrise) (dome_motion_is_one_body _ _ Hrest) Ex Ev 0) as [E _].
  exact (D E).
Qed.

(** And directly, on every bounded set around the top. *)
Theorem the_dome_force_has_no_bound_on_any_set_around_the_top : forall d, 0 < d ->
  ~ exists L, forall p q, Rabs p <= d -> Rabs q <= d -> Rabs (sqrt p - sqrt q) <= L * Rabs (p - q).
Proof.
  intros d Hd [L HL].
  destruct (the_dome_force_has_no_bound_near_the_top L d Hd) as [x [[Hx0 Hxd] Hbig]].
  assert (H := HL x 0 ltac:(rewrite Rabs_right; lra) ltac:(rewrite Rabs_R0; lra)).
  lra.
Qed.

(** * Part four: the rational statement follows from the real one *)

(** The definitions of the file on the rational numbers, word for word. *)
Definition has_derivative_Q (f : Q -> Q) (t l : Q) : Prop :=
  forall eps, (0 < eps)%Q -> exists delta, (0 < delta)%Q /\
    forall h, ~ (h == 0)%Q -> (Qabs h < delta)%Q -> (Qabs ((f (t + h) - f t) / h - l) < eps)%Q.

Definition pos_Q (x : Q) : Q := if Qlt_le_dec 0 x then x else 0.
Definition P2_Q (x : Q) : Q := (pos_Q x * pos_Q x)%Q.
Definition P3_Q (x : Q) : Q := (pos_Q x * pos_Q x * pos_Q x)%Q.
Definition P4_Q (x : Q) : Q := (pos_Q x * pos_Q x * pos_Q x * pos_Q x)%Q.

Definition dome_motion_Q (r v a : Q -> Q) : Prop :=
  forall t, has_derivative_Q r t (v t) /\ has_derivative_Q v t (a t) /\
            (0 <= a t)%Q /\ (a t * a t == r t)%Q.

(* SAFE: place 0 is the top of the dome, so this constant is a motion. *)
Definition rest_Q (t : Q) : Q := 0.
Definition rise_Q (T t : Q) : Q := (P4_Q (T - t) / 144)%Q.
Definition rise_speed_Q (T t : Q) : Q := (- P3_Q (T - t) / 36)%Q.
Definition rise_push_Q (T t : Q) : Q := (P2_Q (T - t) / 12)%Q.

Lemma Q2R_abs : forall q, Q2R (Qabs q) = Rabs (Q2R q).
Proof.
  intro q. destruct (Qlt_le_dec 0 q) as [H | H].
  - assert (E : (Qabs q == q)%Q) by (apply Qabs_pos; apply Qlt_le_weak; exact H).
    rewrite (Qeq_eqR _ _ E). apply Qlt_Rlt in H. rewrite RMicromega.Q2R_0 in H.
    rewrite Rabs_right; lra.
  - assert (E : (Qabs q == - q)%Q) by (apply Qabs_neg; exact H).
    rewrite (Qeq_eqR _ _ E), Q2R_opp. apply Qle_Rle in H. rewrite RMicromega.Q2R_0 in H.
    rewrite Rabs_left1; lra.
Qed.

Lemma Q2R_pos : forall q, Q2R (pos_Q q) = pos (Q2R q).
Proof.
  intro q. unfold pos_Q. destruct (Qlt_le_dec 0 q) as [H | H].
  - apply Qlt_Rlt in H. rewrite RMicromega.Q2R_0 in H. rewrite pos_above; lra.
  - apply Qle_Rle in H. rewrite RMicromega.Q2R_0 in H. rewrite pos_below by lra.
    apply RMicromega.Q2R_0.
Qed.

Lemma Q2R_const : forall z : Z, Q2R (inject_Z z) = IZR z.
Proof. intro z. unfold Q2R, inject_Z. simpl. field. Qed.

Lemma Q2R_rise : forall T q, Q2R (rise_Q T q) = rise (Q2R T) (Q2R q).
Proof.
  intros T q. unfold rise_Q, rise, P4_Q, P4.
  rewrite Q2R_div by (intro E; discriminate E).
  rewrite !Q2R_mult, Q2R_pos, Q2R_minus.
  replace (Q2R 144) with 144 by (unfold Q2R; simpl; field). reflexivity.
Qed.

Lemma Q2R_rise_speed : forall T q, Q2R (rise_speed_Q T q) = rise_speed (Q2R T) (Q2R q).
Proof.
  intros T q. unfold rise_speed_Q, rise_speed, P3_Q, P3.
  rewrite Q2R_div by (intro E; discriminate E).
  rewrite Q2R_opp, !Q2R_mult, Q2R_pos, Q2R_minus.
  replace (Q2R 36) with 36 by (unfold Q2R; simpl; field). reflexivity.
Qed.

Lemma Q2R_rise_push : forall T q, Q2R (rise_push_Q T q) = rise_push (Q2R T) (Q2R q).
Proof.
  intros T q. unfold rise_push_Q, rise_push, P2_Q, P2.
  rewrite Q2R_div by (intro E; discriminate E).
  rewrite !Q2R_mult, Q2R_pos, Q2R_minus.
  replace (Q2R 12) with 12 by (unfold Q2R; simpl; field). reflexivity.
Qed.

(** A real derivative at a rational time, of a function that sends rationals
    to rationals, is a rational derivative there. *)
Lemma real_derivative_gives_rational_derivative : forall (f : Q -> Q) (g : R -> R) t l,
  (forall q, g (Q2R q) = Q2R (f q)) -> derivable_pt_lim g (Q2R t) (Q2R l) ->
  has_derivative_Q f t l.
Proof.
  intros f g t l Hfg Hd eps Heps.
  assert (He : 0 < Q2R eps) by (apply Qlt_Rlt in Heps; rewrite RMicromega.Q2R_0 in Heps; exact Heps).
  destruct (Hd (Q2R eps) He) as [delta Hdelta].
  destruct (INR_archimed delta 1 (cond_pos delta)) as [m Hm].
  assert (Hm1 : (1 <= m)%nat) by (destruct m; [simpl in Hm; lra | lia]).
  exists (1 # Pos.of_nat m). split; [reflexivity |].
  intros h Hh0 Hh.
  assert (Ed : Q2R (1 # Pos.of_nat m) = / INR m).
  { unfold Q2R. simpl. rewrite Rmult_1_l, INR_IZR_INZ. f_equal. f_equal.
    rewrite <- positive_nat_Z, Nat2Pos.id by lia. reflexivity. }
  assert (Hm0 : 0 < INR m) by (apply lt_0_INR; lia).
  assert (Hdm : / INR m < delta).
  { apply (Rmult_lt_reg_r (INR m)); [exact Hm0 |]. rewrite Rinv_l by lra. lra. }
  apply Rlt_Qlt.
  rewrite Q2R_abs, Q2R_minus, Q2R_div by exact Hh0.
  rewrite Q2R_minus, <- !Hfg, Q2R_plus.
  apply Hdelta.
  - intro E. apply Hh0. apply eqR_Qeq. rewrite E. symmetry. apply RMicromega.Q2R_0.
  - apply Qlt_Rlt in Hh. rewrite Q2R_abs, Ed in Hh. lra.
Qed.

(** The real dome theorem, read at rational times, is the rational one. *)
Theorem the_rational_dome_follows_from_the_real_one : forall T : Q,
  dome_motion_Q rest_Q rest_Q rest_Q /\ dome_motion_Q (rise_Q T) (rise_speed_Q T) (rise_push_Q T).
Proof.
  intro T. split.
  - intro t. split; [| split; [| split]].
    + apply (real_derivative_gives_rational_derivative rest_Q rest t 0).
      * intro q. unfold rest, rest_Q. symmetry. apply RMicromega.Q2R_0.
      * rewrite RMicromega.Q2R_0. apply rest_has_derivative.
    + apply (real_derivative_gives_rational_derivative rest_Q rest t 0).
      * intro q. unfold rest, rest_Q. symmetry. apply RMicromega.Q2R_0.
      * rewrite RMicromega.Q2R_0. apply rest_has_derivative.
    + unfold rest_Q. apply Qle_refl.
    + unfold rest_Q. reflexivity.
  - intro t. split; [| split; [| split]].
    + apply (real_derivative_gives_rational_derivative (rise_Q T) (rise (Q2R T))).
      * intro q. symmetry. apply Q2R_rise.
      * rewrite Q2R_rise_speed. apply rise_has_derivative.
    + apply (real_derivative_gives_rational_derivative (rise_speed_Q T) (rise_speed (Q2R T))).
      * intro q. symmetry. apply Q2R_rise_speed.
      * rewrite Q2R_rise_push. apply rise_speed_has_derivative.
    + apply Rle_Qle. rewrite RMicromega.Q2R_0, Q2R_rise_push. rewrite <- root_of_rise. apply sqrt_pos.
    + apply eqR_Qeq. rewrite Q2R_mult, Q2R_rise_push, Q2R_rise, <- root_of_rise.
      apply sqrt_sqrt. unfold rise, P4. assert (H := sq_nonneg (pos (Q2R T - Q2R t) * pos (Q2R T - Q2R t))).
      unfold Rdiv. nra.
Qed.

(** * Part five: the derivative that doesn't divide is the derivative *)

(** The file on the constructive reals can't divide by a step that might be
    zero, so it says "l is the derivative of f at t" this way: for every
    rational epsilon above zero, some rational delta above zero makes
    |f (t + h) - f t - l h| at most epsilon |h| whenever |h| is at most
    delta.  On Coq's standard reals that is exactly [derivable_pt_lim]. *)
Definition has_derivative_without_dividing (f : R -> R) (t l : R) : Prop :=
  forall eps : Q, (0 < eps)%Q -> exists delta : Q, (0 < delta)%Q /\
    forall h, Rabs h <= Q2R delta -> Rabs (f (t + h) - f t - l * h) <= Q2R eps * Rabs h.

Lemma a_rational_below : forall x, 0 < x -> exists q : Q, (0 < q)%Q /\ 0 < Q2R q < x.
Proof.
  intros x Hx. destruct (INR_archimed x 1 Hx) as [m Hm].
  assert (Hm1 : (1 <= m)%nat) by (destruct m; [simpl in Hm; lra | lia]).
  exists (1 # Pos.of_nat m). split; [reflexivity |].
  assert (Ed : Q2R (1 # Pos.of_nat m) = / INR m).
  { unfold Q2R. simpl. rewrite Rmult_1_l, INR_IZR_INZ. f_equal. f_equal.
    rewrite <- positive_nat_Z, Nat2Pos.id by lia. reflexivity. }
  assert (Hm0 : 0 < INR m) by (apply lt_0_INR; lia).
  rewrite Ed. split; [apply Rinv_0_lt_compat; exact Hm0 |].
  apply (Rmult_lt_reg_r (INR m)); [exact Hm0 |]. rewrite Rinv_l by lra. lra.
Qed.

Theorem the_derivative_without_dividing_is_the_derivative : forall f t l,
  has_derivative_without_dividing f t l <-> derivable_pt_lim f t l.
Proof.
  intros f t l. split.
  - intros H eps Heps.
    destruct (a_rational_below eps Heps) as [q [Hq [Hq0 Hqe]]].
    destruct (H q Hq) as [d [Hd Hb]].
    assert (Hd' : 0 < Q2R d) by (apply Qlt_Rlt in Hd; rewrite RMicromega.Q2R_0 in Hd; exact Hd).
    exists (mkposreal _ Hd'). intros h Hh0 Hh. simpl in Hh.
    assert (Hb' := Hb h (Rlt_le _ _ Hh)).
    assert (Ha : 0 < Rabs h) by (apply Rabs_pos_lt; exact Hh0).
    replace ((f (t + h) - f t) / h - l) with ((f (t + h) - f t - l * h) * / h) by (field; exact Hh0).
    rewrite Rabs_mult, Rabs_inv.
    apply (Rmult_lt_reg_r (Rabs h)); [exact Ha |].
    rewrite Rmult_assoc, Rinv_l, Rmult_1_r by lra.
    nra.
  - intros H eps Heps.
    assert (He : 0 < Q2R eps) by (apply Qlt_Rlt in Heps; rewrite RMicromega.Q2R_0 in Heps; exact Heps).
    destruct (H (Q2R eps) He) as [delta Hdelta].
    destruct (a_rational_below delta (cond_pos delta)) as [d [Hd [Hd0 Hdd]]].
    exists d. split; [exact Hd |]. intros h Hh.
    destruct (Req_dec h 0) as [-> | Hh0].
    + rewrite Rplus_0_r. replace (f t - f t - l * 0) with 0 by ring. rewrite Rabs_R0. lra.
    + assert (Hlt := Hdelta h Hh0 ltac:(lra)).
      replace ((f (t + h) - f t) / h - l) with ((f (t + h) - f t - l * h) * / h) in Hlt
        by (field; exact Hh0).
      rewrite Rabs_mult, Rabs_inv in Hlt.
      assert (Ha : 0 < Rabs h) by (apply Rabs_pos_lt; exact Hh0).
      assert (E : Rabs (f (t + h) - f t - l * h) * / Rabs h * Rabs h = Rabs (f (t + h) - f t - l * h))
        by (field; lra).
      nra.
Qed.

(** * Every result above, and what it rests on *)
Print Assumptions abs_le_split.
Print Assumptions sq_nonneg.
Print Assumptions abs_square.
Print Assumptions derivative_from_square_bound.
Print Assumptions pos_cases.
Print Assumptions pos_nonneg.
Print Assumptions pos_above.
Print Assumptions pos_below.
Print Assumptions P2_nonneg.
Print Assumptions P3_square_bound.
Print Assumptions P4_square_bound.
Print Assumptions the_root_is_the_number_that_squares_to_it.
Print Assumptions a_square_is_never_below_zero.
Print Assumptions rest_has_derivative.
Print Assumptions resting_is_a_motion.
Print Assumptions root_of_rise.
Print Assumptions root_of_slide.
Print Assumptions rise_has_derivative.
Print Assumptions rise_speed_has_derivative.
Print Assumptions slide_has_derivative.
Print Assumptions slide_speed_has_derivative.
Print Assumptions rising_is_a_motion.
Print Assumptions sliding_is_a_motion.
Print Assumptions the_roads_are_apart_before_T.
Print Assumptions from_T_on_the_roads_are_one.
Print Assumptions the_dome_merges.
Print Assumptions the_dome_branches.
Print Assumptions the_dome_force_has_no_bound_near_the_top.
Print Assumptions total_ext.
Print Assumptions total_nonneg.
Print Assumptions total_le.
Print Assumptions total_const.
Print Assumptions total_plus.
Print Assumptions total_split.
Print Assumptions term_le_total.
Print Assumptions total_zero_terms.
Print Assumptions total_continuous.
Print Assumptions stretch_pos.
Print Assumptions stretch_small.
Print Assumptions gap_continuous.
Print Assumptions short_stretch.
Print Assumptions forward.
Print Assumptions derivative_backward.
Print Assumptions backward.
Print Assumptions derivable_continuous.
Print Assumptions gap_stays_closed_after.
Print Assumptions gap_stays_closed.
Print Assumptions newton_is_newton_on.
Print Assumptions lipschitz_is_lipschitz_on_bounded_sets.
Print Assumptions near_the_coordinate.
Print Assumptions bounded_sets_give_lipschitz_near.
Print Assumptions pick_low.
Print Assumptions pick_high.
Print Assumptions total_pick.
Print Assumptions continuous_small.
Print Assumptions continuity_abs_shift.
Print Assumptions cont_plus.
Print Assumptions newton_never_forgets_locally.
Print Assumptions newton_never_forgets_near_every_state.
Print Assumptions newton_never_forgets.
Print Assumptions newton_never_forgets_with_one_bound.
Print Assumptions newton_never_merges.
Print Assumptions one_body_is_newton.
Print Assumptions one_body_lipschitz_near.
Print Assumptions one_body_never_forgets_near_every_place.
Print Assumptions one_body_never_forgets_on_bounded_sets.
Print Assumptions one_body_never_forgets.
Print Assumptions smooth_force_is_lipschitz_near.
Print Assumptions one_body_with_a_smooth_force_never_forgets.
Print Assumptions dome_motion_is_one_body.
Print Assumptions the_merge_and_the_theorem_agree.
Print Assumptions the_merge_and_the_local_theorem_agree.
Print Assumptions the_dome_force_has_no_bound_on_any_set_around_the_top.
Print Assumptions Q2R_abs.
Print Assumptions Q2R_pos.
Print Assumptions Q2R_const.
Print Assumptions Q2R_rise.
Print Assumptions Q2R_rise_speed.
Print Assumptions Q2R_rise_push.
Print Assumptions real_derivative_gives_rational_derivative.
Print Assumptions the_rational_dome_follows_from_the_real_one.
Print Assumptions a_rational_below.
Print Assumptions the_derivative_without_dividing_is_the_derivative.
