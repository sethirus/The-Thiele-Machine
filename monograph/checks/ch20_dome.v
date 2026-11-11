(* SCOPE NOTE: standalone proof scope. A short check written beside the book: it uses only the Coq
   standard library's constructive real numbers and does not import the foundation chain. *)
(** Norton's dome on the constructive real numbers, with nothing assumed.

    Coq's standard real numbers rest on three axioms.  The standard library
    also builds the real numbers as Cauchy sequences of rationals, with no
    axioms at all ([CReal]), and Coq's standard reals do their adding and
    multiplying through these.  They have no holes: every Cauchy sequence of
    them has a limit ([Rcauchy_complete] in the library's
    ConstructiveRcomplete, which rests on nothing either).  This file proves
    Norton's merge on them, at every real time, with nothing assumed.

    Two things change from the file on Coq's standard reals, and both are
    forced by working without the axioms.  First, the derivative.  Without
    them there is no deciding whether a real number is zero, so dividing by a
    step h needs proof that h is apart from zero.  The file uses the form of
    the derivative that doesn't divide: l is the derivative of f at t when,
    for every rational epsilon above zero, some rational delta above zero
    makes |f (t + h) - f t - l h| at most epsilon |h| for every h with |h|
    at most delta ([has_derivative]).  On Coq's standard reals that is
    exactly the usual derivative, which the file on them proves
    ([the_derivative_without_dividing_is_the_derivative]).
    Second, the square root.  The standard library has none for these
    numbers, so r'' = sqrt r is said as: the push is zero or more and the
    push times itself is the place ([dome_motion]), which over Coq's
    standard reals is exactly r'' = sqrt r.  A derivative has one value
    ([derivative_unique]), so any second derivative of the place is zero or
    more and squares to the place ([every_second_derivative_is_the_root]).

    Without the axioms nobody can ask "is x below zero or not?" of a real
    number and get an answer.  But a claim of the form a <= b is, on these
    numbers, the claim that b < a can't happen, and to show something can't
    happen it is fair to look at the two cases, x at or below zero and x at
    or above zero, one at a time ([le_by_cases]).  Every inequality in the
    file is a claim of that form, and each is proved by writing the gap as a
    sum of squares and of products of numbers known to be zero or more
    ([le_by_cert]). *)

From Coq Require Import QArith Qabs Qminmax Lqa.
From Coq Require Import ConstructiveCauchyReals ConstructiveCauchyRealsMult ConstructiveCauchyAbs.
Local Open Scope CReal_scope.

(** * Arithmetic on these numbers *)

(** The ring tactic, told how rational constants behave. *)
Lemma CReal_Qmorph : ring_morph 0 1 CReal_plus CReal_mult CReal_minus CReal_opp CRealEq
  0%Q 1%Q Qplus Qmult Qminus Qopp Qeq_bool inject_Q.
Proof.
  constructor.
  - reflexivity.
  - reflexivity.
  - intros; apply inject_Q_plus.
  - intros x y. unfold Qminus, CReal_minus. rewrite inject_Q_plus, opp_inject_Q. reflexivity.
  - intros; apply inject_Q_mult.
  - intros; apply opp_inject_Q.
  - intros x y H. apply Qeq_bool_eq in H. rewrite H. reflexivity.
Qed.

Ltac CQcst t :=
  match t with
  | inject_Q (Qmake ?n ?d) =>
      match isZcst n with
      | true => match isPcst d with true => constr:(Qmake n d) | _ => constr:(NotConstant) end
      | _ => constr:(NotConstant)
      end
  | _ => constr:(NotConstant)
  end.

Add Ring CRealRingQ : CReal_isRing (morphism CReal_Qmorph, constants [CQcst]).

Lemma le_of_eq : forall x y, x == y -> x <= y.
Proof. intros x y [_ H]. exact H. Qed.

Lemma le_0_add : forall a b, 0 <= a -> 0 <= b -> 0 <= a + b.
Proof.
  intros a b Ha Hb. apply (CReal_le_trans _ (0 + 0)); [apply le_of_eq; ring |].
  apply CReal_plus_le_compat; assumption.
Qed.

Lemma le_0_mul : forall a b, 0 <= a -> 0 <= b -> 0 <= a * b.
Proof. exact CReal_mult_le_0_compat. Qed.

Lemma le_0_const : forall q, (0 <= q)%Q -> 0 <= inject_Q q.
Proof. intros q H. apply inject_Q_le. exact H. Qed.

(** To show a <= b, which says b < a can't happen, look at x at or above
    zero and x at or below zero, one at a time. *)
Lemma le_by_cases : forall x a b, (0 <= x -> a <= b) -> (x <= 0 -> a <= b) -> a <= b.
Proof.
  intros x a b H1 H2 Hlt. apply H1; [| exact Hlt].
  intro Hx. apply H2; [| exact Hlt].
  intro Hx'. exact (CRealLt_irrefl x (CReal_lt_trans _ _ _ Hx Hx')).
Qed.

Lemma both_by_cases : forall x a b c d,
  (0 <= x -> a <= b /\ c <= d) -> (x <= 0 -> a <= b /\ c <= d) -> a <= b /\ c <= d.
Proof.
  intros x a b c d H1 H2. split; apply (le_by_cases x); intro H;
    [exact (proj1 (H1 H)) | exact (proj1 (H2 H)) | exact (proj2 (H1 H)) | exact (proj2 (H2 H))].
Qed.

Lemma le_of_nonneg_diff : forall a b, 0 <= b - a -> a <= b.
Proof.
  intros a b H. apply (CReal_le_trans _ (a + 0)); [apply le_of_eq; ring |].
  apply (CReal_le_trans _ (a + (b - a))); [apply CReal_plus_le_compat_l; exact H |].
  apply le_of_eq; ring.
Qed.

Lemma nonneg_diff : forall a b, a <= b -> 0 <= b - a.
Proof.
  intros a b H. apply (CReal_le_trans _ (- a + a)); [apply le_of_eq; ring |].
  apply (CReal_le_trans _ (- a + b)); [apply CReal_plus_le_compat_l; exact H |].
  apply le_of_eq; ring.
Qed.

(** a <= b because b - a is c, and c is zero or more. *)
Lemma le_by_cert : forall a b c, b - a == c -> 0 <= c -> a <= b.
Proof. intros a b c E H. apply le_of_nonneg_diff. rewrite E. exact H. Qed.

Lemma le_0_sq : forall a, 0 <= a * a.
Proof.
  intro a. apply (le_by_cases a).
  - intro H. apply le_0_mul; exact H.
  - intro H. assert (Hn : 0 <= - a).
    { apply (CReal_le_trans _ (0 - a)); [| apply le_of_eq; ring]. apply nonneg_diff. exact H. }
    apply (CReal_le_trans _ ((- a) * (- a))); [apply le_0_mul; exact Hn | apply le_of_eq; ring].
Qed.

(** Zero or more, shown by taking a sum of squares and products apart. *)
Ltac nonneg :=
  repeat match goal with
  | |- 0 <= ?a * ?a => apply le_0_sq
  | |- 0 <= ?a + ?b => apply le_0_add
  | |- 0 <= ?a * ?b => apply le_0_mul
  | |- 0 <= inject_Q _ => apply le_0_const; lra
  | H : 0 <= ?a |- 0 <= ?a => exact H
  end.

Lemma abs_split : forall x y, CReal_abs x <= y -> - y <= x /\ x <= y.
Proof.
  intros x y H. split.
  - assert (H1 : - x <= y).
    { apply (CReal_le_trans _ (CReal_abs (- x))); [apply CReal_le_abs |].
      rewrite CReal_abs_opp. exact H. }
    apply (le_by_cert _ _ (y - - x)); [ring | apply nonneg_diff; exact H1].
  - apply (CReal_le_trans _ (CReal_abs x)); [apply CReal_le_abs | exact H].
Qed.

Lemma square_abs : forall h, h * h == CReal_abs h * CReal_abs h.
Proof.
  intro h. rewrite <- CReal_abs_mult. symmetry. apply CReal_abs_right. apply le_0_sq.
Qed.

(** * What a derivative is, without dividing *)

Definition has_derivative (f : CReal -> CReal) (t l : CReal) : Prop :=
  forall eps : Q, (0 < eps)%Q -> exists delta : Q, (0 < delta)%Q /\
    forall h, CReal_abs h <= inject_Q delta ->
      CReal_abs (f (t + h) - f t - l * h) <= inject_Q eps * CReal_abs h.

Lemma last_step : forall C a E K D, 0 <= C -> 0 <= a -> C <= K -> a <= D -> 0 <= D -> K * D <= E ->
  C * (a * a) <= E * a.
Proof.
  intros C a E K D HC Ha HCK HaD HD HKD.
  assert (H1 := nonneg_diff _ _ HCK). assert (H2 := nonneg_diff _ _ HaD).
  assert (H3 := nonneg_diff _ _ HKD).
  apply (le_by_cert _ _ ((E - K * D) * a + (K - C) * D * a + C * (D - a) * a)); [ring | nonneg].
Qed.

(** If, near t, the change in f differs from l times the step by at most a
    constant times the step squared, then l is the derivative of f at t. *)
Lemma derivative_from_square_bound : forall f t l C, 0 <= C ->
  (forall h, CReal_abs h <= 1 -> CReal_abs (f (t + h) - f t - l * h) <= C * (h * h)) ->
  has_derivative f t l.
Proof.
  intros f t l C HC Hb eps Heps.
  destruct (CRealArchimedean C) as [z [Hz _]].
  set (K := (Qabs (z # 1) + 1)%Q).
  assert (HK : (0 < K)%Q) by (unfold K; assert (H := Qabs_nonneg (z # 1)); lra).
  assert (HCK : C <= inject_Q K).
  { apply (CReal_le_trans _ (inject_Z z)); [apply CRealLt_asym; exact Hz |].
    unfold inject_Z. apply inject_Q_le. unfold K. assert (H := Qle_Qabs (z # 1)). lra. }
  exists (eps / (K + eps))%Q. split.
  - apply Qlt_shift_div_l; lra.
  - intros h Hh.
    assert (Hd1 : (eps / (K + eps) <= 1)%Q) by (apply Qle_shift_div_r; lra).
    assert (HKd : (K * (eps / (K + eps)) <= eps)%Q).
    { setoid_replace (K * (eps / (K + eps)))%Q with ((K * eps) / (K + eps))%Q by (unfold Qdiv; ring).
      apply Qle_shift_div_r; [lra | nra]. }
    assert (Hh1 : CReal_abs h <= 1).
    { apply (CReal_le_trans _ _ _ Hh). apply inject_Q_le. exact Hd1. }
    apply (CReal_le_trans _ _ _ (Hb h Hh1)).
    rewrite (square_abs h).
    apply (last_step C (CReal_abs h) (inject_Q eps) (inject_Q K) (inject_Q (eps / (K + eps)))).
    + exact HC.
    + apply CReal_abs_pos.
    + exact HCK.
    + exact Hh.
    + apply le_0_const. apply Qle_shift_div_l; lra.
    + rewrite <- inject_Q_mult. apply inject_Q_le. exact HKd.
Qed.

(** A derivative has one value. *)
Lemma small_everywhere_is_zero : forall x, (forall eps : Q, (0 < eps)%Q -> CReal_abs x <= inject_Q eps) ->
  x == 0.
Proof.
  intros x H. split.
  - intro Hx. destruct (CRealQ_dense x 0 Hx) as [q [Hxq Hq0]].
    assert (Hq : (0 < - q)%Q).
    { apply lt_inject_Q. apply (CReal_lt_le_trans _ (- inject_Q q)).
      - apply (CReal_le_lt_trans _ (- 0)); [apply le_of_eq; ring |].
        apply CReal_opp_gt_lt_contravar. exact Hq0.
      - apply le_of_eq. symmetry. apply opp_inject_Q. }
    specialize (H (- q)%Q Hq).
    assert (A := abs_split x _ H). destruct A as [A _].
    apply (CRealLt_irrefl x). apply (CReal_lt_le_trans _ (inject_Q q)); [exact Hxq |].
    apply (CReal_le_trans _ (- inject_Q (- q))); [apply le_of_eq; rewrite opp_inject_Q; ring | exact A].
  - intro Hx. destruct (CRealQ_dense 0 x Hx) as [q [Hq0 Hqx]].
    assert (Hq : (0 < q)%Q) by (apply lt_inject_Q; exact Hq0).
    specialize (H q Hq).
    assert (A := abs_split x _ H). destruct A as [_ A].
    exact (CRealLt_irrefl x (CReal_le_lt_trans _ _ _ A Hqx)).
Qed.

Lemma derivative_unique : forall f t l1 l2,
  has_derivative f t l1 -> has_derivative f t l2 -> l1 == l2.
Proof.
  intros f t l1 l2 H1 H2.
  assert (Z : l1 - l2 == 0).
  { apply small_everywhere_is_zero. intros eps Heps.
    assert (He2 : (0 < eps / 2)%Q) by (apply Qlt_shift_div_l; lra).
    destruct (H1 (eps / 2)%Q He2) as [d1 [Hd1 K1]].
    destruct (H2 (eps / 2)%Q He2) as [d2 [Hd2 K2]].
    set (d := Qmin d1 d2).
    assert (Hd : (0 < d)%Q) by (apply Q.min_glb_lt; assumption).
    assert (Hdh : CReal_abs (inject_Q d) == inject_Q d).
    { apply CReal_abs_right. apply le_0_const. lra. }
    assert (Hd1' : CReal_abs (inject_Q d) <= inject_Q d1).
    { rewrite Hdh. apply inject_Q_le. apply Q.le_min_l. }
    assert (Hd2' : CReal_abs (inject_Q d) <= inject_Q d2).
    { rewrite Hdh. apply inject_Q_le. apply Q.le_min_r. }
    specialize (K1 (inject_Q d) Hd1'). specialize (K2 (inject_Q d) Hd2').
    rewrite Hdh in K1, K2.
    set (s := f (t + inject_Q d) - f t) in *.
    assert (Tri : CReal_abs ((l1 - l2) * inject_Q d)
                  <= CReal_abs (s - l2 * inject_Q d) + CReal_abs (s - l1 * inject_Q d)).
    { apply (CReal_le_trans _ (CReal_abs ((s - l2 * inject_Q d) + - (s - l1 * inject_Q d)))).
      - apply le_of_eq. apply CReal_abs_morph. ring.
      - rewrite <- (CReal_abs_opp (s - l1 * inject_Q d)). apply CReal_abs_triang. }
    rewrite CReal_abs_mult, Hdh in Tri.
    apply (CReal_mult_le_reg_r (inject_Q d)).
    - apply inject_Q_lt. exact Hd.
    - apply (CReal_le_trans _ _ _ Tri).
      apply (CReal_le_trans _ (inject_Q (eps / 2) * inject_Q d + inject_Q (eps / 2) * inject_Q d)).
      + apply CReal_plus_le_compat; assumption.
      + apply le_of_eq. rewrite <- !inject_Q_mult, <- inject_Q_plus.
        apply inject_Q_morph. field. }
  setoid_replace l1 with ((l1 - l2) + l2) by ring. rewrite Z. ring.
Qed.

(** * The pieces the motions are made of *)

(** The positive part: (x + |x|) / 2. *)
Definition pos (x : CReal) : CReal := (x + CReal_abs x) * inject_Q (1 # 2).

Lemma pos_right : forall x, 0 <= x -> pos x == x.
Proof. intros x H. unfold pos. rewrite (CReal_abs_right x H). ring. Qed.

Lemma pos_left : forall x, x <= 0 -> pos x == 0.
Proof. intros x H. unfold pos. rewrite (CReal_abs_left x H). ring. Qed.

Lemma pos_nonneg : forall x, 0 <= pos x.
Proof.
  intro x. apply (le_by_cases x).
  - intro H. rewrite (pos_right x H). exact H.
  - intro H. rewrite (pos_left x H). apply CRealLe_refl.
Qed.

Definition P2 (x : CReal) : CReal := pos x * pos x.
Definition P3 (x : CReal) : CReal := pos x * pos x * pos x.
Definition P4 (x : CReal) : CReal := pos x * pos x * pos x * pos x.

Lemma neg_nonneg : forall x, x <= 0 -> 0 <= - x.
Proof. intros x H. apply (le_by_cert _ _ (0 - x)); [ring | apply nonneg_diff; exact H]. Qed.

Lemma P3_square_bound : forall u w, CReal_abs (w - u) <= 1 ->
  CReal_abs (P3 w - P3 u - inject_Q 3 * P2 u * (w - u))
    <= inject_Q 3 * (CReal_abs u + 1) * ((w - u) * (w - u)).
Proof.
  intros u w Hd. destruct (abs_split _ _ Hd) as [Hlo Hhi].
  assert (A1 : 0 <= 1 - (w - u)) by (apply nonneg_diff; exact Hhi).
  assert (A2 : 0 <= (w - u) + 1)
    by (apply (le_by_cert _ _ ((w - u) - - (1))); [ring | apply nonneg_diff; exact Hlo]).
  assert (Au := CReal_abs_pos u).
  apply CReal_abs_le. unfold P3, P2.
  apply (both_by_cases u); intro Hu; apply (both_by_cases w); intro Hw.
  - (* both at or above 0 *)
    rewrite (pos_right u Hu), (pos_right w Hw), (CReal_abs_right u Hu). split.
    + apply (le_by_cert _ _ ((w - u) * (w - u) * (w + inject_Q 5 * u + inject_Q 3))); [ring | nonneg].
    + apply (le_by_cert _ _ ((w - u) * (w - u) * ((1 - (w - u)) + 2))); [ring | nonneg].
  - (* u at or above 0, w at or below 0 *)
    assert (Nw := neg_nonneg w Hw).
    rewrite (pos_right u Hu), (pos_left w Hw), (CReal_abs_right u Hu). split.
    + apply (le_by_cert _ _ (2 * (u * u) * u + inject_Q 3 * (u * u) * (- w)
                              + inject_Q 3 * (u + 1) * ((w - u) * (w - u)))); [ring | nonneg].
    + apply (le_by_cert _ _ (inject_Q 3 * ((w - u) * (w - u))
           + u * (inject_Q 3 * ((w - inject_Q (1 # 2) * u) * (w - inject_Q (1 # 2) * u))
                  + inject_Q (1 # 4) * (u * u)))); [ring | nonneg].
  - (* u at or below 0, w at or above 0 *)
    assert (Nu := neg_nonneg u Hu).
    rewrite (pos_left u Hu), (pos_right w Hw), (CReal_abs_left u Hu). split.
    + apply (le_by_cert _ _ ((w * w) * w + inject_Q 3 * (- u + 1) * ((w - u) * (w - u)))); [ring | nonneg].
    + apply (le_by_cert _ _ ((inject_Q 3 * (- u) + 2) * ((w - u) * (w - u))
                              + (- u) * (w + w + - u) + (w * w) * ((1 - (w - u)) + - u))); [ring | nonneg].
  - (* both at or below 0 *)
    rewrite (pos_left u Hu), (pos_left w Hw). split.
    + apply (le_by_cert _ _ (inject_Q 3 * (CReal_abs u + 1) * ((w - u) * (w - u)))); [ring | nonneg].
    + apply (le_by_cert _ _ (inject_Q 3 * (CReal_abs u + 1) * ((w - u) * (w - u)))); [ring | nonneg].
Qed.

Lemma P4_square_bound : forall u w, CReal_abs (w - u) <= 1 ->
  CReal_abs (P4 w - P4 u - inject_Q 4 * P3 u * (w - u))
    <= inject_Q 6 * ((CReal_abs u + 1) * (CReal_abs u + 1)) * ((w - u) * (w - u)).
Proof.
  intros u w Hd. destruct (abs_split _ _ Hd) as [Hlo Hhi].
  assert (A1 : 0 <= 1 - (w - u)) by (apply nonneg_diff; exact Hhi).
  assert (A2 : 0 <= (w - u) + 1)
    by (apply (le_by_cert _ _ ((w - u) - - (1))); [ring | apply nonneg_diff; exact Hlo]).
  assert (Au := CReal_abs_pos u).
  apply CReal_abs_le. unfold P4, P3.
  apply (both_by_cases u); intro Hu; apply (both_by_cases w); intro Hw.
  - (* both at or above 0 *)
    rewrite (pos_right u Hu), (pos_right w Hw), (CReal_abs_right u Hu). split.
    + apply (le_by_cert _ _ ((w - u) * (w - u) * ((w + u) * (w + u) + 2 * (u * u)
                              + inject_Q 6 * ((u + 1) * (u + 1))))); [ring | nonneg].
    + apply (le_by_cert _ _ ((w - u) * (w - u) * ((1 - (w - u)) * (u + 1 + w)
                              + 2 * u * (1 - (w - u)) + (inject_Q 8 * u + inject_Q 5)))); [ring | nonneg].
  - (* u at or above 0, w at or below 0 *)
    assert (Nw := neg_nonneg w Hw).
    rewrite (pos_right u Hu), (pos_left w Hw), (CReal_abs_right u Hu). split.
    + apply (le_by_cert _ _ (inject_Q 3 * (u * u) * (u * u) + inject_Q 4 * ((u * u) * u) * (- w)
                              + inject_Q 6 * ((u + 1) * (u + 1)) * ((w - u) * (w - u)))); [ring | nonneg].
    + apply (le_by_cert _ _ ((u * (w + w - u)) * (u * (w + w - u))
                              + (2 * (u * u) + inject_Q 12 * u + inject_Q 6) * ((w - u) * (w - u))));
        [ring | nonneg].
  - (* u at or below 0, w at or above 0 *)
    assert (Nu := neg_nonneg u Hu).
    rewrite (pos_left u Hu), (pos_right w Hw), (CReal_abs_left u Hu). split.
    + apply (le_by_cert _ _ ((w * w) * (w * w)
                              + inject_Q 6 * ((- u + 1) * (- u + 1)) * ((w - u) * (w - u)))); [ring | nonneg].
    + apply (le_by_cert _ _ ((inject_Q 6 * ((- u) * (- u)) + inject_Q 12 * (- u) + inject_Q 5) * ((w - u) * (w - u))
                              + (- u) * (w + w + - u) + (w * w) * (((1 - (w - u)) + - u) * (1 + w))));
        [ring | nonneg].
  - (* both at or below 0 *)
    rewrite (pos_left u Hu), (pos_left w Hw). split.
    + apply (le_by_cert _ _ (inject_Q 6 * ((CReal_abs u + 1) * (CReal_abs u + 1)) * ((w - u) * (w - u))));
        [ring | nonneg].
    + apply (le_by_cert _ _ (inject_Q 6 * ((CReal_abs u + 1) * (CReal_abs u + 1)) * ((w - u) * (w - u))));
        [ring | nonneg].
Qed.

(** * The motions *)

(** A motion on the dome: a place r, a speed v and a push a, and at every
    time the place changes at the speed, the speed changes at the push, the
    push is zero or more, and the push squared is the place: r'' = sqrt r. *)
Definition dome_motion (r v a : CReal -> CReal) : Prop :=
  forall t, has_derivative r t (v t) /\ has_derivative v t (a t) /\ 0 <= a t /\ a t * a t == r t.

(** The push is no free choice: any second derivative of the place is zero or
    more and squares to the place. *)
Theorem every_second_derivative_is_the_root : forall r v a t l,
  dome_motion r v a -> has_derivative v t l -> 0 <= l /\ l * l == r t.
Proof.
  intros r v a t l Hm Hl. destruct (Hm t) as [_ [Ha [Ha0 Har]]].
  assert (E := derivative_unique v t (a t) l Ha Hl).
  split; [rewrite <- E; exact Ha0 | rewrite <- E; exact Har].
Qed.

(* SAFE: place 0 is the top of the dome, so this constant is a motion. *)
Definition rest (t : CReal) : CReal := 0.
Definition rise (T t : CReal) : CReal := inject_Q (1 # 144) * P4 (T - t).
Definition rise_speed (T t : CReal) : CReal := - (inject_Q (1 # 36) * P3 (T - t)).
Definition rise_push (T t : CReal) : CReal := inject_Q (1 # 12) * P2 (T - t).
Definition slide (T t : CReal) : CReal := inject_Q (1 # 144) * P4 (t - T).
Definition slide_speed (T t : CReal) : CReal := inject_Q (1 # 36) * P3 (t - T).
Definition slide_push (T t : CReal) : CReal := inject_Q (1 # 12) * P2 (t - T).

Lemma abs_scale : forall c x, 0 <= c -> CReal_abs (c * x) == c * CReal_abs x.
Proof. intros c x Hc. rewrite CReal_abs_mult, (CReal_abs_right c Hc). reflexivity. Qed.

Lemma rest_has_derivative : forall t, has_derivative rest t 0.
Proof.
  intro t. apply (derivative_from_square_bound rest t 0 0); [apply CRealLe_refl |].
  intros h _. apply (CReal_le_trans _ (CReal_abs 0)).
  - apply le_of_eq. apply CReal_abs_morph. unfold rest. ring.
  - rewrite (CReal_abs_right 0 (CRealLe_refl 0)). apply le_of_eq. ring.
Qed.

Theorem resting_is_a_motion : dome_motion rest rest rest.
Proof.
  intro t. split; [| split; [| split]].
  - apply rest_has_derivative.
  - apply rest_has_derivative.
  - apply CRealLe_refl.
  - unfold rest. ring.
Qed.

Lemma step_back : forall T t h, CReal_abs h <= 1 -> CReal_abs (T - (t + h) - (T - t)) <= 1.
Proof.
  intros T t h Hh. apply (CReal_le_trans _ (CReal_abs (- h))).
  - apply le_of_eq. apply CReal_abs_morph. ring.
  - rewrite CReal_abs_opp. exact Hh.
Qed.

Lemma step_on : forall T t h, CReal_abs h <= 1 -> CReal_abs (t + h - T - (t - T)) <= 1.
Proof.
  intros T t h Hh. apply (CReal_le_trans _ (CReal_abs h)); [| exact Hh].
  apply le_of_eq. apply CReal_abs_morph. ring.
Qed.

Theorem rising_is_a_motion : forall T, dome_motion (rise T) (rise_speed T) (rise_push T).
Proof.
  intros T t. assert (Au := CReal_abs_pos (T - t)). split; [| split; [| split]].
  - (* the place changes at the speed *)
    apply (derivative_from_square_bound _ t _
             (inject_Q (1 # 144) * (inject_Q 6 * ((CReal_abs (T - t) + 1) * (CReal_abs (T - t) + 1)))));
      [nonneg |].
    intros h Hh. assert (B := P4_square_bound (T - t) (T - (t + h)) (step_back T t h Hh)).
    apply (CReal_le_trans _ (CReal_abs (inject_Q (1 # 144) *
             (P4 (T - (t + h)) - P4 (T - t) - inject_Q 4 * P3 (T - t) * (T - (t + h) - (T - t)))))).
    { apply le_of_eq. apply CReal_abs_morph. unfold rise, rise_speed. ring. }
    rewrite abs_scale by nonneg.
    apply (CReal_le_trans _ (inject_Q (1 # 144) *
             (inject_Q 6 * ((CReal_abs (T - t) + 1) * (CReal_abs (T - t) + 1))
              * ((T - (t + h) - (T - t)) * (T - (t + h) - (T - t)))))).
    { apply CReal_mult_le_compat_l; [nonneg | exact B]. }
    apply le_of_eq. ring.
  - (* the speed changes at the push *)
    apply (derivative_from_square_bound _ t _ (inject_Q (1 # 36) * (inject_Q 3 * (CReal_abs (T - t) + 1))));
      [nonneg |].
    intros h Hh. assert (B := P3_square_bound (T - t) (T - (t + h)) (step_back T t h Hh)).
    apply (CReal_le_trans _ (CReal_abs (- (inject_Q (1 # 36) *
             (P3 (T - (t + h)) - P3 (T - t) - inject_Q 3 * P2 (T - t) * (T - (t + h) - (T - t))))))).
    { apply le_of_eq. apply CReal_abs_morph. unfold rise_speed, rise_push. ring. }
    rewrite CReal_abs_opp, abs_scale by nonneg.
    apply (CReal_le_trans _ (inject_Q (1 # 36) *
             (inject_Q 3 * (CReal_abs (T - t) + 1) * ((T - (t + h) - (T - t)) * (T - (t + h) - (T - t)))))).
    { apply CReal_mult_le_compat_l; [nonneg | exact B]. }
    apply le_of_eq. ring.
  - unfold rise_push, P2. nonneg.
  - unfold rise_push, rise, P2, P4. ring.
Qed.

Theorem sliding_is_a_motion : forall T, dome_motion (slide T) (slide_speed T) (slide_push T).
Proof.
  intros T t. assert (Au := CReal_abs_pos (t - T)). split; [| split; [| split]].
  - apply (derivative_from_square_bound _ t _
             (inject_Q (1 # 144) * (inject_Q 6 * ((CReal_abs (t - T) + 1) * (CReal_abs (t - T) + 1)))));
      [nonneg |].
    intros h Hh. assert (B := P4_square_bound (t - T) (t + h - T) (step_on T t h Hh)).
    apply (CReal_le_trans _ (CReal_abs (inject_Q (1 # 144) *
             (P4 (t + h - T) - P4 (t - T) - inject_Q 4 * P3 (t - T) * (t + h - T - (t - T)))))).
    { apply le_of_eq. apply CReal_abs_morph. unfold slide, slide_speed. ring. }
    rewrite abs_scale by nonneg.
    apply (CReal_le_trans _ (inject_Q (1 # 144) *
             (inject_Q 6 * ((CReal_abs (t - T) + 1) * (CReal_abs (t - T) + 1))
              * ((t + h - T - (t - T)) * (t + h - T - (t - T)))))).
    { apply CReal_mult_le_compat_l; [nonneg | exact B]. }
    apply le_of_eq. ring.
  - apply (derivative_from_square_bound _ t _ (inject_Q (1 # 36) * (inject_Q 3 * (CReal_abs (t - T) + 1))));
      [nonneg |].
    intros h Hh. assert (B := P3_square_bound (t - T) (t + h - T) (step_on T t h Hh)).
    apply (CReal_le_trans _ (CReal_abs (inject_Q (1 # 36) *
             (P3 (t + h - T) - P3 (t - T) - inject_Q 3 * P2 (t - T) * (t + h - T - (t - T)))))).
    { apply le_of_eq. apply CReal_abs_morph. unfold slide_speed, slide_push. ring. }
    rewrite abs_scale by nonneg.
    apply (CReal_le_trans _ (inject_Q (1 # 36) *
             (inject_Q 3 * (CReal_abs (t - T) + 1) * ((t + h - T - (t - T)) * (t + h - T - (t - T)))))).
    { apply CReal_mult_le_compat_l; [nonneg | exact B]. }
    apply le_of_eq. ring.
  - unfold slide_push, P2. nonneg.
  - unfold slide_push, slide, P2, P4. ring.
Qed.

(** * The merge *)

Lemma apart_below : forall x y, x < y -> ~ x == y.
Proof. intros x y H [E _]. exact (E H). Qed.

Lemma apart_above : forall x y, y < x -> ~ x == y.
Proof. intros x y H [_ E]. exact (E H). Qed.

Lemma gap_pos : forall a b, a < b -> 0 < b - a.
Proof.
  intros a b H. apply (CReal_le_lt_trans _ (- a + a)); [apply le_of_eq; ring |].
  apply (CReal_lt_le_trans _ (- a + b)); [apply CReal_plus_lt_compat_l; exact H | apply le_of_eq; ring].
Qed.

Lemma gap_nonpos : forall a b, a <= b -> a - b <= 0.
Proof. intros a b H. apply (le_by_cert _ _ (b - a)); [ring | apply nonneg_diff; exact H]. Qed.

Lemma fourth_pos : forall x, 0 < x -> 0 < inject_Q (1 # 144) * (x * x * x * x).
Proof.
  intros x H. apply CReal_mult_lt_0_compat; [apply inject_Q_lt; lra |].
  repeat apply CReal_mult_lt_0_compat; exact H.
Qed.

Lemma cube_pos : forall x, 0 < x -> 0 < inject_Q (1 # 36) * (x * x * x).
Proof.
  intros x H. apply CReal_mult_lt_0_compat; [apply inject_Q_lt; lra |].
  repeat apply CReal_mult_lt_0_compat; exact H.
Qed.

Lemma neg_of_pos : forall y, 0 < y -> - y < 0.
Proof.
  intros y H. apply (CReal_lt_le_trans _ (- 0)); [apply CReal_opp_gt_lt_contravar; exact H |].
  apply le_of_eq. ring.
Qed.

(** Before time T the rising mass is somewhere else, and moving. *)
Theorem the_roads_are_apart_before_T : forall T t, t < T ->
  ~ rise T t == rest t /\ ~ rise_speed T t == rest t.
Proof.
  intros T t Ht. assert (Hg := gap_pos t T Ht).
  assert (E : pos (T - t) == T - t) by (apply pos_right; apply CRealLt_asym; exact Hg).
  split.
  - apply apart_above. unfold rest.
    apply (CReal_lt_le_trans _ _ _ (fourth_pos (T - t) Hg)).
    apply le_of_eq. unfold rise, P4. rewrite E. ring.
  - apply apart_below. unfold rest.
    apply (CReal_le_lt_trans _ (- (inject_Q (1 # 36) * ((T - t) * (T - t) * (T - t))))).
    + apply le_of_eq. unfold rise_speed, P3. rewrite E. ring.
    + apply neg_of_pos. apply cube_pos. exact Hg.
Qed.

(** From time T on the two roads are one: same place, same speed, same push. *)
Theorem from_T_on_the_roads_are_one : forall T t, T <= t ->
  rise T t == rest t /\ rise_speed T t == rest t /\ rise_push T t == rest t.
Proof.
  intros T t Ht. assert (E := pos_left (T - t) (gap_nonpos T t Ht)).
  unfold rise, rise_speed, rise_push, rest, P4, P3, P2. rewrite E. split; [ring | split; ring].
Qed.

(** The whole merge, at every real time, with nothing assumed. *)
Theorem the_dome_merges : forall T, 0 < T ->
  dome_motion rest rest rest /\ dome_motion (rise T) (rise_speed T) (rise_push T) /\
  (~ rise T 0 == rest 0 /\ ~ rise_speed T 0 == rest 0) /\
  (forall t, T <= t -> rise T t == rest t /\ rise_speed T t == rest t).
Proof.
  intros T HT. split; [exact resting_is_a_motion |].
  split; [exact (rising_is_a_motion T) |].
  split; [exact (the_roads_are_apart_before_T T 0 HT) |].
  intros t Ht. destruct (from_T_on_the_roads_are_one T t Ht) as [A [B _]]. split; assumption.
Qed.

(** Norton's reading, forward: one state, two motions. *)
Theorem the_dome_branches : forall T, 0 < T ->
  dome_motion rest rest rest /\ dome_motion (slide T) (slide_speed T) (slide_push T) /\
  (forall t, t <= T -> slide T t == rest t /\ slide_speed T t == rest t) /\
  (forall t, T < t -> ~ slide T t == rest t /\ ~ slide_speed T t == rest t).
Proof.
  intros T HT. split; [exact resting_is_a_motion |].
  split; [exact (sliding_is_a_motion T) |]. split.
  - intros t Ht. assert (E := pos_left (t - T) (gap_nonpos t T Ht)).
    unfold slide, slide_speed, rest, P4, P3. rewrite E. split; ring.
  - intros t Ht. assert (Hg := gap_pos T t Ht).
    assert (E : pos (t - T) == t - T) by (apply pos_right; apply CRealLt_asym; exact Hg).
    split; apply apart_above; unfold rest.
    + apply (CReal_lt_le_trans _ _ _ (fourth_pos (t - T) Hg)).
      apply le_of_eq. unfold slide, P4. rewrite E. ring.
    + apply (CReal_lt_le_trans _ _ _ (cube_pos (t - T) Hg)).
      apply le_of_eq. unfold slide_speed, P3. rewrite E. ring.
Qed.

(** * Every result above, and what it rests on *)
Print Assumptions CReal_Qmorph.
Print Assumptions le_of_eq.
Print Assumptions le_0_add.
Print Assumptions le_0_mul.
Print Assumptions le_0_const.
Print Assumptions le_by_cases.
Print Assumptions both_by_cases.
Print Assumptions le_of_nonneg_diff.
Print Assumptions nonneg_diff.
Print Assumptions le_by_cert.
Print Assumptions le_0_sq.
Print Assumptions abs_split.
Print Assumptions square_abs.
Print Assumptions last_step.
Print Assumptions derivative_from_square_bound.
Print Assumptions small_everywhere_is_zero.
Print Assumptions derivative_unique.
Print Assumptions pos_right.
Print Assumptions pos_left.
Print Assumptions pos_nonneg.
Print Assumptions neg_nonneg.
Print Assumptions P3_square_bound.
Print Assumptions P4_square_bound.
Print Assumptions every_second_derivative_is_the_root.
Print Assumptions abs_scale.
Print Assumptions rest_has_derivative.
Print Assumptions resting_is_a_motion.
Print Assumptions step_back.
Print Assumptions step_on.
Print Assumptions rising_is_a_motion.
Print Assumptions sliding_is_a_motion.
Print Assumptions apart_below.
Print Assumptions apart_above.
Print Assumptions gap_pos.
Print Assumptions gap_nonpos.
Print Assumptions fourth_pos.
Print Assumptions cube_pos.
Print Assumptions neg_of_pos.
Print Assumptions the_roads_are_apart_before_T.
Print Assumptions from_T_on_the_roads_are_one.
Print Assumptions the_dome_merges.
Print Assumptions the_dome_branches.
