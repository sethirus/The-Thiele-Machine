(* Chapter 20. The same move can have a fixed price and lose different
   amounts of uncertainty. Count the whole pile before pricing the move. *)
From Coq Require Import FunctionalExtensionality Permutation List Arith Lia Reals Lra Bool.
From Kernel Require Import PermanentCertification PermanentCertificationEntropy PricingOnePremise.
Import ListNotations.
Local Open Scope nat_scope.

Section OneBox.
  Context {A : Type} (dec : forall x y : A, {x=y}+{x<>y})
          (cards : list A) (target : A).
  Definition erase (_ : A) (_ : unit) := target.
  Theorem one_box_price (full : finite_states cards) c :
      (entropy_priced erase dec cards (fun _ => c) <-> length cards <= 2^c) /\
      merging_steps_priced erase (fun _ => 1).
  Proof.
    split; [|intros i _; apply le_n].
    destruct (one_premise_three_forms A unit erase (fun _ => c) dec cards full)
      as [e [h _]]. rewrite e, h. split.
    - intro cap. specialize (cap tt target).
      unfold fibre, eqb_s, erase in cap. destruct (dec target target); [|congruence].
      assert (id : forall l : list A, filter (fun _ => true) l = l).
      { induction l; simpl; congruence. }
      rewrite id in cap. exact cap.
    - intros cap i y. unfold fibre. eapply Nat.le_trans; [apply filter_length_le|exact cap].
  Qed.
End OneBox.

Theorem four_or_eight c :
    (4 <= 2^c <-> 2 <= c) /\ (8 <= 2^c <-> 3 <= c).
Proof.
  split; (split; [destruct c as [|[|[|c]]]; simpl; lia |
    intro le; first [change (2^2 <= 2^c); apply Nat.pow_le_mono_r; lia|change (2^3 <= 2^c); apply Nat.pow_le_mono_r; lia]]).
Qed.

Inductive card := One | Two | Three | Four.
Definition eq_card : forall x y : card, {x=y}+{x<>y}.
Proof. decide equality. Defined.
Definition up c := match c with One => false | _ => true end.
Definition next c := match c with One => Two | Two => Three | x => x end.
Definition pack := [One; Two; Three; Four].

Theorem newcomer :
    (forall x, up x = true -> up (next x) = true) /\
    up One = false /\ up (next One) = true /\
    (forall x y, x <> y -> next x = next y ->
       (x=Two /\ y=Three) \/ (x=Three /\ y=Two)).
Proof. repeat split; intros; destruct x; try destruct y; simpl in *; intuition congruence. Qed.

Local Open Scope R_scope.

Theorem newcomer_loss p (dp : distribution pack p)
    (only_down : forall x, up x = true -> p x = 0) :
    entropy pack p - entropy pack (push eq_card pack next p) = 0.
Proof.
  assert (two := only_down Two eq_refl). assert (three := only_down Three eq_refl).
  assert (four := only_down Four eq_refl).
  assert (e : p One = 1) by (destruct dp as [_ d]; unfold pack, rsum in d; simpl in d; lra).
  assert (same : p = point_mass eq_card One).
  { apply functional_extensionality. intros []; simpl; auto. }
  rewrite same. apply known_state_step_removes_no_entropy.
  - unfold pack. repeat constructor; simpl; intuition congruence.
  - intros []; simpl; intuition.
Qed.

(* Two known-input costs that need not agree. In units of k ln 2
   the mixture's entropy production is the average minus H in bits. *)
Theorem unequal_costs p (d : distribution [false;true] p) :
    0 <= p false * 1 + p true * 2 - entropy [false;true] p.
Proof.
  assert (nd : NoDup [false;true]) by (repeat constructor; simpl; intuition congruence).
  pose proof (entropy_le_log_support [false;true] [false;true] p nd d
     (fun a h _ => h) ltac:(simpl; lia)) as h.
  replace (log2 (INR (length [false;true]))) with 1 in h.
  - destruct d as [pos total]. specialize (pos true). unfold rsum in total; simpl in total. lra.
  - change (1 = ln 2 / ln 2). pose proof ln2_pos. field; lra.
Qed.

(* Keep the real-valued version as well as the exact rational coin. *)
Definition coin (p : R * R * R) :=
  let '(x,y,z) := p in (x/2, y+x/2, z).
Theorem coin_spreads :
    (forall u v, coin u = coin v -> u=v) /\
    (forall x y z, 0 <= x -> 0 <= y -> 0 <= z ->
       0 <= x/2 /\ 0 <= y+x/2 /\ x/2+(y+x/2)+z=x+y+z) /\
    coin (0,1,0)=(0,1,0) /\ coin (0,0,1)=(0,0,1) /\
    coin (1,0,0)=(1/2,1/2,0) /\ coin (1/3,1/3,1/3)<>(1/3,1/3,1/3).
Proof.
  split.
  - intros [[x y] z] [[a b] c] h. inversion h. repeat f_equal; lra.
  - unfold coin. repeat split; intros; try (f_equal; try f_equal; lra); try lra.
    intro e. inversion e. lra.
Qed.

(* Reordering the cards cannot change either the entropy lost on a
   step or the average of the costs for known inputs. *)
Lemma step_accounting_invariant {A : Type}
    (dec : forall x y : A, {x=y}+{x<>y}) (f : A -> A) p cost l r :
    Permutation l r ->
    entropy l p - entropy l (push dec l f p) =
      entropy r p - entropy r (push dec r f p) /\
    rsum l (fun x => p x * cost x) = rsum r (fun x => p x * cost x).
Proof.
  intro perm. split; [|now apply rsum_permutation].
  assert (same : push dec l f p = push dec r f p).
  { apply functional_extensionality. intro y. unfold push. now apply rsum_permutation. }
  rewrite same. unfold entropy. f_equal; now apply rsum_permutation.
Qed.

(* Tangent gap in bits, including the case of an empty chair. *)
Definition gap (m x : R) := (/m - x) / ln 2 -
    (surprisal_term x - log2 m * x).

Lemma gap_zero m x (hm : 0 < m) (hx : 0 <= x) :
    0 <= gap m x /\ (gap m x = 0 <-> x = /m).
Proof.
  pose proof ln2_pos as hl. pose proof (Rinv_0_lt_compat m hm) as inv.
  unfold gap, surprisal_term, log2.
  destruct (Rlt_dec 0 x) as [pos|zero].
  - destruct (Req_dec x (/m)) as [eq|ne].
    + subst x. rewrite ln_Rinv by lra. unfold Rdiv. split; [right; ring |split; intro; [reflexivity|ring]].
    + assert (arg : 0 < / (m*x)) by (apply Rinv_0_lt_compat; nra).
      assert (off : ln (/ (m*x)) <> 0).
      { intro eq. apply ne. apply (f_equal exp) in eq. rewrite exp_ln, exp_0 in eq by exact arg.
        apply Rmult_eq_reg_l with m; [|lra]. rewrite Rinv_r by lra.
        rewrite <- (Rinv_inv (m*x)), eq, Rinv_1. reflexivity. }
      pose proof (exp_ineq1 _ off) as strict.
      rewrite exp_ln, ln_Rinv, ln_mult in strict by nra.
      apply (Rmult_lt_compat_l x _ _ pos) in strict.
      replace (x * / (m*x)) with (/m) in strict by (field; lra).
      assert (h : 0 < (/m - x) / ln 2 - (- (x * (ln x / ln 2)) - ln m / ln 2 * x)).
      { replace ((/m - x) / ln 2 - (- (x * (ln x / ln 2)) - ln m / ln 2 * x))
          with ((/m - x * (1 + - (ln m + ln x))) / ln 2) by (unfold Rdiv; ring).
        apply Rdiv_lt_0_compat; lra. }
      split; [lra|split; lra].
  - replace x with 0 by lra. pose proof (Rdiv_lt_0_compat _ _ inv hl).
    rewrite Rminus_0_r, Rmult_0_r. split; [lra|split; lra].
Qed.

Lemma sum_constant {A} (l : list A) c :
    rsum l (fun _ => c) = INR (length l) * c.
Proof.
  induction l; [simpl; lra|]. rewrite rsum_cons, IHl. cbn [length]. rewrite S_INR. ring.
Qed.

Theorem even_unique {A} (l : list A) p (d : distribution l p) (pos : (0 < length l)%nat) :
    let m := INR (length l) in
    entropy l p <= log2 m /\ (entropy l p = log2 m <-> forall x, In x l -> p x = /m).
Proof.
  intro m. assert (hm : 0 < m) by (apply lt_0_INR; exact pos).
  destruct d as [nn total].
  assert (e : rsum l (fun x => gap m (p x)) = log2 m - entropy l p).
  { unfold gap, entropy. rewrite rsum_minus, rsum_minus, rsum_scal.
    unfold Rdiv at 1. rewrite (rsum_ext_in l _ (fun x => / ln 2 * (/m - p x)))
      by (intros; ring).
    rewrite rsum_scal, rsum_minus, sum_constant, total. fold m.
    rewrite Rinv_r by lra. ring. }
  assert (h : forall x, 0 <= gap m (p x)) by (intro x; apply gap_zero; auto).
  pose proof (rsum_nonneg l _ h). split; [lra|split].
  - intros eq x ix. apply (proj1 (proj2 (gap_zero m _ hm (nn x)))).
    destruct (Req_dec (gap m (p x)) 0); [auto|].
    assert (0 < rsum l (fun y => gap m (p y))).
    { apply rsum_pos_witness; [auto|]. exists x. specialize (h x). split; [auto|lra]. }
    lra.
  - intro uniform. assert (rsum l (fun x => gap m (p x)) = 0).
    { apply rsum_zero. intros x ix. apply (proj2 (proj2 (gap_zero m _ hm (nn x)))). auto. }
    lra.
Qed.

Theorem contribution {A} (dec : forall x y : A, {x=y}+{x<>y}) (l : list A)
    (f : A -> A) p x (nd : NoDup l) (all : forall a, In a l)
    (nn : forall a, 0 <= p a) (pos : 0 < p x) :
    0 < p x * (log2 (push dec l f p (f x)) - log2 (p x)) <->
    exists y, y <> x /\ 0 < p y /\ f y = f x.
Proof.
  split.
  - intro positive. apply Classical_Prop.NNPP. intro no.
    assert (eq : push dec l f p (f x) = p x).
    { unfold push. rewrite <- (rsum_select dec l x p nd (all x)).
      apply rsum_ext_in. intros y _.
      destruct (dec x y) as [<-|diff].
      - destruct (dec (f x) (f x)); congruence.
      - destruct (dec (f y) (f x)) as [same|ne]; [|auto].
        specialize (nn y). destruct (Rlt_dec 0 (p y)); [|lra].
        exfalso. apply no. exists y. intuition. }
    rewrite eq in positive. nra.
  - intros [y [diff [py same]]].
    pose proof (push_ge_two dec l f p x y nd (all x) (all y) ltac:(congruence)
      ltac:(congruence) nn).
    assert (lt : ln (p x) < ln (push dec l f p (f x))) by (apply ln_increasing; lra).
    apply Rmult_lt_0_compat; [exact pos|]. unfold log2.
    unfold Rdiv. rewrite <- Rmult_minus_distr_r.
    apply Rmult_lt_0_compat; [lra|apply Rinv_0_lt_compat, ln2_pos].
Qed.

Lemma four_card_bits :
    4 * surprisal_term (1/4) = 2 /\
    surprisal_term (1/2) + 2 * surprisal_term (1/4) = 3/2 /\ 2 - 3/2 = 1/2.
Proof.
  unfold surprisal_term, log2. repeat destruct Rlt_dec; try lra.
  replace (1/4) with (/ (2*2)) by field. replace (1/2) with (/2) by field.
  rewrite !ln_Rinv, ln_mult by lra. pose proof ln2_pos. repeat split; field; lra.
Qed.

Theorem four_card_map :
    let f x := match x with Two => One | _ => x end in
    let q := push eq_card pack f (fun _ => 1/4) in
    q One = 1/2 /\ q Two = 0 /\ q Three = 1/4 /\ q Four = 1/4 /\
    entropy pack (fun _ => 1/4) - entropy pack q = 1/2.
Proof.
  intros f q.
  assert (one : q One = 1/2) by (unfold q, push, pack, rsum, f; simpl; lra).
  assert (two : q Two = 0) by (unfold q, push, pack, rsum, f; simpl; lra).
  assert (three : q Three = 1/4) by (unfold q, push, pack, rsum, f; simpl; lra).
  assert (four : q Four = 1/4) by (unfold q, push, pack, rsum, f; simpl; lra).
  repeat split; try assumption.
  unfold entropy. unfold pack at 1 2. rewrite !rsum_cons, !rsum_nil, one, two, three, four.
  assert (zero : surprisal_term 0 = 0) by (unfold surprisal_term; destruct Rlt_dec; lra).
  destruct four_card_bits as [a [b c]]. lra.
Qed.
