(* SCOPE NOTE: standalone proof scope. For Claim 73b this file proves the heat
   floor for plain chances on finitely many states, in the standard library's
   real numbers: finite lists of states, chances as real functions, natural
   logarithms.  The quantum case (Reeb and Wolf's Section 5.1) stays cited, and
   that a physical memory and bath fit these hypotheses is the physical
   assumption argued on the page. *)
(* Chapter twenty: where the heat floor comes from, for plain chances.

   States.  The memory's states are a finite list LM, the bath's a finite list
   LB, a driver's a finite list LD; states may be of any type.  A chance on a
   list is a real function, nonnegative on the list, summing to one over it.
   Uncertainty is H l p = - sum over l of p x ln (p x), natural logarithms; a
   zero chance contributes 0 ln 0 = 0 (Coq's ln is total and the factor is 0).

   The bath.  At temperature T > 0 with Boltzmann's constant k > 0 and energies
   E, the bath starts in the Gibbs chances
       gibbs j = exp (- E j / (k T)) / Z,    Z = sum over LB of exp (- E j / (k T)),
   independent of the memory: the pair starts in pM (m) * gibbs (b).

   The step.  Either a doubly stochastic matrix W on the joint states (each
   start's weights add to one, each finish receives total weight one: it keeps
   the even spread), the pair ending in  P' t = sum over s of P0 s * W s t;
   or a map f that loses no distinctions (one to one on the finite joint list,
   into it), the pair ending in P' with P' (f s) = P0 s.

   The driver.  A third part with chances r on LD, starting independent of the
   pair: the whole starts in pM (m) * gibbs (b) * r (d).  The step acts on the
   whole (memory, (bath, driver)) and returns the driver to its own starting
   state every time: a one-to-one F with the driver of F s equal to that of s,
   or a doubly stochastic W that gives weight zero to any move changing the
   driver.

   The heat floor, in each of the four cases:
       k T (H(memory before) - H(memory after))
         <= (bath's mean energy after) - (bath's mean energy before).

     heat_floor_doubly_stochastic          no driver, step keeps the even spread
     heat_floor_bijection                  no driver, step loses no distinctions
     heat_floor_driver_doubly_stochastic   driver, step keeps the even spread
                                           and never moves the driver
     heat_floor_driver_bijection           driver, step loses no distinctions
                                           and returns the driver every time

   The route is the page's.  (1) Gibbs' inequality, from ln x <= x - 1:
   H(p) <= - sum p ln q when q covers p and sums to at most one.  (2) A doubly
   stochastic step never lowers the pair's uncertainty (the tangent line of
   - x ln x at each output, averaged with the column weights); a one-to-one
   step keeps it exactly.  (3) The pair's uncertainty is at most the sum of
   its two columns' (Gibbs' inequality against the product of the marginals).
   (4) Against the Gibbs chances, - sum p ln gibbs = (mean energy of p) / (k T)
   + ln Z, with equality of H and that sum at the start.  With a driver, the
   environment is (bath, driver) starting in gibbs (b) * r (d); the driver's
   final chances equal r, so its part of step (4) cancels.  The lemma
   driver_floor needs only that: any step on the whole that leaves no less
   uncertainty and gives the driver back its starting chances on average.
   Returning the driver's state every time is how the two driver theorems
   meet it. *)

From Coq Require Import List Reals Lra Lia Permutation.
Import ListNotations.
Open Scope R_scope.

Module HeatFloorProof.

(* ------------------------------------------------------------------------ *)
(* Finite sums over lists.                                                  *)

Fixpoint sum {A} (l : list A) (f : A -> R) : R :=
  match l with
  | [] => 0
  | x :: l' => f x + sum l' f
  end.

Lemma sum_app {A} (l1 l2 : list A) f : sum (l1 ++ l2) f = sum l1 f + sum l2 f.
Proof. induction l1; simpl; [lra|rewrite IHl1; lra]. Qed.

Lemma sum_map {A B} (g : A -> B) (l : list A) f : sum (map g l) f = sum l (fun x => f (g x)).
Proof. induction l; simpl; [reflexivity|rewrite IHl; reflexivity]. Qed.

Lemma sum_ext {A} (l : list A) f g : (forall x, In x l -> f x = g x) -> sum l f = sum l g.
Proof.
  induction l as [|a l IH]; simpl; intros E; [reflexivity|].
  rewrite E by auto. rewrite IH by auto. reflexivity.
Qed.

Lemma sum_le {A} (l : list A) f g : (forall x, In x l -> f x <= g x) -> sum l f <= sum l g.
Proof.
  induction l as [|a l IH]; simpl; intros E; [lra|].
  pose proof (E a (or_introl eq_refl)). pose proof (IH (fun x H => E x (or_intror H))). lra.
Qed.

Lemma sum_zero {A} (l : list A) : sum l (fun _ => 0) = 0.
Proof. induction l; simpl; [reflexivity|rewrite IHl; lra]. Qed.

Lemma sum_nonneg {A} (l : list A) f : (forall x, In x l -> 0 <= f x) -> 0 <= sum l f.
Proof. intros E. rewrite <- (sum_zero l). apply sum_le. exact E. Qed.

Lemma sum_plus {A} (l : list A) f g : sum l (fun x => f x + g x) = sum l f + sum l g.
Proof. induction l; simpl; [lra|rewrite IHl; lra]. Qed.

Lemma sum_minus {A} (l : list A) f g : sum l (fun x => f x - g x) = sum l f - sum l g.
Proof. induction l; simpl; [lra|rewrite IHl; lra]. Qed.

Lemma sum_scale_l {A} (l : list A) c f : sum l (fun x => c * f x) = c * sum l f.
Proof. induction l; simpl; [lra|rewrite IHl; lra]. Qed.

Lemma sum_scale_r {A} (l : list A) c f : sum l (fun x => f x * c) = sum l f * c.
Proof. induction l; simpl; [lra|rewrite IHl; lra]. Qed.

Lemma sum_prod {A B} (la : list A) (lb : list B) f :
  sum (list_prod la lb) f = sum la (fun a => sum lb (fun b => f (a, b))).
Proof.
  induction la as [|a la IH]; simpl; [reflexivity|].
  rewrite sum_app, sum_map, IH. reflexivity.
Qed.

Lemma sum_swap {A B} (la : list A) (lb : list B) (f : A -> B -> R) :
  sum la (fun a => sum lb (fun b => f a b)) = sum lb (fun b => sum la (fun a => f a b)).
Proof.
  induction la as [|a la IH]; simpl.
  - symmetry. apply sum_zero.
  - rewrite IH, <- sum_plus. reflexivity.
Qed.

Lemma sum_term_le {A} (l : list A) f x :
  (forall y, In y l -> 0 <= f y) -> In x l -> f x <= sum l f.
Proof.
  induction l as [|a l IH]; simpl; intros N I; [contradiction|].
  assert (0 <= sum l f) by (apply sum_nonneg; auto).
  assert (0 <= f a) by auto.
  destruct I as [<-|I]; [lra|]. pose proof (IH (fun y H => N y (or_intror H)) I). lra.
Qed.

Lemma sum_nonneg_zero {A} (l : list A) f :
  (forall y, In y l -> 0 <= f y) -> sum l f = 0 -> forall x, In x l -> f x = 0.
Proof.
  intros N S x I. pose proof (sum_term_le l f x N I). pose proof (N x I). lra.
Qed.

(* In a list without repeats, a sum whose terms vanish away from x is f x. *)
Lemma sum_single {A} (l : list A) f x :
  NoDup l -> In x l -> (forall y, In y l -> y <> x -> f y = 0) -> sum l f = f x.
Proof.
  induction l as [|a l IH]; simpl; intros ND I Z; [contradiction|].
  inversion ND as [|? ? Na NDl]; subst.
  destruct I as [<-|I].
  - rewrite (sum_ext l f (fun _ => 0)), sum_zero; [lra|].
    intros y Iy. apply Z; [auto|]. intros ->. contradiction.
  - rewrite Z by (auto; intros ->; contradiction). rewrite IH by auto. lra.
Qed.

Lemma sum_perm {A} (l l' : list A) f : Permutation l l' -> sum l f = sum l' f.
Proof. induction 1; simpl; lra. Qed.

(* ------------------------------------------------------------------------ *)
(* Maps that lose no distinctions on a finite list.                          *)

Lemma nodup_map_inj {A B} (f : A -> B) (l : list A) :
  NoDup l -> (forall x y, In x l -> In y l -> f x = f y -> x = y) -> NoDup (map f l).
Proof.
  induction l as [|a l IH]; simpl; intros ND Inj; [constructor|].
  inversion ND as [|? ? Na NDl]; subst. constructor.
  - intros Hm. apply in_map_iff in Hm as [y [Ey Iy]].
    assert (y = a) by (apply Inj; auto). subst. contradiction.
  - apply IH; auto.
Qed.

Lemma bijection_onto {A} (f : A -> A) (l : list A) :
  NoDup l -> (forall x, In x l -> In (f x) l) ->
  (forall x y, In x l -> In y l -> f x = f y -> x = y) ->
  forall t, In t l -> exists s, In s l /\ f s = t.
Proof.
  intros ND Into Inj t It.
  assert (Inc : incl l (map f l)).
  { apply (NoDup_length_incl (nodup_map_inj f l ND Inj)).
    - rewrite map_length. lia.
    - intros y Hy. apply in_map_iff in Hy as [x [<- Ix]]. auto. }
  apply Inc, in_map_iff in It as [s [Es Is]]. eauto.
Qed.

(* Reindexing a sum by a one-to-one map of a finite list into itself. *)
Lemma sum_reindex {A} (f : A -> A) (l : list A) g :
  NoDup l -> (forall x, In x l -> In (f x) l) ->
  (forall x y, In x l -> In y l -> f x = f y -> x = y) ->
  sum l g = sum l (fun x => g (f x)).
Proof.
  intros ND Into Inj. rewrite <- (sum_map f l g). apply sum_perm.
  apply NoDup_Permutation; [exact ND|apply nodup_map_inj; auto|].
  intros t; split.
  - intros It. destruct (bijection_onto f l ND Into Inj t It) as [s [Is <-]].
    apply in_map; exact Is.
  - intros Ht. apply in_map_iff in Ht as [x [<- Ix]]. auto.
Qed.

Lemma nodup_app {A} (l1 l2 : list A) :
  NoDup l1 -> NoDup l2 -> (forall x, In x l1 -> ~ In x l2) -> NoDup (l1 ++ l2).
Proof.
  induction l1 as [|a l1 IH]; simpl; intros N1 N2 D; [exact N2|].
  inversion N1 as [|? ? Na N1']; subst. constructor.
  - rewrite in_app_iff. intros [H|H]; [contradiction|]. apply (D a); auto.
  - apply IH; auto.
Qed.

Lemma nodup_list_prod {A B} (la : list A) (lb : list B) :
  NoDup la -> NoDup lb -> NoDup (list_prod la lb).
Proof.
  induction la as [|a la IH]; simpl; intros Na Nb; [constructor|].
  inversion Na as [|? ? Nin Na']; subst.
  apply nodup_app; auto.
  - apply nodup_map_inj; auto. intros x y _ _ E. inversion E; reflexivity.
  - intros [a' b] Hm Hp. apply in_map_iff in Hm as [y [Ey _]]. inversion Ey; subst.
    apply in_prod_iff in Hp as [Ha _]. contradiction.
Qed.

(* ------------------------------------------------------------------------ *)
(* Chances, uncertainty, and the logarithm's tangent line.                  *)

Definition distribution {A} (l : list A) (p : A -> R) : Prop :=
  (forall x, In x l -> 0 <= p x) /\ sum l p = 1.

Definition H {A} (l : list A) (p : A -> R) : R := - sum l (fun x => p x * ln (p x)).

(* - sum p ln q: H l p is cross l p p. *)
Definition cross {A} (l : list A) (p q : A -> R) : R := - sum l (fun x => p x * ln (q x)).

Definition prod_dist {A B} (p : A -> R) (q : B -> R) (s : A * B) : R := p (fst s) * q (snd s).
Definition margL {A B} (lb : list B) (P : A * B -> R) (a : A) : R := sum lb (fun b => P (a, b)).
Definition margR {A B} (la : list A) (P : A * B -> R) (b : B) : R := sum la (fun a => P (a, b)).

Lemma H_ext {A} (l : list A) p p' : (forall x, In x l -> p x = p' x) -> H l p = H l p'.
Proof. intros E. unfold H. f_equal. apply sum_ext. intros x I. rewrite E by exact I. reflexivity. Qed.

Lemma cross_ext {A} (l : list A) p p' q :
  (forall x, In x l -> p x = p' x) -> cross l p q = cross l p' q.
Proof. intros E. unfold cross. f_equal. apply sum_ext. intros x I. rewrite E by exact I. reflexivity. Qed.

Lemma ln_le_sub1 x : 0 < x -> ln x <= x - 1.
Proof. intros Hx. pose proof (exp_ineq1_le (ln x)) as E. rewrite exp_ln in E by exact Hx. lra. Qed.

(* y ln x - y ln y <= x - y: the tangent line, with 0 ln 0 = 0. *)
Lemma tangent x y : 0 <= x -> 0 <= y -> (0 < y -> 0 < x) -> y * ln x - y * ln y <= x - y.
Proof.
  intros X Y P. destruct (Req_dec y 0) as [->|Ny]; [lra|].
  assert (Yp : 0 < y) by lra. specialize (P Yp).
  pose proof (ln_le_sub1 (x * / y) ltac:(apply Rmult_lt_0_compat; [lra|apply Rinv_0_lt_compat; lra])) as L.
  rewrite ln_mult, ln_Rinv in L by (try apply Rinv_0_lt_compat; lra).
  assert (E : y * (x * / y - 1) = x - y) by (field; lra).
  pose proof (Rmult_le_compat_l y _ _ (Rlt_le _ _ Yp) L). lra.
Qed.

(* Gibbs' inequality. *)
Lemma gibbs_inequality {A} (l : list A) p q :
  (forall x, In x l -> 0 <= p x) -> (forall x, In x l -> 0 <= q x) ->
  (forall x, In x l -> 0 < p x -> 0 < q x) -> sum l q <= sum l p ->
  H l p <= cross l p q.
Proof.
  intros Np Nq S Sq. unfold H, cross.
  assert (T : sum l (fun x => p x * ln (q x) - p x * ln (p x)) <= sum l (fun x => q x - p x)).
  { apply sum_le. intros x I. apply tangent; auto. }
  rewrite !sum_minus in T. lra.
Qed.

(* A product of chances on independent parts. *)
Lemma prod_distribution {A B} (la : list A) (lb : list B) p q :
  distribution la p -> distribution lb q -> distribution (list_prod la lb) (prod_dist p q).
Proof.
  intros [Np Sp] [Nq Sq]. split.
  - intros [a b] I. apply in_prod_iff in I as [Ia Ib]. unfold prod_dist; simpl.
    apply Rmult_le_pos; auto.
  - rewrite sum_prod. unfold prod_dist; simpl.
    rewrite (sum_ext la _ (fun a => p a * sum lb q)), sum_scale_r, Sp, Sq; [lra|].
    intros a _. apply sum_scale_l.
Qed.

(* Uncertainty adds over independent parts. *)
Lemma H_prod {A B} (la : list A) (lb : list B) p q :
  distribution la p -> distribution lb q ->
  H (list_prod la lb) (prod_dist p q) = H la p + H lb q.
Proof.
  intros [Np Sp] [Nq Sq]. unfold H. rewrite sum_prod. unfold prod_dist; simpl.
  rewrite (sum_ext la _ (fun a => p a * ln (p a) * sum lb q + p a * sum lb (fun b => q b * ln (q b)))).
  - rewrite sum_plus, sum_scale_r, sum_scale_r, Sq, Sp. lra.
  - intros a Ia. rewrite <- sum_scale_l, <- sum_scale_l, <- sum_plus. apply sum_ext.
    intros b Ib. pose proof (Np a Ia). pose proof (Nq b Ib).
    destruct (Req_dec (p a) 0) as [->|Pa]; [ring|].
    destruct (Req_dec (q b) 0) as [->|Qb]; [ring|].
    rewrite ln_mult by lra. ring.
Qed.

(* -sum Q ln (g b * r d) splits into the two columns, where Q covers g and r. *)
Lemma cross_prod_split {A B} (la : list A) (lb : list B) (Q : A * B -> R) g r :
  (forall s, In s (list_prod la lb) -> 0 <= Q s) ->
  (forall a b, In a la -> In b lb -> 0 < Q (a, b) -> 0 < g a /\ 0 < r b) ->
  cross (list_prod la lb) Q (prod_dist g r) = cross la (margL lb Q) g + cross lb (margR la Q) r.
Proof.
  intros N S. unfold cross, margL, margR. rewrite sum_prod. unfold prod_dist; simpl.
  rewrite (sum_ext la _ (fun a => sum lb (fun b => Q (a, b) * ln (g a))
                                + sum lb (fun b => Q (a, b) * ln (r b)))).
  - rewrite sum_plus. rewrite (sum_ext la (fun a => sum lb (fun b => Q (a, b) * ln (g a)))
                                       (fun a => sum lb (fun b => Q (a, b)) * ln (g a))).
    + rewrite sum_swap. rewrite (sum_ext lb (fun b => sum la (fun a => Q (a, b) * ln (r b)))
                                         (fun b => sum la (fun a => Q (a, b)) * ln (r b))).
      * lra.
      * intros b _. apply sum_scale_r.
    + intros a _. apply sum_scale_r.
  - intros a Ia. rewrite <- sum_plus. apply sum_ext. intros b Ib.
    assert (I : In (a, b) (list_prod la lb)) by (apply in_prod_iff; auto).
    pose proof (N _ I). destruct (Req_dec (Q (a, b)) 0) as [->|NZ]; [ring|].
    destruct (S a b Ia Ib ltac:(lra)). rewrite ln_mult by lra. ring.
Qed.

(* The pair's uncertainty is at most the sum of its columns'. *)
Lemma subadditivity {A B} (la : list A) (lb : list B) P :
  distribution (list_prod la lb) P ->
  H (list_prod la lb) P <= H la (margL lb P) + H lb (margR la P).
Proof.
  intros [N S].
  assert (NL : forall a, In a la -> 0 <= margL lb P a).
  { intros a Ia. apply sum_nonneg. intros b Ib. apply N, in_prod_iff; auto. }
  assert (NR : forall b, In b lb -> 0 <= margR la P b).
  { intros b Ib. apply sum_nonneg. intros a Ia. apply N, in_prod_iff; auto. }
  assert (Cov : forall a b, In a la -> In b lb -> 0 < P (a, b) ->
                0 < margL lb P a /\ 0 < margR la P b).
  { intros a b Ia Ib Pp. split.
    - eapply Rlt_le_trans; [exact Pp|]. apply (sum_term_le lb (fun b => P (a, b))); auto.
      intros y Iy. apply N, in_prod_iff; auto.
    - eapply Rlt_le_trans; [exact Pp|]. apply (sum_term_le la (fun a => P (a, b))); auto.
      intros y Iy. apply N, in_prod_iff; auto. }
  assert (SL : sum la (margL lb P) = 1) by (unfold margL; rewrite <- sum_prod; exact S).
  assert (SR : sum lb (margR la P) = 1) by (unfold margR; rewrite <- sum_swap, <- sum_prod; exact S).
  eapply Rle_trans.
  - apply (gibbs_inequality _ P (prod_dist (margL lb P) (margR la P))); [exact N| | |].
    + intros [a b] I. apply in_prod_iff in I as [Ia Ib]. unfold prod_dist; simpl.
      apply Rmult_le_pos; auto.
    + intros [a b] I Pp. apply in_prod_iff in I as [Ia Ib]. unfold prod_dist; simpl.
      destruct (Cov a b Ia Ib Pp). apply Rmult_lt_0_compat; auto.
    + destruct (prod_distribution la lb _ _ (conj NL SL) (conj NR SR)) as [_ ->]. lra.
  - rewrite cross_prod_split; [|exact N|exact Cov].
    unfold H. unfold cross. lra.
Qed.

(* ------------------------------------------------------------------------ *)
(* Steps.                                                                    *)

Definition doubly_stochastic {A} (l : list A) (W : A -> A -> R) : Prop :=
  (forall s t, In s l -> In t l -> 0 <= W s t) /\
  (forall s, In s l -> sum l (fun t => W s t) = 1) /\
  (forall t, In t l -> sum l (fun s => W s t) = 1).

(* The chances after a step with transition weights W. *)
Definition apply {A} (l : list A) (W : A -> A -> R) (p : A -> R) (t : A) : R :=
  sum l (fun s => p s * W s t).

Lemma apply_distribution {A} (l : list A) W p :
  doubly_stochastic l W -> distribution l p -> distribution l (apply l W p).
Proof.
  intros [NW [Row _]] [Np Sp]. split.
  - intros t It. apply sum_nonneg. intros s Is. apply Rmult_le_pos; auto.
  - unfold apply. rewrite sum_swap.
    rewrite (sum_ext l _ (fun s => p s * 1)), sum_scale_r; [lra|].
    intros s Is. rewrite sum_scale_l, Row by exact Is. reflexivity.
Qed.

(* A step keeping the even spread never lowers uncertainty. *)
Lemma ds_entropy {A} (l : list A) W p :
  doubly_stochastic l W -> (forall x, In x l -> 0 <= p x) -> H l p <= H l (apply l W p).
Proof.
  intros [NW [Row Col]] Np. set (p' := apply l W p).
  assert (Np' : forall t, In t l -> 0 <= p' t).
  { intros t It. apply sum_nonneg. intros s Is. apply Rmult_le_pos; auto. }
  (* At each finish: the column average of p ln p is at least p' ln p'. *)
  assert (Col_ineq : forall t, In t l ->
            p' t * ln (p' t) <= sum l (fun s => W s t * (p s * ln (p s)))).
  { intros t It. destruct (Req_dec (p' t) 0) as [Z|Z].
    - assert (Each : forall s, In s l -> p s * W s t = 0).
      { apply sum_nonneg_zero; [intros s Is; apply Rmult_le_pos; auto|exact Z]. }
      rewrite (sum_ext l _ (fun _ => 0)), sum_zero, Z; [lra|].
      intros s Is. specialize (Each s Is).
      replace (W s t * (p s * ln (p s))) with ((p s * W s t) * ln (p s)) by ring.
      rewrite Each. ring.
    - assert (Pp : 0 < p' t) by (pose proof (Np' t It); lra).
      eapply Rle_trans with
        (r2 := sum l (fun s => ln (p' t) * (p s * W s t) - p' t * W s t + p s * W s t)).
      + rewrite sum_plus, sum_minus, sum_scale_l, sum_scale_l, Col by exact It.
        fold (apply l W p t). fold p'. lra.
      + apply sum_le. intros s Is.
        pose proof (tangent (p' t) (p s) (Rlt_le _ _ Pp) (Np s Is) (fun _ => Pp)) as Tg.
        pose proof (Rmult_le_compat_l (W s t) _ _ (NW s t Is It) Tg). lra. }
  unfold H.
  assert (E : sum l (fun t => sum l (fun s => W s t * (p s * ln (p s))))
              = sum l (fun s => p s * ln (p s))).
  { rewrite sum_swap. apply sum_ext. intros s Is.
    rewrite sum_scale_r, Row by exact Is. ring. }
  pose proof (sum_le l _ _ Col_ineq). lra.
Qed.

(* ------------------------------------------------------------------------ *)
(* The count behind the floor, for any environment starting independent.    *)

(* Memory chances pa on la, environment chances q on lb, independent; the pair
   ends in P' with no less uncertainty than it started with, and P' only puts
   chance on environment states that q covers.  Then the memory's loss is at
   most the environment's -sum P'_E ln q - H(q). *)
Lemma memory_loss_bound {A B} (la : list A) (lb : list B) pa q (P' : A * B -> R) :
  distribution la pa -> distribution lb q -> distribution (list_prod la lb) P' ->
  H (list_prod la lb) (prod_dist pa q) <= H (list_prod la lb) P' ->
  (forall b, In b lb -> 0 < margR la P' b -> 0 < q b) ->
  H la pa - H la (margL lb P') <= cross lb (margR la P') q - H lb q.
Proof.
  intros Dpa Dq DP' Hstep Cov.
  rewrite (H_prod la lb pa q Dpa Dq) in Hstep.
  pose proof (subadditivity la lb P' DP') as Sub.
  destruct DP' as [NP' SP'].
  assert (Gq : H lb (margR la P') <= cross lb (margR la P') q).
  { apply gibbs_inequality.
    - intros b Ib. apply sum_nonneg. intros a Ia. apply NP', in_prod_iff; auto.
    - apply Dq.
    - exact Cov.
    - destruct Dq as [_ ->]. unfold margR. rewrite <- sum_swap, <- sum_prod, SP'. lra. }
  lra.
Qed.

(* ------------------------------------------------------------------------ *)
(* The thermal bath.                                                         *)

(* ------------------------------------------------------------------------ *)
(* The thermal bath.                                                         *)

Definition boltzmann {B} (kT : R) (E : B -> R) (b : B) : R := exp (- E b / kT).
Definition partition {B} (lb : list B) (kT : R) (E : B -> R) : R := sum lb (boltzmann kT E).
Definition gibbs {B} (lb : list B) (kT : R) (E : B -> R) (b : B) : R :=
  boltzmann kT E b / partition lb kT E.
Definition mean_energy {B} (lb : list B) (E : B -> R) (p : B -> R) : R :=
  sum lb (fun b => p b * E b).

Lemma partition_pos {B} (lb : list B) kT E : lb <> [] -> 0 < partition lb kT E.
Proof.
  destruct lb as [|b lb]; [contradiction|]. intros _. unfold partition; simpl.
  pose proof (exp_pos (- E b / kT)).
  assert (0 <= sum lb (boltzmann kT E)) by (apply sum_nonneg; intros; apply Rlt_le, exp_pos).
  unfold boltzmann at 1. lra.
Qed.

Lemma gibbs_pos {B} (lb : list B) kT E b : lb <> [] -> 0 < gibbs lb kT E b.
Proof.
  intros N. unfold gibbs. apply Rdiv_lt_0_compat; [apply exp_pos|apply partition_pos, N].
Qed.

Lemma gibbs_distribution {B} (lb : list B) kT E : lb <> [] -> distribution lb (gibbs lb kT E).
Proof.
  intros N. split.
  - intros b _. apply Rlt_le, gibbs_pos, N.
  - unfold gibbs, Rdiv. rewrite sum_scale_r. fold (partition lb kT E).
    pose proof (partition_pos lb kT E N). field. lra.
Qed.

Lemma ln_gibbs {B} (lb : list B) kT E b :
  lb <> [] -> ln (gibbs lb kT E b) = - E b / kT - ln (partition lb kT E).
Proof.
  intros N. pose proof (partition_pos lb kT E N). unfold gibbs, Rdiv at 1. unfold boltzmann at 1.
  rewrite ln_mult, ln_Rinv, ln_exp by (try apply exp_pos; try apply Rinv_0_lt_compat; lra).
  ring.
Qed.

(* - sum p ln gibbs = (mean energy of p) / kT + ln Z. *)
Lemma cross_gibbs {B} (lb : list B) kT E p :
  lb <> [] -> kT <> 0 -> sum lb p = 1 ->
  cross lb p (gibbs lb kT E) = mean_energy lb E p / kT + ln (partition lb kT E).
Proof.
  intros N K S. unfold cross, mean_energy.
  rewrite (sum_ext lb _ (fun b => (- ln (partition lb kT E)) * p b - / kT * (p b * E b))).
  - rewrite sum_minus, sum_scale_l, sum_scale_l, S. field. exact K.
  - intros b _. rewrite ln_gibbs by exact N. field. exact K.
Qed.

(* A loss bounded by the bath's -sum Q ln gibbs - H(gibbs) is at most its
   mean energy gain over kT. *)
Lemma thermal_floor {B} (lb : list B) k T E Q loss :
  0 < k -> 0 < T -> lb <> [] -> sum lb Q = 1 ->
  loss <= cross lb Q (gibbs lb (k * T) E) - H lb (gibbs lb (k * T) E) ->
  k * T * loss <= mean_energy lb E Q - mean_energy lb E (gibbs lb (k * T) E).
Proof.
  intros K Tp N S L.
  assert (KT : 0 < k * T) by (apply Rmult_lt_0_compat; lra).
  unfold H in L. fold (cross lb (gibbs lb (k * T) E) (gibbs lb (k * T) E)) in L.
  rewrite (cross_gibbs lb _ E Q), (cross_gibbs lb _ E (gibbs lb (k * T) E)) in L
    by (try exact N; try lra; apply gibbs_distribution, N).
  apply Rmult_le_compat_l with (r := k * T) in L; [|lra].
  assert (E1 : k * T * (mean_energy lb E Q / (k * T) + ln (partition lb (k * T) E) -
                 (mean_energy lb E (gibbs lb (k * T) E) / (k * T) + ln (partition lb (k * T) E)))
               = mean_energy lb E Q - mean_energy lb E (gibbs lb (k * T) E)) by (field; lra).
  lra.
Qed.

Lemma margR_distribution {A B} (la : list A) (lb : list B) P :
  distribution (list_prod la lb) P -> distribution lb (margR la P).
Proof.
  intros [N S]. split.
  - intros b Ib. apply sum_nonneg. intros a Ia. apply N, in_prod_iff; auto.
  - unfold margR. rewrite <- sum_swap, <- sum_prod. exact S.
Qed.

(* Steps that lose no distinctions keep the chances a distribution and keep
   the uncertainty exactly. *)
Lemma bijection_step {S} (X : list S) (f : S -> S) (P0 P' : S -> R) :
  NoDup X -> (forall s, In s X -> In (f s) X) ->
  (forall s t, In s X -> In t X -> f s = f t -> s = t) ->
  distribution X P0 -> (forall s, In s X -> P' (f s) = P0 s) ->
  distribution X P' /\ H X P' = H X P0.
Proof.
  intros ND Into Inj [N0 S0] Push. split; [split|].
  - intros t It. destruct (bijection_onto f X ND Into Inj t It) as [s [Is <-]].
    rewrite Push by exact Is. auto.
  - rewrite (sum_reindex f X P' ND Into Inj). rewrite <- S0. apply sum_ext. exact Push.
  - unfold H. f_equal. rewrite (sum_reindex f X _ ND Into Inj). apply sum_ext.
    intros s Is. rewrite Push by exact Is. reflexivity.
Qed.

(* ------------------------------------------------------------------------ *)
(* The heat floor with no driver.                                            *)

(* Any step that leaves the pair a distribution with no less uncertainty. *)
Lemma pair_floor {A B} (LM : list A) (LB : list B) k T E pM (P' : A * B -> R) :
  0 < k -> 0 < T -> LB <> [] -> distribution LM pM ->
  distribution (list_prod LM LB) P' ->
  H (list_prod LM LB) (prod_dist pM (gibbs LB (k * T) E)) <= H (list_prod LM LB) P' ->
  k * T * (H LM pM - H LM (margL LB P'))
    <= mean_energy LB E (margR LM P') - mean_energy LB E (gibbs LB (k * T) E).
Proof.
  intros K Tp N DM DP Step.
  apply thermal_floor; try assumption.
  - apply (margR_distribution LM LB P' DP).
  - apply memory_loss_bound; try assumption.
    + apply gibbs_distribution, N.
    + intros b _ _. apply gibbs_pos, N.
Qed.

Theorem heat_floor_doubly_stochastic {A B} (LM : list A) (LB : list B) (k T : R)
    (E : B -> R) (pM : A -> R) (W : A * B -> A * B -> R) :
  0 < k -> 0 < T -> LB <> [] -> distribution LM pM ->
  doubly_stochastic (list_prod LM LB) W ->
  let P' := apply (list_prod LM LB) W (prod_dist pM (gibbs LB (k * T) E)) in
  k * T * (H LM pM - H LM (margL LB P'))
    <= mean_energy LB E (margR LM P') - mean_energy LB E (gibbs LB (k * T) E).
Proof.
  intros K Tp N DM DS P'.
  assert (D0 := prod_distribution LM LB pM _ DM (gibbs_distribution LB (k * T) E N)).
  apply pair_floor; try assumption.
  - apply apply_distribution; assumption.
  - apply ds_entropy; [exact DS|apply D0].
Qed.

Theorem heat_floor_bijection {A B} (LM : list A) (LB : list B) (k T : R)
    (E : B -> R) (pM : A -> R) (f : A * B -> A * B) (P' : A * B -> R) :
  0 < k -> 0 < T -> LB <> [] -> NoDup LM -> NoDup LB -> distribution LM pM ->
  (forall s, In s (list_prod LM LB) -> In (f s) (list_prod LM LB)) ->
  (forall s t, In s (list_prod LM LB) -> In t (list_prod LM LB) -> f s = f t -> s = t) ->
  (forall s, In s (list_prod LM LB) -> P' (f s) = prod_dist pM (gibbs LB (k * T) E) s) ->
  k * T * (H LM pM - H LM (margL LB P'))
    <= mean_energy LB E (margR LM P') - mean_energy LB E (gibbs LB (k * T) E).
Proof.
  intros K Tp N NM NB DM Into Inj Push.
  assert (D0 := prod_distribution LM LB pM _ DM (gibbs_distribution LB (k * T) E N)).
  destruct (bijection_step _ f _ P' (nodup_list_prod LM LB NM NB) Into Inj D0 Push) as [DP HP].
  apply pair_floor; try assumption. lra.
Qed.

(* ------------------------------------------------------------------------ *)
(* The heat floor with a driver.                                             *)

(* Whole states are (memory, (bath, driver)). *)
Definition mem_after {A B D} (LB : list B) (LD : list D) (P : A * (B * D) -> R) (m : A) : R :=
  sum LB (fun b => sum LD (fun d => P (m, (b, d)))).
Definition bath_after {A B D} (LM : list A) (LD : list D) (P : A * (B * D) -> R) (b : B) : R :=
  sum LM (fun m => sum LD (fun d => P (m, (b, d)))).
Definition drv_after {A B D} (LM : list A) (LB : list B) (P : A * (B * D) -> R) (d : D) : R :=
  sum LM (fun m => sum LB (fun b => P (m, (b, d)))).

(* Any step on the whole that leaves no less uncertainty and gives the
   driver back its starting chances. *)
Lemma driver_floor {A B D} (LM : list A) (LB : list B) (LD : list D) k T E pM r
    (P' : A * (B * D) -> R) :
  0 < k -> 0 < T -> LB <> [] -> distribution LM pM -> distribution LD r ->
  distribution (list_prod LM (list_prod LB LD)) P' ->
  H (list_prod LM (list_prod LB LD)) (prod_dist pM (prod_dist (gibbs LB (k * T) E) r))
    <= H (list_prod LM (list_prod LB LD)) P' ->
  (forall d, In d LD -> drv_after LM LB P' d = r d) ->
  k * T * (H LM pM - H LM (mem_after LB LD P'))
    <= mean_energy LB E (bath_after LM LD P') - mean_energy LB E (gibbs LB (k * T) E).
Proof.
  intros K Tp N DM Dr DP Step Back.
  set (g := gibbs LB (k * T) E) in *.
  assert (Dg : distribution LB g) by apply gibbs_distribution, N.
  assert (Gp : forall b, 0 < g b) by (intros b; apply gibbs_pos, N).
  set (Q := margR LM P').
  assert (NQ : forall s, In s (list_prod LB LD) -> 0 <= Q s).
  { apply (margR_distribution LM _ P' DP). }
  assert (QB : forall b, margL LD Q b = bath_after LM LD P' b).
  { intros b. unfold margL, Q, margR, bath_after. apply sum_swap. }
  assert (QD : forall d, margR LB Q d = drv_after LM LB P' d).
  { intros d. unfold Q, margR, drv_after. apply sum_swap. }
  assert (Cov : forall b d, In b LB -> In d LD -> 0 < Q (b, d) -> 0 < g b /\ 0 < r d).
  { intros b d Ib Id Qp. split; [apply Gp|]. rewrite <- (Back d Id), <- QD.
    eapply Rlt_le_trans; [exact Qp|]. apply (sum_term_le LB (fun b => Q (b, d))); auto.
    intros y Iy. apply NQ, in_prod_iff; auto. }
  apply thermal_floor; try assumption.
  - unfold bath_after. rewrite <- sum_swap.
    rewrite (sum_ext LM _ (fun m => sum (list_prod LB LD) (fun e => P' (m, e))))
      by (intros m _; symmetry; apply (sum_prod LB LD (fun e => P' (m, e)))).
    rewrite <- sum_prod. apply DP.
  - pose proof (memory_loss_bound LM (list_prod LB LD) pM (prod_dist g r) P' DM
                  (prod_distribution LB LD g r Dg Dr) DP Step) as M.
    fold Q in M.
    rewrite (H_ext LM (margL (list_prod LB LD) P') (mem_after LB LD P')) in M
      by (intros m _; unfold margL, mem_after; rewrite sum_prod; reflexivity).
    rewrite (H_prod LB LD g r Dg Dr) in M.
    rewrite (cross_prod_split LB LD Q g r NQ Cov) in M.
    rewrite (cross_ext LB (margL LD Q) (bath_after LM LD P')) in M by (intros b _; apply QB).
    rewrite (cross_ext LD (margR LB Q) r) in M by (intros d Id; rewrite QD; apply Back, Id).
    assert (CR : cross LD r r = H LD r) by reflexivity.
    assert (Hcov : forall s, In s (list_prod LB LD) -> 0 < Q s -> 0 < prod_dist g r s).
    { intros [b d] I Qp. apply in_prod_iff in I as [Ib Id].
      destruct (Cov b d Ib Id Qp). unfold prod_dist; simpl. apply Rmult_lt_0_compat; auto. }
    specialize (M Hcov). change (gibbs LB (k * T) E) with g. lra.
Qed.

Theorem heat_floor_driver_doubly_stochastic {A B D} (LM : list A) (LB : list B) (LD : list D)
    (k T : R) (E : B -> R) (pM : A -> R) (r : D -> R)
    (W : A * (B * D) -> A * (B * D) -> R) :
  0 < k -> 0 < T -> LB <> [] -> NoDup LD -> distribution LM pM -> distribution LD r ->
  doubly_stochastic (list_prod LM (list_prod LB LD)) W ->
  (forall s t, In s (list_prod LM (list_prod LB LD)) -> In t (list_prod LM (list_prod LB LD)) ->
     snd (snd s) <> snd (snd t) -> W s t = 0) ->
  let P' := apply (list_prod LM (list_prod LB LD)) W
                  (prod_dist pM (prod_dist (gibbs LB (k * T) E) r)) in
  k * T * (H LM pM - H LM (mem_after LB LD P'))
    <= mean_energy LB E (bath_after LM LD P') - mean_energy LB E (gibbs LB (k * T) E).
Proof.
  intros K Tp N ND DM Dr DS Keep P'.
  set (Y := list_prod LM (list_prod LB LD)) in *.
  set (P0 := prod_dist pM (prod_dist (gibbs LB (k * T) E) r)) in *.
  assert (Dg := gibbs_distribution LB (k * T) E N).
  assert (D0 : distribution Y P0)
    by (apply prod_distribution; [exact DM|apply prod_distribution; assumption]).
  assert (InY : forall m b d, In m LM -> In b LB -> In d LD -> In (m, (b, d)) Y).
  { intros m b d Im Ib Id. apply in_prod_iff. split; [exact Im|apply in_prod_iff; auto]. }
  apply (driver_floor LM LB LD k T E pM r); try assumption.
  - apply apply_distribution; assumption.
  - apply ds_entropy; [exact DS|apply D0].
  - intros d Id. destruct DS as [_ [Row _]].
    (* The weight a start sends to finishes with driver d. *)
    set (c := fun s => sum LM (fun m => sum LB (fun b => W s (m, (b, d))))).
    assert (C1 : forall m0 b0, In m0 LM -> In b0 LB -> c (m0, (b0, d)) = 1).
    { intros m0 b0 Im0 Ib0. rewrite <- (Row (m0, (b0, d))) by auto.
      unfold c, Y. rewrite sum_prod. apply sum_ext. intros m Im.
      rewrite sum_prod. apply sum_ext. intros b Ib.
      symmetry. apply (sum_single LD (fun d0 => W (m0, (b0, d)) (m, (b, d0))) d ND Id).
      intros d' Id' Nd. apply Keep; simpl; auto. }
    assert (C0 : forall m0 b0 d0, In m0 LM -> In b0 LB -> In d0 LD -> d0 <> d ->
                 c (m0, (b0, d0)) = 0).
    { intros m0 b0 d0 Im0 Ib0 Id0 Nd. unfold c.
      rewrite (sum_ext LM _ (fun _ => 0)); [apply sum_zero|]. intros m Im.
      rewrite (sum_ext LB _ (fun _ => 0)); [apply sum_zero|]. intros b Ib.
      apply Keep; auto. }
    unfold drv_after, P', apply.
    rewrite (sum_ext LM _ (fun m => sum Y (fun s => sum LB (fun b => P0 s * W s (m, (b, d))))))
      by (intros m _; apply sum_swap).
    rewrite sum_swap.
    rewrite (sum_ext Y _ (fun s => P0 s * c s))
      by (intros s _; unfold c; rewrite <- sum_scale_l; apply sum_ext; intros m _;
          rewrite <- sum_scale_l; reflexivity).
    unfold Y. rewrite sum_prod.
    rewrite (sum_ext LM _ (fun m0 => sum LB (fun b0 => P0 (m0, (b0, d))))).
    + unfold P0, prod_dist; simpl.
      rewrite (sum_ext LM _ (fun m0 => pM m0 * (sum LB (gibbs LB (k * T) E) * r d)))
        by (intros m0 _; rewrite sum_scale_l, sum_scale_r; reflexivity).
      rewrite sum_scale_r. destruct DM as [_ ->]. destruct Dg as [_ ->]. ring.
    + intros m0 Im0. rewrite sum_prod. apply sum_ext. intros b0 Ib0.
      rewrite (sum_single LD _ d ND Id).
      * simpl. rewrite C1 by auto. ring.
      * intros d0 Id0 Nd. simpl. rewrite C0 by auto. ring.
Qed.

Theorem heat_floor_driver_bijection {A B D} (LM : list A) (LB : list B) (LD : list D)
    (k T : R) (E : B -> R) (pM : A -> R) (r : D -> R)
    (F : A * (B * D) -> A * (B * D)) (P' : A * (B * D) -> R) :
  0 < k -> 0 < T -> LB <> [] -> NoDup LM -> NoDup LB -> NoDup LD ->
  distribution LM pM -> distribution LD r ->
  (forall s, In s (list_prod LM (list_prod LB LD)) -> In (F s) (list_prod LM (list_prod LB LD))) ->
  (forall s t, In s (list_prod LM (list_prod LB LD)) -> In t (list_prod LM (list_prod LB LD)) ->
     F s = F t -> s = t) ->
  (forall s, In s (list_prod LM (list_prod LB LD)) -> snd (snd (F s)) = snd (snd s)) ->
  (forall s, In s (list_prod LM (list_prod LB LD)) ->
     P' (F s) = prod_dist pM (prod_dist (gibbs LB (k * T) E) r) s) ->
  k * T * (H LM pM - H LM (mem_after LB LD P'))
    <= mean_energy LB E (bath_after LM LD P') - mean_energy LB E (gibbs LB (k * T) E).
Proof.
  intros K Tp N NM NB ND DM Dr Into Inj Keep Push.
  set (Y := list_prod LM (list_prod LB LD)) in *.
  set (P0 := prod_dist pM (prod_dist (gibbs LB (k * T) E) r)) in *.
  assert (Dg := gibbs_distribution LB (k * T) E N).
  assert (D0 : distribution Y P0)
    by (apply prod_distribution; [exact DM|apply prod_distribution; assumption]).
  assert (NY : NoDup Y) by (apply nodup_list_prod; [|apply nodup_list_prod]; assumption).
  destruct (bijection_step Y F P0 P' NY Into Inj D0 Push) as [DP HP].
  apply (driver_floor LM LB LD k T E pM r); try assumption.
  { unfold Y, P0 in HP. rewrite HP. apply Rle_refl. }
  intros d Id.
  (* For the fixed driver state d, the pair moves by a one-to-one map fd. *)
  set (X := list_prod LM LB).
  set (fd := fun x : A * B => (fst (F (fst x, (snd x, d))), fst (snd (F (fst x, (snd x, d)))))).
  assert (InY : forall x, In x X -> In (fst x, (snd x, d)) Y).
  { intros [m b] I. apply in_prod_iff in I as [Im Ib]. apply in_prod_iff.
    split; [exact Im|apply in_prod_iff; auto]. }
  assert (Shape : forall x, In x X -> F (fst x, (snd x, d)) = (fst (fd x), (snd (fd x), d))).
  { intros x I. pose proof (Keep _ (InY x I)) as Kd. simpl in Kd. unfold fd; simpl.
    destruct (F (fst x, (snd x, d))) as [m' [b' d']]. simpl in *. subst. reflexivity. }
  assert (IntoX : forall x, In x X -> In (fd x) X).
  { intros x I. pose proof (Into _ (InY x I)) as IF. rewrite (Shape x I) in IF.
    apply in_prod_iff in IF as [Im IF]. apply in_prod_iff in IF as [Ib _].
    destruct (fd x). apply in_prod_iff. auto. }
  assert (InjX : forall x y, In x X -> In y X -> fd x = fd y -> x = y).
  { intros x y Ix Iy Exy. pose proof (Inj _ _ (InY x Ix) (InY y Iy)) as I.
    rewrite (Shape x Ix), (Shape y Iy), Exy in I. specialize (I eq_refl).
    destruct x, y. simpl in I. inversion I. reflexivity. }
  unfold drv_after.
  transitivity (sum X (fun x => P' (fst x, (snd x, d)))); [unfold X; rewrite sum_prod; reflexivity|].
  rewrite (sum_reindex fd X _ (nodup_list_prod LM LB NM NB) IntoX InjX).
  rewrite (sum_ext X _ (fun x => P0 (fst x, (snd x, d)))).
  - unfold X. rewrite sum_prod. unfold P0, prod_dist; simpl.
    rewrite (sum_ext LM _ (fun m0 => pM m0 * (sum LB (gibbs LB (k * T) E) * r d)))
      by (intros m0 _; rewrite sum_scale_l, sum_scale_r; reflexivity).
    rewrite sum_scale_r. destruct DM as [_ ->]. destruct Dg as [_ ->]. ring.
  - intros x I. destruct (fd x) as [m' b'] eqn:Ef. simpl.
    rewrite <- (Push _ (InY x I)), (Shape x I), Ef. reflexivity.
Qed.

(* Count the memory settings with positive probability, even when
   the driver itself has zero probability on some of its settings. *)
Definition lit (x : R) := if Rlt_dec 0 x then 1 else 0.
Definition support {A} (l : list A) (p : A -> R) := sum l (fun x => lit (p x)).

Lemma support_count {A} (l : list A) p :
    support l p = INR (length (filter (fun x => if Rlt_dec 0 (p x) then true else false) l)).
Proof.
  unfold support, lit. induction l as [|x l ih]; [reflexivity|].
  cbn [sum filter]. destruct (Rlt_dec 0 (p x)); rewrite ih; cbn [length]; [rewrite S_INR|]; lra.
Qed.

Lemma lit_product x y : 0 <= x -> 0 <= y -> lit (x*y) = lit x * lit y.
Proof.
  intros hx hy. unfold lit. destruct (Rlt_dec 0 (x*y)), (Rlt_dec 0 x), (Rlt_dec 0 y); nra.
Qed.

Lemma support_pos {A} (l : list A) p : distribution l p -> 0 < support l p.
Proof.
  intros [n e]. unfold support.
  assert (z : forall x, In x l -> 0 <= lit (p x)).
  { intros. unfold lit. destruct Rlt_dec; lra. }
  pose proof (sum_nonneg _ _ z) as bound.
  destruct (Req_dec (sum l (fun x => lit (p x))) 0) as [zero|ne]; [|lra].
  assert (h : sum l p = sum l (fun _ => 0)).
  { apply sum_ext. intros x hx. specialize (n x hx).
    pose proof (sum_nonneg_zero _ _ z zero x hx) as off.
    unfold lit in off. destruct Rlt_dec; lra. }
  rewrite sum_zero in h. lra.
Qed.

(* Each positive start sends a whole row into the allowed columns. *)
Lemma column_budget {A} (l : list A) (W : A -> A -> R) a b :
    doubly_stochastic l W ->
    (forall x y, In x l -> In y l -> 0 < W x y -> a x <= b y) ->
    sum l a <= sum l b.
Proof.
  intros [nonneg [rows cols]] arrow.
  apply Rle_trans with (sum l (fun x => sum l (fun y => a x * W x y))).
  - apply Req_le, sum_ext. intros x hx. rewrite sum_scale_l, rows by assumption. ring.
  - rewrite sum_swap. apply sum_le. intros y hy.
    apply Rle_trans with (sum l (fun x => b y * W x y)).
    + apply sum_le. intros x hx. destruct (Rlt_dec 0 (W x y)) as [pos|zero].
      * apply Rmult_le_compat_r; [lra|auto].
      * assert (zz : W x y = 0) by (specialize (nonneg x y hx hy); lra). rewrite zz. lra.
    + rewrite sum_scale_l, cols by assumption. lra.
Qed.

Theorem memory_support {A B} (la : list A) (lb : list B) p q W :
    distribution la p -> distribution lb q ->
    doubly_stochastic (list_prod la lb) W ->
    (forall s t, In s (list_prod la lb) -> In t (list_prod la lb) ->
       0 < W s t -> 0 < q (snd s) -> 0 < q (snd t)) ->
    let final := apply (list_prod la lb) W (prod_dist p q) in
    support la p <= support la (margL lb final).
Proof.
  intros dp dq ds stay final. set (l := list_prod la lb).
  assert (start := prod_distribution la lb p q dp dq).
  assert (finish : distribution l final) by (apply apply_distribution; assumption).
  apply Rmult_le_reg_r with (support lb q); [now apply support_pos|].
  unfold support. rewrite <- !sum_scale_r.
  assert (factor : forall u : A -> R,
      sum la (fun x => u x * sum lb (fun y => lit (q y))) =
      sum l (fun s => u (fst s) * lit (q (snd s)))).
  { intro u. unfold l. rewrite sum_prod. apply sum_ext. intros x _. rewrite <- sum_scale_l. reflexivity. }
  rewrite !factor. apply (column_budget _ W _ _ ds).
  intros [x y] [u v] i j edge. cbn [fst snd].
  assert (iy := i). assert (jv := j).
  apply in_prod_iff in iy as [ix iy]. apply in_prod_iff in jv as [ju jv].
  rewrite <- lit_product by (first [apply (proj1 dp) | apply (proj1 dq)]; auto).
  unfold lit. destruct (Rlt_dec 0 (p x * q y)) as [on|off].
  - assert (dest : 0 < q v).
    { apply (stay (x,y) (u,v) i j edge). simpl. pose proof (proj1 dp _ ix). nra. }
    assert (pos : 0 < final (u,v)).
    { apply Rlt_le_trans with (prod_dist p q (x,y) * W (x,y) (u,v)).
      - apply Rmult_lt_0_compat; assumption.
      - apply (sum_term_le l (fun s => prod_dist p q s * W s (u,v)) (x,y)); [|exact i]. intros s hs.
        apply Rmult_le_pos; [now apply (proj1 start)|now apply (proj1 ds)]. }
    assert (mem : 0 < margL lb final u).
    { apply Rlt_le_trans with (final (u,v)); [assumption|].
      apply (sum_term_le lb (fun b => final (u,b)) v); [|assumption].
      intros b ib. apply (proj1 finish), in_prod_iff. auto. }
    destruct Rlt_dec, Rlt_dec; lra.
  - destruct Rlt_dec, Rlt_dec; lra.
Qed.

Theorem bath_support {A B} (la : list A) (lb : list B) p kT E W :
    distribution la p -> lb <> [] -> doubly_stochastic (list_prod la lb) W ->
    support la p <= support la (margL lb (apply (list_prod la lb) W
      (prod_dist p (gibbs lb kT E)))).
Proof.
  intros dp ne ds. apply memory_support; auto using gibbs_distribution.
  intros. apply gibbs_pos. assumption.
Qed.

Theorem driver_support {A B D} (la : list A) (lb : list B) (ld : list D) p r kT E W :
    distribution la p -> lb <> [] -> distribution ld r ->
    doubly_stochastic (list_prod la (list_prod lb ld)) W ->
    (forall s t, In s (list_prod la (list_prod lb ld)) ->
       In t (list_prod la (list_prod lb ld)) ->
       snd (snd s) <> snd (snd t) -> W s t = 0) ->
    let final := apply (list_prod la (list_prod lb ld)) W
      (prod_dist p (prod_dist (gibbs lb kT E) r)) in
    support la p <= support la (mem_after lb ld final).
Proof.
  intros dp ne dr ds keep final.
  assert (same : support la (mem_after lb ld final) = support la (margL (list_prod lb ld) final)).
  { unfold support, mem_after, margL. apply sum_ext. intros x _. now rewrite sum_prod. }
  rewrite same. apply memory_support; auto using gibbs_distribution, prod_distribution.
  intros [x [b d]] [y [c e]] i j pos. simpl.
  destruct (Classical_Prop.classic (d=e)) as [<-|diff].
  - unfold prod_dist. simpl. pose proof (gibbs_pos lb kT E b ne).
    pose proof (gibbs_pos lb kT E c ne). intro h. apply Rmult_lt_0_compat; nra.
  - pose proof (keep _ _ i j diff). lra.
Qed.

End HeatFloorProof.

Print Assumptions HeatFloorProof.heat_floor_doubly_stochastic.
Print Assumptions HeatFloorProof.heat_floor_bijection.
Print Assumptions HeatFloorProof.heat_floor_driver_doubly_stochastic.
Print Assumptions HeatFloorProof.heat_floor_driver_bijection.
