(* SCOPE NOTE: standalone proof scope.  A check written beside the book: it
   uses only the Coq standard library and does not import the foundation
   chain. *)
(** The algebra behind "one tick takes at least 4p(1-p) of the coherence".

   Collision weight.  One tick of dephasing at chance p multiplies the block of the state between
   two qubit strings at Hamming distance d by q^d, q = 1 - 2p.  The collision-weight coherence is
   the sum of the squared sizes w >= 0 of the off-diagonal blocks (d >= 1).  So before the tick it
   is  sum w,  after the tick it is  sum w * (q^d)^2.

   Shown here, for a finite list of blocks (w, d):
     tick_keeps_at_most   after <= q^2 * before                         (|q| <= 1, every d >= 1)
     tick_takes_share     before - after >= 4p(1-p) * before            (0 <= p <= 1)
     tick_exact_dist1     after = q^2 * before when every d = 1
     tick_equality_only   if 0 < q^2 < 1 and after = q^2 * before, every block with d >= 2 has w = 0
   and the hinge of the entropy version:
     even_convex_mono                    an even convex function on the line is nondecreasing on [0, oo);
     even_convex_mono_interval           the same on (-c, c), the form the proof uses;
     even_strict_convex_incr_interval    even and strictly convex on (-c, c): strictly increasing on [0, c).

   Coq 8.18, standard library only. *)

Require Import Reals List Lra Lia.
Import ListNotations.
Open Scope R_scope.

Definition block := (R * nat)%type.

Fixpoint before (l : list block) : R :=
  match l with
  | [] => 0
  | (w, _) :: t => w + before t
  end.

Fixpoint after (q : R) (l : list block) : R :=
  match l with
  | [] => 0
  | (w, d) :: t => w * (q ^ d * q ^ d) + after q t
  end.

Definition good (l : list block) : Prop :=
  Forall (fun b => 0 <= fst b /\ (1 <= snd b)%nat) l.

Lemma sq_le_1 : forall q, -1 <= q <= 1 -> 0 <= q * q <= 1.
Proof. intros q H. split; nra. Qed.

Lemma pow_sq_le : forall q d, -1 <= q <= 1 -> (1 <= d)%nat ->
  0 <= q ^ d * q ^ d <= q * q.
Proof.
  intros q d Hq Hd.
  destruct d as [|d]; [lia|].
  clear Hd. induction d as [|d IH].
  - simpl. split; nra.
  - assert (Hs := sq_le_1 q Hq).
    replace (q ^ S (S d) * q ^ S (S d)) with ((q * q) * (q ^ S d * q ^ S d)) by (simpl; ring).
    split; nra.
Qed.

Theorem tick_keeps_at_most : forall q l, -1 <= q <= 1 -> good l ->
  after q l <= q * q * before l.
Proof.
  intros q l Hq Hl. induction Hl as [|[w d] t [Hw Hd] Ht IH]; simpl in *.
  - lra.
  - assert (H := pow_sq_le q d Hq Hd). nra.
Qed.

Lemma before_nonneg : forall l, good l -> 0 <= before l.
Proof.
  intros l Hl. induction Hl as [|[w d] t [Hw Hd] Ht IH]; simpl in *; lra.
Qed.

Theorem tick_takes_share : forall p l, 0 <= p <= 1 -> good l ->
  before l - after (1 - 2 * p) l >= 4 * p * (1 - p) * before l.
Proof.
  intros p l Hp Hl.
  assert (Hq : -1 <= 1 - 2 * p <= 1) by lra.
  assert (H := tick_keeps_at_most (1 - 2 * p) l Hq Hl).
  nra.
Qed.

Theorem tick_exact_dist1 : forall q l, Forall (fun b : block => snd b = 1%nat) l ->
  after q l = q * q * before l.
Proof.
  intros q l Hl. induction Hl as [|[w d] t Hd Ht IH]; simpl in *.
  - ring.
  - subst d. rewrite IH. simpl. ring.
Qed.

Lemma pow_sq_lt : forall q d, 0 < q * q < 1 -> (2 <= d)%nat ->
  q ^ d * q ^ d < q * q.
Proof.
  intros q d Hq Hd.
  destruct d as [|[|d]]; try lia.
  assert (Hq1 : -1 <= q <= 1) by nra.
  assert (H := pow_sq_le q (S d) Hq1 ltac:(lia)).
  replace (q ^ S (S d) * q ^ S (S d)) with ((q * q) * (q ^ S d * q ^ S d)) by (simpl; ring).
  nra.
Qed.

Theorem tick_equality_only : forall q l, 0 < q * q < 1 -> good l ->
  after q l = q * q * before l ->
  Forall (fun b : block => (2 <= snd b)%nat -> fst b = 0) l.
Proof.
  intros q l Hq Hl. induction Hl as [|[w d] t [Hw Hd] Ht IH]; simpl in *; intro Heq.
  - constructor.
  - assert (Hq1 : -1 <= q <= 1) by nra.
    assert (Ht' := tick_keeps_at_most q t Hq1 Ht).
    assert (Hp := pow_sq_le q d Hq1 Hd).
    assert (Hwd : w * (q ^ d * q ^ d) <= w * (q * q)) by nra.
    assert (E1 : after q t = q * q * before t) by nra.
    assert (E2 : w * (q ^ d * q ^ d) = w * (q * q)) by nra.
    constructor.
    + simpl. intro H2. assert (Hlt := pow_sq_lt q d Hq H2). nra.
    + apply IH. exact E1.
Qed.

(* 1 - (1-2p)^2 = 4p(1-p): the share is the same for p and 1 - p. *)
Lemma share_identity : forall p, 1 - (1 - 2 * p) * (1 - 2 * p) = 4 * p * (1 - p).
Proof. intro p. ring. Qed.

Lemma share_symmetric : forall p, 4 * p * (1 - p) = 4 * (1 - p) * (1 - (1 - p)).
Proof. intro p. ring. Qed.

(* The proved share 2p' is never more than 4p(1-p), p' = min(p, 1-p). *)
Lemma share_improves : forall p, 0 <= p <= 1 -> 2 * Rmin p (1 - p) <= 4 * p * (1 - p).
Proof.
  intros p Hp. unfold Rmin. destruct (Rle_dec p (1 - p)); nra.
Qed.

(* The hinge of the entropy version: the second derivative k(s) of the relative entropy along the
   segment is even and convex, hence nondecreasing on [0, oo). *)
Theorem even_convex_mono : forall k : R -> R,
  (forall s, k (- s) = k s) ->
  (forall x y t, 0 <= t <= 1 -> k (t * x + (1 - t) * y) <= t * k x + (1 - t) * k y) ->
  forall a b, 0 <= a <= b -> k a <= k b.
Proof.
  intros k Heven Hconv a b [Ha Hab].
  destruct (Req_dec b 0) as [Hb0|Hb0].
  - assert (a = 0) by lra. subst. lra.
  - assert (Hb : 0 < b) by lra.
    set (t := (a + b) / (2 * b)).
    assert (Ht : 0 <= t <= 1).
    { unfold t. split.
      - apply Rmult_le_reg_r with (2 * b); [lra|]. field_simplify; lra.
      - apply Rmult_le_reg_r with (2 * b); [lra|]. field_simplify; lra. }
    assert (Ea : a = t * b + (1 - t) * (- b)).
    { unfold t. field. lra. }
    assert (H := Hconv b (- b) t Ht).
    rewrite <- Ea in H. rewrite Heven in H. lra.
Qed.

(* The same on an open interval (-c, c), which is how it is used: k(s) is defined and convex only for
   |s| < 1, and when rho is singular k grows without bound as s -> 1, so k need not extend to a convex
   function on the whole line. *)
Theorem even_convex_mono_interval : forall (c : R) (k : R -> R),
  (forall s, - c < s < c -> k (- s) = k s) ->
  (forall x y t, - c < x < c -> - c < y < c -> 0 <= t <= 1 ->
     k (t * x + (1 - t) * y) <= t * k x + (1 - t) * k y) ->
  forall a b, 0 <= a <= b -> b < c -> k a <= k b.
Proof.
  intros c k Heven Hconv a b [Ha Hab] Hbc.
  destruct (Req_dec b 0) as [Hb0|Hb0].
  - assert (a = 0) by lra. subst. lra.
  - assert (Hb : 0 < b) by lra.
    set (t := (a + b) / (2 * b)).
    assert (Ht : 0 <= t <= 1).
    { unfold t. split.
      - apply Rmult_le_reg_r with (2 * b); [lra|]. field_simplify; lra.
      - apply Rmult_le_reg_r with (2 * b); [lra|]. field_simplify; lra. }
    assert (Ea : a = t * b + (1 - t) * (- b)).
    { unfold t. field. lra. }
    assert (H := Hconv b (- b) t ltac:(lra) ltac:(lra) Ht).
    rewrite <- Ea in H. rewrite (Heven b ltac:(lra)) in H. lra.
Qed.

(* Strict version: an even, strictly convex k on (-c, c) is strictly increasing on [0, c).  This gives
   the strict inequality D(N_p rho || Pi rho) < (1-2p)^2 D(rho || Pi rho) when 0 < p < 1, p <> 1/2
   and rho has coherence. *)
Theorem even_strict_convex_incr_interval : forall (c : R) (k : R -> R),
  (forall s, - c < s < c -> k (- s) = k s) ->
  (forall x y t, - c < x < c -> - c < y < c -> x <> y -> 0 < t < 1 ->
     k (t * x + (1 - t) * y) < t * k x + (1 - t) * k y) ->
  forall a b, 0 <= a < b -> b < c -> k a < k b.
Proof.
  intros c k Heven Hconv a b [Ha Hab] Hbc.
  assert (Hb : 0 < b) by lra.
  set (t := (a + b) / (2 * b)).
  assert (Ht : 0 < t < 1).
  { unfold t. split.
    - apply Rmult_lt_reg_r with (2 * b); [lra|]. field_simplify; lra.
    - apply Rmult_lt_reg_r with (2 * b); [lra|]. field_simplify; lra. }
  assert (Ea : a = t * b + (1 - t) * (- b)).
  { unfold t. field. lra. }
  assert (H := Hconv b (- b) t ltac:(lra) ltac:(lra) ltac:(lra) Ht).
  rewrite <- Ea in H. rewrite (Heven b ltac:(lra)) in H. lra.
Qed.

Print Assumptions tick_takes_share.
Print Assumptions tick_equality_only.
Print Assumptions even_convex_mono.
Print Assumptions even_convex_mono_interval.
Print Assumptions even_strict_convex_incr_interval.

From Coq Require Import Reals Lra List.
Local Open Scope R_scope.
Module ResolventModes.
Definition mode q u := q*q*u/(1-q*q*u).
Lemma contraction q u : -1<=q<=1 -> 0<=u<1 -> mode q u<=q*q*mode 1 u.
Proof.
  intros Q U. assert (B:0<=q*q<=1) by nra.
  assert (V:0<1-q*q*u) by nra.
  unfold mode. replace (1*1*u) with u by ring.
  apply (Rmult_le_reg_r (1-q*q*u));[lra|].
  replace (q*q*u/(1-q*q*u)*(1-q*q*u)) with (q*q*u) by (field;lra).
  apply (Rmult_le_reg_r (1-u));[lra|].
  replace (q*q*(u/(1-u))*(1-q*q*u)*(1-u)) with (q*q*u*(1-q*q*u)) by (field;lra).
  assert (q*q*u<=u) by nra. assert (0<=q*q*u) by nra. nra.
Qed.
Fixpoint weighted q (rows:list (R*R)) := match rows with
 | nil=>0 | cons (w,u) rest=>w*mode q u+weighted q rest end.
Theorem spectral_contraction q rows : -1<=q<=1 ->
 Forall (fun row=>0<=fst row /\ 0<=snd row<1) rows ->
 weighted q rows<=q*q*weighted 1 rows.
Proof.
  intros Q H;induction H as [|[w u] rest V H IH];cbn [weighted fst snd] in *; [nra|].
  destruct V as [W U]. pose proof (contraction q u Q U).
  apply Rmult_le_compat_l with (r:=w) in H0;auto. nra.
Qed.
End ResolventModes.
Print Assumptions ResolventModes.spectral_contraction.

From Coq Require Import Reals Lra Lia.
Open Scope R_scope.
Module DephasedDecoder.
(** A column of amplitudes is indexed by the reference basis. *)
Definition amplitude := (R*R)%type.
Definition mass (z:amplitude) := fst z*fst z+snd z*snd z.
Definition re (a b:amplitude) := fst a*fst b-snd a*snd b.
Definition im (a b:amplitude) := fst a*snd b+snd a*fst b.
Fixpoint total (n:nat) (f:nat->R):R :=
 match n with O=>0 | S j=>total j f + f j end.
Definition norm n a:=total n (fun i=>mass(a i)).
Definition diagonal n a b:=(total n (fun i=>re (a i)(b i)),total n (fun i=>im(a i)(b i))).
Lemma norm_nonnegative n a:0<=norm n a.
Proof. unfold norm;induction n;cbn [total];[lra|unfold mass in *;nra]. Qed.
Lemma sum_bound n f g:(forall i,(i<n)%nat -> f i<=g i) -> total n f<=total n g.
Proof. induction n as [|n IHn];cbn [total];intro bound;[lra|]. specialize (IHn ltac:(intros;apply bound;lia));pose proof(bound n ltac:(lia));lra. Qed.
Lemma sum_scale n f c:total n (fun i=>c*f i)=c*total n f.
Proof. induction n;cbn;[ring|rewrite IHn;ring]. Qed.
Lemma residual n a b X r s :
 0<=X*X*norm n b+(r*r+s*s)*norm n a-2*X*(r*fst(diagonal n a b)+s*snd(diagonal n a b)).
Proof.
 unfold norm,diagonal;cbn [fst snd];induction n;cbn [total];[nra|].
 destruct (a n) as [u v],(b n) as [x y];cbn [mass re im fst snd] in *.
 pose proof (Rle_0_sqr (X*x-(r*u+s*v)));pose proof(Rle_0_sqr (X*y-(s*u-r*v)));unfold Rsqr,mass,re,im in *;cbn [fst snd] in *;nra.
Qed.
Lemma zero_diagonal n a b:norm n a=0 -> diagonal n a b=(0,0).
Proof.
 induction n;[reflexivity|];intro zero.
 change (norm n a+mass(a n)=0) in zero. destruct (a n) as [x y] eqn:E;unfold mass in zero;cbn [fst snd] in zero.
 pose proof(norm_nonnegative n a);assert (x=0 /\ y=0) as [-> ->] by nra.
 specialize (IHn ltac:(lra)). unfold diagonal in *;pose proof (f_equal (@fst R R) IHn) as real0;pose proof(f_equal (@snd R R) IHn) as imag0;cbn [fst snd] in real0,imag0.
 cbn [total];rewrite E,real0,imag0;destruct (b n);unfold re,im;cbn [fst snd];f_equal;ring.
Qed.
Lemma product_overlap n a b:mass(diagonal n a b)<=norm n a*norm n b.
Proof.
 destruct (Req_dec (norm n a) 0) as [zero|nonzero].
 - rewrite zero_diagonal by exact zero;rewrite zero;unfold mass;cbn;lra.
 - pose proof(norm_nonnegative n a). set (r:=fst(diagonal n a b));set(s:=snd(diagonal n a b)).
   pose proof(residual n a b (norm n a) r s);fold r s in H0.
   unfold mass;fold r s. apply (Rmult_le_reg_l (norm n a));[lra|nra].
Qed.
(** After complete dephasing, outcome j leaves a reference amplitude
    column a(j). Kraus operator l sends the classical basis vector |j>
    to column b(j,l). A trace-preserving decoder has unit total column
    norm for each j. The j outcomes and l alternatives add incoherently. *)
Definition overlap_numerator d outcomes ops a b :=
 total outcomes (fun j=>total ops (fun l=>mass(diagonal d (a j)(b j l)))).
Lemma branch_bound d outcomes ops a b :
 (forall j,(j<outcomes)%nat -> total ops (fun l=>norm d (b j l))=1) ->
 overlap_numerator d outcomes ops a b<=total outcomes (fun j=>norm d (a j)).
Proof.
 intros channel;apply sum_bound;intros j valid.
 apply Rle_trans with (total ops (fun l=>norm d (a j)*norm d (b j l))).
 - apply sum_bound;intros;apply product_overlap.
 - rewrite sum_scale,channel by exact valid;lra.
Qed.
(** Mixed inputs are finite ensembles. The norm of a component may be
    included in its columns, so overall trace one is the only normalization. *)
Theorem fidelity_after_full_dephasing k n outcomes ops (w:nat->R) a b :
 (forall i,(i<n)%nat -> 0<=w i) ->
 (forall j,(j<outcomes)%nat -> total ops (fun l=>norm (2^k)%nat (b j l))=1) ->
 total n (fun i=>w i*total outcomes (fun j=>norm (2^k)%nat (a i j)))=1 ->
 total n (fun i=>w i*overlap_numerator (2^k)%nat outcomes ops (a i) b)/INR (2^k)%nat
 <=1/INR (2^k)%nat.
Proof.
 intros weights channel trace;apply Rmult_le_compat_r.
 - apply Rlt_le,Rinv_0_lt_compat,lt_0_INR. pose proof(Nat.pow_nonzero 2 k ltac:(lia));lia.
 - rewrite <-trace;apply sum_bound;intros i bound;apply Rmult_le_compat_l;[auto|apply branch_bound;auto].
Qed.
End DephasedDecoder.
Print Assumptions DephasedDecoder.fidelity_after_full_dephasing.

From Coq Require Import Reals Lra Lia.
Local Open Scope R_scope.
Module BinaryRead.
Definition entropy F := -(F*ln F+(1-F)*ln(1-F))/ln 2.
Definition cost F s := -entropy F-(F*ln s+(1-F)*ln(1-s))/ln 2.
(** Exchanging the two output labels leaves binary entropy unchanged. *)
Lemma step_relabel_entropy_invariant F : entropy (1-F) = entropy F.
Proof. unfold entropy; replace (1-(1-F)) with F by ring; rewrite Rplus_comm; reflexivity. Qed.
Lemma positive_base:0<ln 2.
Proof. pose proof ln_lt_2;lra. Qed.
Lemma cost_in_nats F a : ln 2 * cost F a =
 F*(ln F-ln a)+(1-F)*(ln(1-F)-ln(1-a)).
Proof. unfold cost,entropy;field;pose proof positive_base;lra. Qed.
Lemma log_mono x y:0<x<=y -> ln x<=ln y.
Proof. intros [pos le];destruct(Req_dec x y) as [->|N];[lra|apply Rlt_le,ln_increasing;lra]. Qed.
Theorem k_bit_readout k F s:0<=F<=1 -> 0<s<1 -> s<=/(2^k) ->
 INR k*F-entropy F<=cost F s.
Proof.
 intros prob bounds small. assert (pos:0<(2:R)^k) by (apply pow_lt;lra).
 pose proof(log_mono s (/(2^k)) ltac:(lra)) as L;rewrite ln_Rinv,ln_pow in L by lra.
 pose proof(log_mono (1-s) 1 ltac:(lra)) as R;rewrite ln_1 in R.
 unfold cost;apply Rmult_le_reg_r with (ln 2);[apply positive_base|].
 assert (nonzero:ln 2<>0) by (pose proof positive_base;lra).
 replace ((-entropy F-(F*ln s+(1-F)*ln(1-s))/ln 2)*ln 2) with
 (-entropy F*ln 2-F*ln s-(1-F)*ln(1-s)) by (field;auto).
 pose proof (Rmult_le_compat_l F _ _ ltac:(lra) L).
 pose proof (Rmult_le_compat_l (1-F) _ _ ltac:(lra) R);nra.
Qed.
Lemma tangent x:0<x -> ln x<=x-1.
Proof. intro P;pose proof(exp_ineq1_le (ln x));rewrite exp_ln in H by lra;lra. Qed.
Theorem one_bit_readout F s:1/2<=F<=1 -> 0<s<=1/2 -> 1-entropy F<=cost F s.
Proof.
 intros fidelity sep. pose proof(tangent (2*s) ltac:(lra)) as A;pose proof(tangent (2*(1-s)) ltac:(lra)) as B.
 rewrite ln_mult in A,B by lra.
 pose proof(Rmult_le_compat_l F _ _ ltac:(lra) A).
 pose proof(Rmult_le_compat_l (1-F) _ _ ltac:(lra) B).
 assert (weighted:F*(ln 2+ln s)+(1-F)*(ln 2+ln(1-s))<=0) by nra.
 unfold cost;apply Rmult_le_reg_r with (ln 2);[apply positive_base|].
 replace ((-entropy F-(F*ln s+(1-F)*ln(1-s))/ln 2)*ln 2) with
 (-entropy F*ln 2-F*ln s-(1-F)*ln(1-s)) by (field;pose proof positive_base;lra);nra.
Qed.
End BinaryRead.
Print Assumptions BinaryRead.k_bit_readout.
Print Assumptions BinaryRead.one_bit_readout.

Module SeparableReadout.
Import DephasedDecoder BinaryRead.
(** In a finite mixture of product vectors, factors may be subnormalised.
    The sum of their weighted product norms is the trace of the state. *)
Definition test d n weights a b :=
 total n (fun i => weights i * mass (diagonal d (a i) (b i))) / INR d.
Theorem separable_ceiling k n weights a b :
 (forall i,(i<n)%nat -> 0<=weights i) ->
 total n (fun i=>weights i*(norm (2^k)%nat (a i)*norm (2^k)%nat (b i)))=1 ->
 test (2^k)%nat n weights a b<=/(2^k).
Proof.
 intros nonneg trace. unfold test;rewrite pow_INR;replace (INR 2) with (2:R) by (simpl;ring).
 unfold Rdiv;apply Rle_trans with (1 * /(2^k));[|right;ring].
 apply Rmult_le_compat_r;[apply Rlt_le,Rinv_0_lt_compat,pow_lt;lra|].
 rewrite <-trace;apply sum_bound;intros i I;apply Rmult_le_compat_l;[auto|apply product_overlap].
Qed.
Theorem measured_lower_bound k n weights a b F :
 (forall i,(i<n)%nat -> 0<=weights i) ->
 total n (fun i=>weights i*(norm (2^k)%nat (a i)*norm (2^k)%nat (b i)))=1 ->
 0<=F<=1 -> 0<test (2^k)%nat n weights a b<1 ->
 INR k*F-entropy F<=cost F (test (2^k)%nat n weights a b).
Proof. intros;apply k_bit_readout;auto;apply separable_ceiling;auto. Qed.
End SeparableReadout.
Print Assumptions SeparableReadout.measured_lower_bound.
From Coq Require Import Reals List Lra Lia.
Import ListNotations.
Local Open Scope R_scope.
Module EntropySpectrum.
(** A compact path from x log x to zero; zero eigenvalues contribute
    identically zero, including at both endpoints. *)
Definition term x t := x*(ln x-ln(1-t+t*x)).
Definition slope x t := x*(1-x)/(1-t+t*x).
Definition moment (f:R->R) (xs:list R):=fold_right (fun x total=>f x+total) 0 xs.
Definition F xs t := moment (fun x=>term x t) xs.
Definition slope_sum xs t:=moment (fun x=>slope x t) xs.
Definition neg_entropy xs:=moment (fun x=>x*ln x) xs.
Definition mass xs:=moment (fun x=>x) xs.
Definition resolvent xs r:=moment (fun x=>/(x+r)) xs.
Lemma den_positive t x: 0<=t<=1 -> 0<x -> 0<1-t+t*x.
Proof. intros T X;destruct(Req_dec t 1) as [->|neq];[lra|].
 pose proof (Rmult_le_pos _ _ (proj1 T) (Rlt_le _ _ X));lra. Qed.
Lemma term_deriv x t:0<=x -> 0<=t<=1 -> derivable_pt_lim (term x) t (slope x t).
Proof.
 intros X T;destruct(Req_dec x 0) as [->|nz].
 - unfold term,slope. replace (0*(1-0)/(1-t+t*0)) with 0 by (unfold Rdiv;ring).
   eapply derivable_pt_lim_ext with (f:=fct_cte 0);
   [intro;unfold fct_cte;ring|apply derivable_pt_lim_const].
 - assert (D:derivable_pt_lim (fun u=>1-u+u*x) t ((0-1)+(1*x+t*0))).
   { apply derivable_pt_lim_plus;
      [apply derivable_pt_lim_minus;[apply derivable_pt_lim_const|apply derivable_pt_lim_id]|
       apply derivable_pt_lim_mult;[apply derivable_pt_lim_id|apply derivable_pt_lim_const]]. }
   assert (pos:=den_positive t x T ltac:(lra)).
   pose proof(derivable_pt_lim_comp _ _ _ _ _ D (derivable_pt_lim_ln _ pos)) as L.
   pose proof(derivable_pt_lim_minus _ _ t _ _ (derivable_pt_lim_const (ln x) t) L) as A.
   pose proof(derivable_pt_lim_mult _ _ t _ _ (derivable_pt_lim_const x t) A) as V.
   cbv [minus_fct mult_fct comp fct_cte] in V. unfold term,slope.
   replace (x*(1-x)/(1-t+t*x)) with (0*(ln x-ln(1-t+t*x))+x*(0-/ (1-t+t*x)*(0-1+(1*x+t*0)))) by (field;lra).
   exact V.
Qed.
Lemma F_deriv xs t : Forall (Rle 0) xs -> 0<=t<=1 -> derivable_pt_lim (F xs) t (slope_sum xs t).
Proof.
 intros P T;induction P as [|x xs X P IH];[apply derivable_pt_lim_const|].
 apply derivable_pt_lim_plus;[apply term_deriv;auto|exact IH].
Qed.
Lemma at_zero xs:F xs 0=neg_entropy xs.
Proof. induction xs;[reflexivity|];change(term a 0+F xs 0=a*ln a+neg_entropy xs).
 rewrite IHxs;unfold term;replace(1-0+0*a) with 1 by ring;rewrite ln_1;ring. Qed.
Lemma at_one xs:F xs 1=0.
Proof. induction xs;[reflexivity|];change(term a 1+F xs 1=0).
 rewrite IHxs;unfold term;replace(1-1+1*a) with a by ring;ring. Qed.
Lemma slopes xs t r:Forall (Rle 0) xs -> 0<t<1 -> r=(1-t)/t ->
 slope_sum xs t=(INR(length xs)*(1+r)-mass xs-r*(1+r)*resolvent xs r)/t.
Proof.
 intros P T E;assert (rt:r*t=1-t) by (rewrite E;field;lra).
 assert (pos:0<r) by (rewrite E;apply Rdiv_lt_0_compat;lra).
 induction P as [|x xs X P IH];[cbn;unfold Rdiv;ring|].
 change (slope x t+slope_sum xs t=(INR(S(length xs))*(1+r)-(x+mass xs)-r*(1+r)*(/(x+r)+resolvent xs r))/t).
 rewrite S_INR,IH;unfold slope;replace (1-t+t*x) with (t*(x+r)) by nra.
 field_simplify;try lra;nra.
Qed.
Theorem entropy_from_resolvents (a b c:list R) ratio :
 Forall (Rle 0) a -> Forall (Rle 0) b -> Forall (Rle 0) c ->
 length a=length b -> length c=length b -> mass a=mass b -> mass c=mass b ->
 (forall r,0<r -> resolvent a r-resolvent b r<=ratio*(resolvent c r-resolvent b r)) ->
 neg_entropy a-neg_entropy b<=ratio*(neg_entropy c-neg_entropy b).
Proof.
 intros A B C na nc ma mc resol.
 set (f:=fun t=>F a t-F b t-ratio*(F c t-F b t)).
 set (d:=fun t=>slope_sum a t-slope_sum b t-ratio*(slope_sum c t-slope_sum b t)).
 assert (D:forall t,0<=t<=1 -> derivable_pt_lim f t (d t)).
 { intros t T;unfold f,d. eapply derivable_pt_lim_minus;
   [apply derivable_pt_lim_minus;apply F_deriv;auto|].
   apply derivable_pt_lim_scal,derivable_pt_lim_minus;apply F_deriv;auto. }
 destruct (MVT_cor2 f d 0 1 ltac:(lra) D) as [t [eq T]].
 set (r:=(1-t)/t);assert (positive:0<r) by (unfold r;apply Rdiv_lt_0_compat;lra).
 pose proof(resol r positive) as compare.
 assert (nonneg:0<=d t).
 { unfold d;rewrite (slopes a t r A T eq_refl),(slopes b t r B T eq_refl),(slopes c t r C T eq_refl),na,nc,ma,mc.
   apply Rmult_le_reg_r with t;[lra|].
   replace (((INR(length b)*(1+r)-mass b-r*(1+r)*resolvent a r)/t-
             (INR(length b)*(1+r)-mass b-r*(1+r)*resolvent b r)/t-
      ratio*((INR(length b)*(1+r)-mass b-r*(1+r)*resolvent c r)/t-
             (INR(length b)*(1+r)-mass b-r*(1+r)*resolvent b r)/t))*t)
    with ((r*(1+r))*(ratio*(resolvent c r-resolvent b r)-(resolvent a r-resolvent b r))) by (field;lra).
   rewrite Rmult_0_l;apply Rmult_le_pos;[nra|lra]. }
 unfold f in eq;rewrite !at_zero,!at_one in eq;nra.
Qed.
End EntropySpectrum.
Print Assumptions EntropySpectrum.entropy_from_resolvents.

(** Once the inverse-matrix traces have their spectral expansion, the
    proof below covers every probability spectrum, including zero modes. *)
Theorem entropy_of_resolvent_modes a b c q (modes:R->list (R*R)) :
 -1<=q<=1 -> Forall (Rle 0) a -> Forall (Rle 0) b -> Forall (Rle 0) c ->
 length a=length b -> length c=length b ->
 EntropySpectrum.mass a=EntropySpectrum.mass b -> EntropySpectrum.mass c=EntropySpectrum.mass b ->
 (forall r,0<r -> Forall (fun row=>0<=fst row /\ 0<=snd row<1) (modes r)) ->
 (forall r,0<r -> EntropySpectrum.resolvent a r-EntropySpectrum.resolvent b r=
   ResolventModes.weighted q (modes r)) ->
 (forall r,0<r -> EntropySpectrum.resolvent c r-EntropySpectrum.resolvent b r=
   ResolventModes.weighted 1 (modes r)) ->
 EntropySpectrum.neg_entropy a-EntropySpectrum.neg_entropy b<=
 q*q*(EntropySpectrum.neg_entropy c-EntropySpectrum.neg_entropy b).
Proof.
 intros Q A B C L N M K good first last;apply EntropySpectrum.entropy_from_resolvents;auto.
 intros r pos;rewrite first,last by auto;apply ResolventModes.spectral_contraction;auto.
Qed.
Print Assumptions entropy_of_resolvent_modes.

(** The two-outcome trace-distance estimate, in natural logarithms. *)
Module BinaryPinsker.

Definition penalty a z := a*(ln a-ln z).
Definition gap p z := penalty p z + penalty (1-p) (1-z) - 2*(z-p)^2.
Definition slope p z := -p/z+(1-p)/(1-z)-4*(z-p).

Lemma penalty_deriv a z : (0 < z \/ a=0) ->
 derivable_pt_lim (penalty a) z (-a/z).
Proof.
 intros [hz|ha].
 - unfold penalty. replace (-a/z) with (a*(0-/z)) by (unfold Rdiv;ring).
   apply derivable_pt_lim_scal,derivable_pt_lim_minus;
   [apply derivable_pt_lim_const|apply derivable_pt_lim_ln;assumption].
 - subst a. replace (-0/z) with 0 by (unfold Rdiv;ring).
   eapply derivable_pt_lim_ext with (f:=fct_cte 0);
   [intro;unfold fct_cte,penalty;ring|apply derivable_pt_lim_const].
Qed.

Lemma gap_deriv p z : (0<z \/ p=0) -> (0<1-z \/ 1-p=0) ->
 derivable_pt_lim (gap p) z (slope p z).
Proof.
 intros hz hc.
 pose proof (derivable_pt_lim_minus _ _ z _ _ (derivable_pt_lim_const 1 z) (derivable_pt_lim_id z)) as C.
 pose proof (derivable_pt_lim_comp _ _ _ _ _ C (penalty_deriv (1-p) (1-z) hc)) as K.
 pose proof (derivable_pt_lim_plus _ _ z _ _ (penalty_deriv p z hz) K) as A.
 pose proof (derivable_pt_lim_minus _ _ z _ _ (derivable_pt_lim_id z) (derivable_pt_lim_const p z)) as D.
 pose proof (derivable_pt_lim_mult _ _ z _ _ D D) as Q.
 pose proof (derivable_pt_lim_scal _ 2 z _ Q) as B.
 pose proof (derivable_pt_lim_minus _ _ z _ _ A B) as G.
 cbv [plus_fct minus_fct mult_fct comp fct_cte mult_real_fct id] in G.
 unfold gap,slope.
 replace (-p/z+(1-p)/(1-z)-4*(z-p)) with
 ((-p/z+(-(1-p)/(1-z))*(0-1))-2*((1-0)*(z-p)+(z-p)*(1-0))) by (unfold Rdiv;ring).
 eapply derivable_pt_lim_ext;[|exact G];intro; simpl;ring.
Qed.

Lemma slope_factor p z : 0<z<1 ->
 slope p z = (z-p)*((1-2*z)^2/(z*(1-z))).
Proof. intro hz;unfold slope;field;lra. Qed.

Theorem measured p s : 0<=p<=1 -> 0<s<1 ->
  2*(s-p)^2 <= penalty p s + penalty (1-p) (1-s).
Proof.
 intros P S.
 assert (start:gap p p=0) by (unfold gap,penalty;ring).
 assert (inside:forall z,0<z<1 -> 0<=(1-2*z)^2/(z*(1-z))).
 { intros z H;unfold Rdiv;apply Rmult_le_pos;[apply pow2_ge_0|apply Rlt_le,Rinv_0_lt_compat,Rmult_lt_0_compat;lra]. }
 destruct (Rtotal_order p s) as [ps|[ps|sp]].
 - destruct (MVT_cor2 (gap p) (slope p) p s ps) as [z [eq hz]].
   { intros x X;apply gap_deriv;[destruct(Req_dec p 0);[right|left]|left];lra. }
   assert (H:0<z<1) by lra.
   rewrite slope_factor in eq by lra. pose proof (inside z H).
   assert (0 <= (z-p)*((1-2*z)^2/(z*(1-z)))) by (apply Rmult_le_pos;lra).
   assert (last:0<=gap p s) by nra. unfold gap in last;lra.
 - subst s;unfold penalty;nra.
 - destruct (MVT_cor2 (gap p) (slope p) s p sp) as [z [eq hz]].
   { intros x X;apply gap_deriv;[left|destruct(Req_dec p 1);[right|left]];lra. }
   assert (H:0<z<1) by lra.
   rewrite slope_factor in eq by lra. pose proof (inside z H).
   assert ((z-p)*((1-2*z)^2/(z*(1-z)))<=0) by (pose proof (Rmult_le_pos (p-z) _ ltac:(lra) (inside z H));nra).
   assert (last:0<=gap p s) by nra. unfold gap in last;lra.
Qed.
End BinaryPinsker.

Module SignReadout.
(** In the eigenbasis of the difference, the diagonal entries give two
    probability lists. Collect the outcomes on which the first is larger. *)
Definition total (f:(R*R)->R) (rows:list (R*R)) :=
 fold_right (fun row t=>f row+t) 0 rows.
Definition positive_part (row:R*R) := if Rle_dec (snd row) (fst row) then true else false.
Definition read_mass (f:(R*R)->R) rows := total (fun row=>if positive_part row then f row else 0) rows.
Definition separation rows := total (fun row=>Rabs (fst row-snd row)) rows.

Lemma split_mass rows : separation rows = 2*(read_mass fst rows-read_mass snd rows)
   -(total fst rows-total snd rows).
Proof.
 induction rows as [|[a b] rows ih];[cbn;ring|].
 unfold separation,read_mass,total,positive_part in *; simpl in *.
 destruct (Rle_dec b a);[rewrite Rabs_right by lra|rewrite Rabs_left by lra];lra.
Qed.
Lemma bounds rows f : Forall (fun row=>0<=f row) rows ->
  0<=read_mass f rows<=total f rows.
Proof.
 intro nonneg;induction nonneg as [|row rows ht hl ih];[cbn;lra|].
 unfold read_mass,total in *;cbn;destruct(positive_part row);lra.
Qed.

(** A finite comparison in natural units. A test impossible for the
    comparison state must also be impossible for the candidate. *)
Definition finite_comparison p s d :=
 (s=0 -> p=0) /\ (s=1 -> p=1) /\ 0<=d /\
 (0<s<1 -> BinaryPinsker.penalty p s + BinaryPinsker.penalty (1-p) (1-s)<=d).
Theorem trace_gap rows d :
 Forall (fun row=>0<=fst row) rows -> Forall (fun row=>0<=snd row) rows ->
 total fst rows=1 -> total snd rows=1 ->
 finite_comparison (read_mass fst rows) (read_mass snd rows) d ->
 separation rows ^2 <= 2*d.
Proof.
 intros Hr Hs tr ts [zero [one [nonneg comparison]]].
 pose proof (bounds rows fst Hr) as R;pose proof (bounds rows snd Hs) as S.
 rewrite tr in R;rewrite ts in S;rewrite split_mass,tr,ts.
 destruct (Req_dec (read_mass snd rows) 0) as [h|h];[rewrite h,(zero h);nra|].
 destruct (Req_dec (read_mass snd rows) 1) as [e|e];[rewrite e,(one e);nra|].
 assert (H:0<read_mass snd rows<1) by lra.
 pose proof (BinaryPinsker.measured _ _ R H);specialize (comparison H);nra.
Qed.
End SignReadout.
Print Assumptions BinaryPinsker.measured.
Print Assumptions SignReadout.trace_gap.
