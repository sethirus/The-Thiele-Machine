(* SCOPE NOTE: standalone proof scope.  A check written beside the book: it
   uses only the Coq standard library and does not import the foundation
   chain. *)
(** One-to-one, onto, and keeping the even spread, for a deterministic step,
    on a finite set, on the natural numbers, and on the real line.

    Coq 8.18, standard library only.  The finite and countable parts use no
    axioms; the real-line parts use only the standard real-number axioms
    (Print Assumptions at the end). *)

From Coq Require Import Reals Lra FinFun Arith ListDec Decidable.
Local Open Scope R_scope.

(** * Any set *)

(** A deterministic step keeps the even spread when every state has exactly
    one share coming in: its column of the step's table sums to one, that is,
    exactly one state steps to it. *)
Definition keeps_even {A : Type} (f : A -> A) : Prop := forall y, exists! x, f x = y.

Theorem keeps_even_iff_one_to_one_and_onto : forall (A : Type) (f : A -> A),
  keeps_even f <-> Injective f /\ Surjective f.
Proof.
  intros A f. split.
  - intro H. split.
    + intros x x' E. destruct (H (f x)) as [z [_ U]].
      rewrite <- (U x eq_refl). apply U. symmetry. exact E.
    + intro y. destruct (H y) as [x [Hx _]]. exists x. exact Hx.
  - intros [I S] y. destruct (S y) as [x Hx]. exists x. split; [exact Hx |].
    intros x' Hx'. apply I. rewrite Hx, Hx'. reflexivity.
Qed.

(** * Finitely many states: one-to-one, onto and keeping the even spread are
    one property. *)
Theorem finite_one_to_one_is_keeping_even : forall (A : Type), Finite A -> decidable_eq A ->
  forall f : A -> A, (Injective f <-> keeps_even f) /\ (Surjective f <-> keeps_even f).
Proof.
  intros A HF HD f. assert (E := Endo_Injective_Surjective HF HD f).
  rewrite keeps_even_iff_one_to_one_and_onto. split; split.
  - intro I. split; [exact I | apply E; exact I].
  - intros [I _]. exact I.
  - intro S. split; [apply E; exact S | exact S].
  - intros [_ S]. exact S.
Qed.

(** * Countably many states: the two come apart. *)
Theorem succ_one_to_one_not_onto :
  Injective S /\ ~ Surjective S /\ ~ keeps_even S.
Proof.
  split; [| split].
  - intros x y E. injection E. auto.
  - intro H. destruct (H 0%nat) as [x Hx]. discriminate.
  - intro H. apply keeps_even_iff_one_to_one_and_onto in H. destruct H as [_ H].
    destruct (H 0%nat) as [x Hx]. discriminate.
Qed.

Theorem half_onto_not_one_to_one :
  Surjective Nat.div2 /\ ~ Injective Nat.div2 /\ ~ keeps_even Nat.div2.
Proof.
  split; [| split].
  - intro y. exists (2 * y)%nat. apply Nat.div2_double.
  - intro H. assert (E : Nat.div2 0 = Nat.div2 1) by reflexivity. apply H in E. discriminate.
  - intro H. apply keeps_even_iff_one_to_one_and_onto in H. destruct H as [H _].
    assert (E : Nat.div2 0 = Nat.div2 1) by reflexivity. apply H in E. discriminate.
Qed.

(** * The real line: keeping lengths and being one-to-one are independent. *)

(** The doubling map on [0,1). *)
Definition dbl (x : R) : R := if Rlt_dec x (1/2) then 2 * x else 2 * x - 1.

Lemma dbl_stays : forall x, 0 <= x < 1 -> 0 <= dbl x < 1.
Proof. intros x Hx. unfold dbl. destruct (Rlt_dec x (1/2)); lra. Qed.

(** What lands in [a,b) came from two intervals, apart, of total length b - a. *)
Theorem dbl_preimage : forall a b x, 0 <= a -> a <= b -> b <= 1 -> 0 <= x < 1 ->
  (a <= dbl x < b <-> (a / 2 <= x < b / 2) \/ ((a + 1) / 2 <= x < (b + 1) / 2)).
Proof.
  intros a b x Ha Hab Hb Hx. unfold dbl. destruct (Rlt_dec x (1/2)) as [L | L]; split.
  - intro H. left. lra.
  - intros [H | H]; lra.
  - intro H. right. lra.
  - intros [H | H]; lra.
Qed.

Theorem dbl_preimage_apart : forall a b x, 0 <= a -> a <= b -> b <= 1 ->
  ~ ((a / 2 <= x < b / 2) /\ ((a + 1) / 2 <= x < (b + 1) / 2)).
Proof. intros a b x Ha Hab Hb [H1 H2]. lra. Qed.

Theorem dbl_preimage_length : forall a b,
  (b / 2 - a / 2) + ((b + 1) / 2 - (a + 1) / 2) = b - a.
Proof. intros a b. field. Qed.

(** And every state has two exact states landing on it. *)
Theorem dbl_two_to_one : forall y, 0 <= y < 1 ->
  0 <= y / 2 < 1 /\ 0 <= (y + 1) / 2 < 1 /\ y / 2 <> (y + 1) / 2 /\
  dbl (y / 2) = y /\ dbl ((y + 1) / 2) = y.
Proof.
  intros y Hy. split; [lra | split; [lra | split; [lra | split]]];
    unfold dbl; destruct (Rlt_dec _ (1/2)); try lra; field.
Qed.

(** One-to-one and crowding: halving sends all of [0,1) into [0,1/2). *)
Definition halve (x : R) : R := x / 2.

Theorem halve_one_to_one : forall x y, halve x = halve y -> x = y.
Proof. intros x y H. unfold halve in H. lra. Qed.

Theorem halve_crowds : forall x, 0 <= x < 1 -> 0 <= halve x < 1 / 2.
Proof. intros x Hx. unfold halve. lra. Qed.

(** On the whole line halving is onto too, and still doesn't keep lengths:
    what lands in [0,1) is [0,2). *)
Theorem halve_onto : forall y, halve (2 * y) = y.
Proof. intro y. unfold halve. field. Qed.

Theorem halve_preimage : forall x, 0 <= halve x < 1 <-> 0 <= x < 2.
Proof. intro x. unfold halve. split; intro H; lra. Qed.

(** A merge on one point: the identity, except that 0 is sent to 1/2.  It
    lands two exact states on one, and what lands in any interval differs from
    that interval at the point 0 alone, so every length is kept. *)
Definition merge_at_zero (x : R) : R := if Req_EM_T x 0 then 1 / 2 else x.

Theorem merge_at_zero_merges : merge_at_zero 0 = merge_at_zero (1 / 2) /\ 0 <> 1 / 2.
Proof.
  unfold merge_at_zero. destruct (Req_EM_T 0 0) as [_ | N]; [| exfalso; apply N; reflexivity].
  destruct (Req_EM_T (1 / 2) 0) as [E | _]; [lra | split; [reflexivity | lra]].
Qed.

Theorem merge_at_zero_preimage : forall a b x, x <> 0 ->
  (a <= merge_at_zero x < b <-> a <= x < b).
Proof.
  intros a b x Hx. unfold merge_at_zero. destruct (Req_EM_T x 0) as [E | _];
    [contradiction | tauto].
Qed.

(** * The dome: the motion that rises and stops has energy zero. *)

(** With s the time left before arrival, the rising mass is s^4/144 from the
    top, moving toward it at s^3/36, pushed at s^2/12, the root of its
    distance.  Its energy, speed squared over two less two thirds of the
    distance times its root, is zero at every moment: the merge happens on
    the zero-energy set. *)
Theorem rising_motion_has_zero_energy : forall s,
  (- (s ^ 3 / 36)) ^ 2 / 2 - 2 / 3 * (s ^ 4 / 144) * (s ^ 2 / 12) = 0.
Proof. intro s. field. Qed.

(** Arrival time from distance r on the zero-energy set: s^4/144 = r gives
    s = (144 r)^(1/4); here checked as s^4 = 144 r for s = 2 sqrt 3 r^(1/4),
    written with c = r^(1/4). *)
Theorem arrival_time : forall c, (2 * sqrt 3 * c) ^ 4 / 144 = c ^ 4.
Proof.
  intro c. assert (H : sqrt 3 * sqrt 3 = 3) by (apply sqrt_sqrt; lra).
  replace ((2 * sqrt 3 * c) ^ 4) with (16 * (sqrt 3 * sqrt 3) * (sqrt 3 * sqrt 3) * c ^ 4) by ring.
  rewrite H. field.
Qed.

(** The mirror motion comes up the other side: -(s^4/144), pushed at -(s^2/12),
    the negative root of its distance.  It obeys q'' = sgn(q)|q|^(1/2) and also
    has energy zero; it and the rising motion arrive at the top together, at
    rest, so in one state, with no resting motion needed. *)
Theorem mirror_motion_has_zero_energy : forall s,
  (s ^ 3 / 36) ^ 2 / 2 - 2 / 3 * (s ^ 4 / 144) * (s ^ 2 / 12) = 0.
Proof. intro s. field. Qed.

Print Assumptions keeps_even_iff_one_to_one_and_onto.
Print Assumptions finite_one_to_one_is_keeping_even.
Print Assumptions succ_one_to_one_not_onto.
Print Assumptions half_onto_not_one_to_one.
Print Assumptions dbl_stays.
Print Assumptions dbl_preimage.
Print Assumptions dbl_preimage_apart.
Print Assumptions dbl_preimage_length.
Print Assumptions dbl_two_to_one.
Print Assumptions halve_one_to_one.
Print Assumptions halve_crowds.
Print Assumptions halve_onto.
Print Assumptions halve_preimage.
Print Assumptions merge_at_zero_merges.
Print Assumptions merge_at_zero_preimage.
Print Assumptions rising_motion_has_zero_energy.
Print Assumptions arrival_time.
Print Assumptions mirror_motion_has_zero_energy.

From Coq Require Import Reals Lra Lia List.
Import ListNotations.
Local Open Scope R_scope.
Module DomeCover.
Definition energy q p := p^2/2 - 2/3 * Rabs q * sqrt (Rabs q).
Definition speed x := sqrt (4/3*x*sqrt x).
Lemma zero_energy q p : energy q p=0 <-> Rabs p=speed (Rabs q).
Proof.
  unfold energy,speed. pose proof (Rabs_pos q). pose proof (Rabs_pos p).
  pose proof (sqrt_pos (Rabs q)).
  assert (U:0<=4/3*Rabs q*sqrt(Rabs q)) by nra.
  pose proof (sqrt_sqrt _ U). pose proof (sqrt_pos (4/3*Rabs q*sqrt(Rabs q))).
  pose proof (Rsqr_abs p). unfold Rsqr in *. split; intros; nra.
Qed.
Lemma speed_increases x y : 0<=x<=y -> speed x<=speed y.
Proof.
  intro I. unfold speed. apply sqrt_le_1_alt.
  assert (sqrt x<=sqrt y) by (apply sqrt_le_1_alt; lra).
  pose proof (sqrt_pos x). nra.
Qed.

(** One entry represents the four reflections of its closed rectangle
    in the first quadrant. Adding their areas may overcount the axes. *)
Record box := Box {lo:R; hi:R; bottom:R; top:R}.
Definition contains b q p := lo b<=Rabs q<=hi b /\ bottom b<=Rabs p<=top b.
Definition area b := 4*(hi b-lo b)*(top b-bottom b).
Fixpoint mesh (n:nat) d :=
  match n with O=>[] | S k=>
    let a:=INR k*d in let b:=INR (S k)*d in
    Box a b (speed a) (speed b)::mesh k d end.
Lemma mesh_covers n d q p : 0<=d -> Rabs q<=INR n*d -> energy q p=0 ->
  (0<n)%nat -> exists b, In b (mesh n d) /\ contains b q p.
Proof.
  intros D Q E. apply zero_energy in E.
  induction n as [|k IH]; intro pos; [lia|].
  destruct (Rle_dec (INR k*d) (Rabs q)) as [L|L].
  - eexists. split; [left;reflexivity|]. cbn [contains lo hi bottom top].
    unfold contains; cbn [lo hi bottom top]. rewrite E. split; [lra|].
    split; apply speed_increases; pose proof (pos_INR k); pose proof (Rabs_pos q); nra.
  - assert ((0<k)%nat) by (destruct k; [simpl in L;pose proof(Rabs_pos q);nra|lia]).
    destruct (IH ltac:(lra) H) as (b & B & T). exists b; split; [right|]; auto.
Qed.
Lemma mesh_area n d : fold_right Rplus 0 (map area (mesh n d)) =
  4*d*(speed (INR n*d)-speed 0).
Proof.
  induction n; [simpl; rewrite Rmult_0_l;ring|].
  cbn [mesh map fold_right]. rewrite IHn. unfold area; cbn [lo hi bottom top].
  rewrite S_INR. replace ((INR n+1)*d-INR n*d) with d by ring. ring.
Qed.
Theorem exceptional_curves_have_zero_area A eps : 0<A -> 0<eps ->
 exists boxes, (forall q p, Rabs q<=A -> energy q p=0 ->
                 exists b, In b boxes /\ contains b q p) /\
               fold_right Rplus 0 (map area boxes)<eps.
Proof.
  intros PA PE. set (K:=4*A*(speed A-speed 0)).
  assert (nonneg:0<=K) by (unfold K;pose proof(speed_increases 0 A ltac:(lra)); nra).
  destruct (archimed_cor1 (eps/(K+1)) ltac:(apply Rdiv_lt_0_compat;lra)) as (n & narrow & pos).
  assert (PN:0<INR n) by (apply lt_0_INR;lia).
  set (d:=A/INR n). assert (width:INR n*d=A) by (unfold d;field;lra).
  exists (mesh n d). split.
  - intros q p Q E. apply mesh_covers; [unfold d;apply Rlt_le,Rdiv_lt_0_compat;lra|now rewrite width|exact E|lia].
  - rewrite mesh_area,width. unfold d. replace (4*(A/INR n)*(speed A-speed 0)) with (K*/INR n) by (unfold K;field;lra).
    apply Rmult_lt_compat_r with (r:=K+1) in narrow; [|lra].
    replace (eps/(K+1)*(K+1)) with eps in narrow by (field;lra).
    pose proof (Rinv_0_lt_compat _ PN). nra.
Qed.
End DomeCover.

Print Assumptions DomeCover.exceptional_curves_have_zero_area.

From Coq Require Import RiemannInt Ranalysis5 ConstructiveEpsilon.

Module DomeMotion.
Definition potential x:=2/3*Rabs x*sqrt(Rabs x).
Definition force x:=if Rlt_dec x 0 then -sqrt(-x) else sqrt x.
Definition energy q p:=p*p/2-potential q.
Definition solution (q p:R->R):=forall t,derivable_pt_lim q t (p t) /\ derivable_pt_lim p t (force (q t)).
Lemma positive_side x : 0<x -> derivable_pt_lim (fun z=>2/3*z*sqrt z) x (sqrt x).
Proof.
 intro pos. pose proof (derivable_pt_lim_mult _ _ x _ _ (derivable_pt_lim_const (2/3) x) (derivable_pt_lim_id x)) as scaled.
 pose proof (derivable_pt_lim_mult _ _ x _ _ scaled (derivable_pt_lim_sqrt x pos)) as diff.
 cbv [mult_fct fct_cte id] in diff.
 replace (sqrt x) with ((0*x+2/3*1)*sqrt x+2/3*x*/(2*sqrt x)).
 - exact diff.
 - pose proof (sqrt_lt_R0 x pos);pose proof (sqrt_sqrt x ltac:(lra));field_simplify;try nra. apply Rmult_eq_reg_r with (3*sqrt x);[field_simplify;nra|nra].
Qed.
Lemma potential_derivative x : derivable_pt_lim potential x (force x).
Proof.
 destruct (Rlt_dec x 0) as [neg|nonneg].
 - unfold force;destruct (Rlt_dec x 0);[|lra].
   apply derivable_pt_lim_locally_ext with (f:=fun z=>2/3*(-z)*sqrt(-z)) (a:=x-1) (b:=0).
   + lra.
   + intros z T;unfold potential;rewrite Rabs_left by lra;reflexivity.
   + pose proof (derivable_pt_lim_comp _ _ x _ _ (derivable_pt_lim_opp _ _ _ (derivable_pt_lim_id x)) (positive_side (-x) ltac:(lra))) as D.
     replace (-sqrt(-x)) with (sqrt(-x)* -1) by ring;exact D.
 - destruct (Req_dec x 0) as [->|nonzero].
   + unfold force;destruct (Rlt_dec 0 0);[lra|];rewrite sqrt_0.
     intros eps E;exists (mkposreal (eps*eps) ltac:(nra));cbn.
     intros k K small. unfold potential;rewrite Rplus_0_l,Rabs_R0,sqrt_0. replace (2/3*0*0) with 0 by ring. repeat rewrite Rminus_0_r.
     replace ((2/3*Rabs k*sqrt(Rabs k))/k) with (2/3*(Rabs k/k)*sqrt(Rabs k)) by (field;auto).
     rewrite !Rabs_mult. rewrite Rabs_right by (left;lra).
     assert (A:Rabs (Rabs k/k)=1).
     { unfold Rdiv;rewrite Rabs_mult,Rabs_Rabsolu,Rabs_inv;field;apply Rabs_no_R0;auto. }
     rewrite A,Rabs_right by (apply Rle_ge,sqrt_pos).
     pose proof (sqrt_sqrt (Rabs k) (Rabs_pos k));pose proof (sqrt_pos(Rabs k));nra.
   + unfold force;destruct (Rlt_dec x 0);[lra|]. apply derivable_pt_lim_locally_ext with (f:=fun z=>2/3*z*sqrt z) (a:=0) (b:=x+1).
     * lra.
     * intros z T;unfold potential;rewrite Rabs_right by lra;reflexivity.
     * apply positive_side;lra.
Qed.
Lemma conserved q p : solution q p -> forall a b, energy (q a) (p a)=energy(q b)(p b).
Proof.
 intros ode a b. set (H:=fun t=>energy(q t)(p t)).
 assert (D:forall t,derivable_pt_lim H t 0).
 { intro t;destruct (ode t) as [V A].
   pose proof (derivable_pt_lim_mult _ _ t _ _ A A) as square.
   pose proof (derivable_pt_lim_mult _ _ t _ _ square (derivable_pt_lim_const (/2) t)) as kinetic.
   pose proof (derivable_pt_lim_comp _ _ t _ _ V (potential_derivative (q t))) as pot.
   pose proof (derivable_pt_lim_minus _ _ t _ _ kinetic pot) as subtract.
   cbv [mult_fct fct_cte comp minus_fct] in subtract. unfold H,energy.
   replace 0 with ((force(q t)*p t+p t*force(q t))*/2+p t*p t*0-force(q t)*p t) by field;exact subtract. }
 destruct (MVT_abs H (fun _=>0) a b ltac:(intros;apply D)) as [z [eq _]].
 rewrite Rabs_R0,Rmult_0_l in eq;destruct (Req_dec (H b-H a) 0) as [zero|nz];[unfold H in zero;lra|exfalso;exact (Rabs_no_R0 _ nz eq)].
Qed.
End DomeMotion.
Print Assumptions DomeMotion.conserved.

Module TravelTime.
Section Clock.
Variable v:R->R.
Hypothesis pos:forall x,0<v x.
Hypothesis cont:continuity v.
Definition reciprocal x:=/v x.
Lemma continuous_recip x:continuity_pt reciprocal x.
Proof. apply continuity_pt_inv;[apply cont|specialize(pos x);lra]. Qed.
Definition integrable a b:Riemann_integrable reciprocal a b.
Proof.
 destruct (Rle_dec a b) as [le|rev];[apply continuity_implies_RiemannInt|apply RiemannInt_P1,continuity_implies_RiemannInt];
 intros;auto using continuous_recip;lra.
Defined.
Definition clock x:=RiemannInt (integrable 0 x).
Lemma derivative x:derivable_pt_lim clock x (reciprocal x).
Proof.
 set (a:=x-1);set (b:=x+1). assert (le:a<=b) by (unfold a,b;lra).
 assert (C:forall z,a<=z<=b -> continuity_pt reciprocal z) by (intros;apply continuous_recip).
 set (local:=primitive le (FTC_P1 le C)).
 pose proof (@RiemannInt_P27 reciprocal a b x le C ltac:(unfold a,b;lra)) as D;fold local in D.
 apply derivable_pt_lim_locally_ext with (f:=fun z=>clock a+local z) (a:=a) (b:=b).
 - unfold a,b;lra.
 - intros z inside;unfold clock,local,primitive;destruct (Rle_dec a z), (Rle_dec z b);try lra.
   apply RiemannInt_P26.
 - replace (reciprocal x) with (0+reciprocal x) at 1 by ring.
   apply (derivable_pt_lim_plus _ _ _ _ _ (derivable_pt_lim_const (clock a) x) D).
Qed.
Lemma injective x y : clock x=clock y -> x=y.
Proof.
 intro eq;destruct (MVT_abs clock reciprocal x y ltac:(intros;apply derivative)) as [z [V _]].
 rewrite eq,Rminus_diag_eq,Rabs_R0 in V by auto.
 assert (0<Rabs(reciprocal z)) by (unfold reciprocal;rewrite Rabs_pos_eq;pose proof(Rinv_0_lt_compat _ (pos z));lra).
 destruct (Req_dec (y-x) 0) as [E0|n];[lra|]. pose proof (Rabs_no_R0 _ n);pose proof(Rabs_pos(y-x));nra.
Qed.
Lemma uniform f s : (forall t,derivable_pt_lim f t (s*v(f t))) ->
 forall a b,clock(f b)-clock(f a)=s*(b-a).
Proof.
 intros path a b. set (offset:=fun t=>clock(f t)-s*t).
 assert (D:forall t,derivable_pt_lim offset t 0).
 { intro t;pose proof (derivable_pt_lim_comp _ _ t _ _ (path t) (derivative (f t))) as A.
   pose proof (derivable_pt_lim_mult _ _ t _ _ (derivable_pt_lim_const s t) (derivable_pt_lim_id t)) as B.
   pose proof (derivable_pt_lim_minus _ _ t _ _ A B) as K.
   unfold reciprocal in K;cbv [comp id fct_cte mult_fct minus_fct] in K.
   replace 0 with (/v(f t)*(s*v(f t))-(0*t+s*1)) by (field;pose proof(pos(f t));lra);exact K. }
 destruct (MVT_abs offset (fun _=>0) a b ltac:(intros;apply D)) as [z [V _]].
 rewrite Rabs_R0,Rmult_0_l in V. destruct (Req_dec (offset b-offset a) 0) as [E|N];
 [unfold offset in E;lra|exfalso;apply(Rabs_no_R0 _ N V)].
Qed.
Theorem unique f g s a : f a=g a ->
 (forall t,derivable_pt_lim f t (s*v(f t))) ->
 (forall t,derivable_pt_lim g t (s*v(g t))) -> forall t,f t=g t.
Proof. intros E F G t;apply injective;pose proof(uniform _ _ F a t);pose proof(uniform _ _ G a t);rewrite E in H;lra. Qed.
End Clock.
End TravelTime.

Module DomeCharts.
Import DomeMotion.
Definition sgn x:R := if Rlt_dec x 0 then -1 else 1.
Lemma sign_sq x : sgn x*sgn x=1.
Proof. unfold sgn;destruct Rlt_dec;ring. Qed.
Lemma sign_abs x:sgn x*Rabs x=x.
Proof. unfold sgn;destruct Rlt_dec;[rewrite Rabs_left|rewrite Rabs_right];lra. Qed.
Lemma has_sign (f:R->R):continuity f -> (forall x,f x<>0) -> forall a b,sgn(f a)=sgn(f b).
Proof.
 intros C nz. assert (ordered:forall a b,a<b -> sgn(f a)=sgn(f b)).
 { intros a b ltAB. unfold sgn;destruct (Rlt_dec (f a) 0), (Rlt_dec (f b) 0);auto.
   - destruct (IVT_interv f a b ltac:(intros;apply C) ltAB r ltac:(specialize(nz b);lra)) as (z&_&Z);contradiction (nz z Z).
   - destruct (IVT_interv (fun t=> -f t) a b ltac:(intros;apply continuity_pt_opp,C) ltAB ltac:(specialize(nz a);cbn;lra) ltac:(cbn;lra)) as (z&_&Z).
     exfalso;apply(nz z);lra. }
 intros a b;destruct(Rtotal_order a b) as [A|[->|B]];auto;symmetry;auto.
Qed.
Lemma dcont f x l:derivable_pt_lim f x l -> continuity_pt f x.
Proof. intro H;apply derivable_continuous_pt;exists l;exact H. Qed.
Lemma pos_V x:0<=potential x.
Proof. unfold potential;pose proof(Rabs_pos x);pose proof(sqrt_pos(Rabs x));nra. Qed.
Definition speed E x:=sqrt(2*(E+potential x)).
Lemma speed_positive E:0<E -> forall x,0<speed E x.
Proof. intros ep x;apply sqrt_lt_R0;pose proof(pos_V x);lra. Qed.
Lemma speed_derivative E x:0<E -> derivable_pt_lim (speed E) x (force x/speed E x).
Proof.
 intro ep;assert (rad:0<2*(E+potential x)) by (pose proof(pos_V x);lra).
 pose proof (derivable_pt_lim_plus _ _ x _ _ (derivable_pt_lim_const E x) (potential_derivative x)) as A.
 pose proof (derivable_pt_lim_mult _ _ x _ _ (derivable_pt_lim_const 2 x) A) as B.
 pose proof (derivable_pt_lim_comp _ _ x _ _ B (derivable_pt_lim_sqrt _ rad)) as D.
 cbv [mult_fct fct_cte plus_fct comp] in D.
 unfold speed;replace (force x/sqrt(2*(E+potential x))) with
 (/(2*sqrt(2*(E+potential x)))*(0*(E+potential x)+2*(0+force x))) by (field;pose proof(sqrt_lt_R0 _ rad);lra).
 exact D.
Qed.
Definition cube_arg E x:=3/2*(x*x/2-E).
Definition cube_speed E x:=exp(ln(cube_arg E x)/3).
Lemma cube_pos E x:0<cube_speed E x.
Proof. apply exp_pos. Qed.
Lemma cube E x:E<0 -> cube_speed E x*(cube_speed E x*cube_speed E x)=cube_arg E x.
Proof.
 intro en;unfold cube_speed;rewrite <-!exp_plus.
 replace (ln(cube_arg E x)/3+(ln(cube_arg E x)/3+ln(cube_arg E x)/3)) with (ln(cube_arg E x)) by field.
 apply exp_ln;unfold cube_arg;nra.
Qed.
Lemma cube_derivative E x:E<0 -> derivable_pt_lim (cube_speed E) x (x/(2*cube_speed E x^2)).
Proof.
 intro en;set (y:=cube_speed E x). pose proof (cube_pos E x) as positive;fold y in positive.
 pose proof (cube E x en) as eq;fold y in eq.
 assert (A:derivable_pt_lim (cube_arg E) x (3/2*x)).
 { pose proof (derivable_pt_lim_mult _ _ x _ _ (derivable_pt_lim_id x) (derivable_pt_lim_id x)) as sq.
   pose proof (derivable_pt_lim_mult _ _ x _ _ sq (derivable_pt_lim_const (/2) x)) as half.
   pose proof (derivable_pt_lim_minus _ _ x _ _ half (derivable_pt_lim_const E x)) as diff.
   pose proof (derivable_pt_lim_mult _ _ x _ _ (derivable_pt_lim_const (3/2) x) diff) as D.
   cbv [id fct_cte mult_fct minus_fct] in D;unfold cube_arg.
   replace (3/2*x) with (0*(x*x*/2-E)+3/2*((1*x+x*1)*/2+x*x*0-0)) by field;exact D. }
 assert (argpos:0<cube_arg E x) by (unfold cube_arg;nra).
 pose proof (derivable_pt_lim_comp _ _ x _ _ A (derivable_pt_lim_ln _ argpos)) as B.
 pose proof (derivable_pt_lim_mult _ _ x _ _ B (derivable_pt_lim_const (/3) x)) as C.
 pose proof (derivable_pt_lim_comp _ _ x _ _ C (derivable_pt_lim_exp (ln(cube_arg E x)/3))) as D.
 cbv [comp mult_fct fct_cte] in D;fold (cube_speed E x) in D;fold y in D.
 replace (x/(2*y^2)) with (y*((/cube_arg E x*(3/2*x))*/3+ln(cube_arg E x)*0)).
 - exact D.
 - rewrite <-eq;field;lra.
Qed.
Lemma velocity q p a:solution q p -> let E:=energy(q a)(p a) in 0<E ->
 forall t,p t=sgn(p a)*speed E (q t).
Proof.
 intros ode E ep;assert (norm:forall t,Rabs(p t)=speed E (q t)).
 { intro t;pose proof (conserved q p ode a t) as H;fold E in H;unfold energy in H.
   pose proof(pos_V(q t)). pose proof (sqrt_sqrt (2*(E+potential(q t))) ltac:(lra)).
   pose proof(speed_positive E ep (q t));unfold speed in *;pose proof(Rsqr_abs (p t));unfold Rsqr in *;pose proof (Rabs_pos(p t));nra. }
 assert (nz:forall t,p t<>0).
 { intros t Z;pose proof(norm t);rewrite Z,Rabs_R0 in H;pose proof(speed_positive E ep (q t));lra. }
 assert (sign:forall t,sgn(p a)=sgn(p t)) by (intro;apply has_sign;auto;intro u;eapply dcont;apply (ode u)).
 intro t;rewrite (sign t),<-(norm t),sign_abs;auto.
Qed.
Lemma force_size x: Rabs(force x)*Rabs(force x)=Rabs x /\
 force x=sgn x*Rabs(force x).
Proof.
 unfold force,sgn;destruct (Rlt_dec x 0);[rewrite Rabs_left with (r:=x) by lra;rewrite Rabs_Ropp| rewrite Rabs_right with (r:=x) by lra];
 rewrite Rabs_pos_eq by apply sqrt_pos;split;try ring;apply sqrt_sqrt;lra.
Qed.
Lemma position q p a:solution q p -> let E:=energy(q a)(p a) in E<0 ->
 forall t,force(q t)=sgn(q a)*cube_speed E (p t).
Proof.
 intros ode E en. assert (nz:forall t,q t<>0).
 { intros t Z;pose proof(conserved _ _ ode a t);fold E in H;rewrite Z in H;unfold energy,potential in H;rewrite Rabs_R0,sqrt_0 in H;nra. }
 assert (sign:forall t,sgn(q a)=sgn(q t)) by (intro;apply has_sign;auto;intro u;eapply dcont;apply(ode u)).
 intro t;rewrite (sign t). rewrite (proj2(force_size(q t))) at 1. f_equal.
 pose proof (cube E (p t) en) as cubeE;pose proof (conserved _ _ ode a t) as H;fold E in H;
 unfold energy,potential in H;unfold cube_arg in cubeE.
 pose proof (proj1(force_size(q t))) as sz;pose proof (sqrt_sqrt (Rabs(q t)) (Rabs_pos _)) as sq.
 assert (K:Rabs(force(q t))=sqrt(Rabs(q t))) by (pose proof(Rabs_pos(force(q t)));pose proof(sqrt_pos(Rabs(q t)));nra).
 rewrite K in *. set (u:=sqrt(Rabs(q t))) in *. set (v:=cube_speed E (p t)) in *.
 assert (Pv:0<v) by apply cube_pos. assert (Pu:0<=u) by apply sqrt_pos.
 apply Rmult_eq_reg_r with (u*u+u*v+v*v);[nra|nra].
Qed.
Lemma same_derivative f g x u v : (forall t,f t=g t) -> derivable_pt_lim f x u ->
 derivable_pt_lim g x v -> u=v.
Proof.
 intros eq F G. assert (D:derivable_pt_lim g x u) by (eapply derivable_pt_lim_ext;eauto).
 apply (uniqueness_limite g x u v D G).
Qed.
Lemma force_injective x y : force x=force y -> x=y.
Proof.
 intro E. pose proof(force_size x) as [A S];pose proof(force_size y) as [B T].
 rewrite E in A,S. unfold force in E;destruct (Rlt_dec x 0), (Rlt_dec y 0).
 - rewrite (Rabs_left x),(Rabs_left y) in * by lra;lra.
 - pose proof (sqrt_lt_R0 (-x) ltac:(lra));pose proof(sqrt_pos y);lra.
 - pose proof (sqrt_lt_R0 (-y) ltac:(lra));pose proof(sqrt_pos x);lra.
 - rewrite (Rabs_right x),(Rabs_right y) in * by lra;lra.
Qed.
Theorem unique_nonzero q p r u a : solution q p -> solution r u ->
 q a=r a -> p a=u a -> energy(q a)(p a)<>0 ->
 forall t,q t=r t /\ p t=u t.
Proof.
 intros S T Q P nz. set (E:=energy(q a)(p a)) in *. assert (other:energy(r a)(u a)=E) by (unfold E;now rewrite Q,P).
 destruct (Rlt_dec 0 E) as [pos|N].
 - assert (same:forall t,q t=r t).
   { apply (TravelTime.unique (speed E) (speed_positive E pos)
      (fun x=>dcont _ _ _ (speed_derivative E x pos)) q r (sgn(p a)) a Q).
     - intro t;replace (sgn(p a)*speed E (q t)) with (p t) by (apply (velocity _ _ _ S pos));apply S.
     - intro t;rewrite P,<-other;replace (sgn(u a)*speed (energy(r a)(u a)) (r t)) with (u t) by (apply (velocity _ _ _ T);lra).
       apply T. }
   intro t;split;auto;eapply same_derivative;[exact same|apply S|apply T].
 - assert (neg:E<0) by lra.
   assert (same:forall t,p t=u t).
   { apply (TravelTime.unique (cube_speed E) (cube_pos E)
       (fun x=>dcont _ _ _ (cube_derivative E x neg)) p u (sgn(q a)) a P).
     - intro t;replace (sgn(q a)*cube_speed E (p t)) with (force(q t)) by (apply(position _ _ _ S neg));apply S.
     - intro t;rewrite Q,<-other;replace (sgn(r a)*cube_speed (energy(r a)(u a)) (u t)) with (force(r t)) by (apply(position _ _ _ T);lra).
       apply T. }
   intro t;split;auto;apply force_injective;eapply same_derivative;[exact same|apply S|apply T].
Qed.
End DomeCharts.
Print Assumptions DomeCharts.unique_nonzero.

Module GlobalClock.
Import TravelTime DomeCharts.
Section Inversion.
Variable v:R->R.
Hypothesis pos:forall x,0<v x.
Hypothesis cont:continuity v.
Variable K:R.
Hypothesis large:0<K.
Hypothesis growth:forall x,v x<=K*(1+Rabs x).
Let T:=clock v pos cont.
Lemma D t:derivable_pt_lim T t (/v t).
Proof. apply derivative. Qed.
Lemma rising a b:a<b -> T a<T b.
Proof.
 intro LT;destruct(MVT_cor2 T (fun x=>/v x) a b LT ltac:(intros;apply D)) as [c [V _]].
 pose proof(Rinv_0_lt_compat _ (pos c));nra.
Qed.
Lemma doubles s n : s*s=1 -> Rabs s=1 ->
 s*T(s*2^n)>=s*T s+INR n/(3*K).
Proof.
 intros sq ab;induction n as [|n IH].
 - cbn;rewrite Rmult_1_r;unfold Rdiv;rewrite Rmult_0_l;lra.
 - set (a:=2^n). assert (big:1<=a) by (apply pow_R1_Rle;lra).
   set (f:=fun x=>s*T(s*x)).
   assert (diff:forall x,derivable_pt_lim f x (/v(s*x))).
   { intro x. pose proof (derivable_pt_lim_mult _ _ x _ _ (derivable_pt_lim_const s x) (derivable_pt_lim_id x)) as A.
     pose proof (derivable_pt_lim_comp _ _ x _ _ A (D (s*x))) as B.
     pose proof (derivable_pt_lim_mult _ _ x _ _ (derivable_pt_lim_const s x) B) as prod.
     cbv [mult_fct comp id fct_cte] in prod.
     replace (/v(s*x)) with (0*T(s*x)+s*(/v(s*x)*(0*x+s*1))) by (replace (0*T(s*x)+s*(/v(s*x)*(0*x+s*1))) with ((s*s)*/v(s*x)) by ring;rewrite sq;ring);exact prod. }
   destruct (MVT_cor2 f (fun x=>/v(s*x)) a (2*a) ltac:(lra) ltac:(intros;apply diff)) as [c [jump C]].
   assert (bound:=growth (s*c));rewrite Rabs_mult,ab,Rabs_pos_eq in bound by lra.
   assert (G:v(s*c)<=3*K*a) by nra. pose proof(pos(s*c)) as positive.
   assert (step:1/(3*K)<=/v(s*c)*a).
   { apply Rmult_le_reg_r with (3*K*v(s*c));[nra|]. field_simplify;nra. }
   rewrite S_INR. cbn [pow];fold a;fold a in IH;unfold f in jump.
   replace ((INR n+1)/(3*K)) with (INR n/(3*K)+1/(3*K)) by (field;lra);nra.
Qed.
Definition bracket y (n:nat) := T(-2^n)<y<T(2^n).
Lemma bounds y:exists n,bracket y n.
Proof.
 destruct (INR_archimed (/(3*K)) (Rmax (y-T 1) (T(-1)-y)) ltac:(apply Rinv_0_lt_compat;lra)) as [n N].
 exists n;pose proof(doubles 1 n ltac:(ring) Rabs_R1) as R.
 pose proof(doubles (-1) n ltac:(ring) ltac:(rewrite Rabs_left by lra;ring)) as L.
 rewrite !Rmult_1_l in R;replace (-1*2^n) with (-2^n) in L by ring.
 pose proof(Rmax_l (y-T 1) (T(-1)-y));pose proof(Rmax_r (y-T 1) (T(-1)-y)).
 unfold bracket,Rdiv in *;lra.
Qed.
Definition inverse_point y:{x:R|T x=y}.
Proof.
 assert (dec:forall n,{bracket y n}+{~bracket y n}).
 { intro n;unfold bracket;destruct (Rlt_dec (T(-2^n)) y), (Rlt_dec y (T(2^n)));[left|right|right|right];tauto. }
 destruct (constructive_indefinite_ground_description_nat _ dec (bounds y)) as [n [low high]].
 assert (B:0< (2:R)^n) by (apply pow_lt;lra).
 destruct (IVT_interv (fun x=>T x-y) (-2^n) (2^n)
   ltac:(intros;apply continuity_pt_minus;[eapply dcont;apply D|apply continuity_pt_const;intros u w;auto])
   ltac:(lra) ltac:(cbn;lra) ltac:(cbn;lra)) as (x&_&hit).
 exists x;lra.
Defined.
Definition inverse y:=proj1_sig(inverse_point y).
Lemma inverse_right y:T(inverse y)=y.
Proof. apply (proj2_sig(inverse_point y)). Qed.
Lemma inverse_left x:inverse(T x)=x.
Proof. apply(injective v pos cont);apply inverse_right. Qed.
Lemma ordered a b:a<=b -> inverse a<=inverse b.
Proof.
 intro O;destruct(Rle_dec (inverse a)(inverse b));auto. pose proof (rising (inverse b) (inverse a) ltac:(lra)) as X.
 rewrite !inverse_right in X;lra.
Qed.
Lemma inverse_derivative y:derivable_pt_lim inverse y (v(inverse y)).
Proof.
 set (lo:=y-1);set (hi:=y+1).
 assert (ab:lo<hi) by (unfold lo,hi;lra).
 assert (mid:lo<y<hi) by (unfold lo,hi;lra).
 assert (domain:inverse lo<=inverse y<=inverse hi) by (split;apply ordered;lra).
 assert (right:forall x,lo<=x<=hi -> comp T inverse x=id x) by (intros;apply inverse_right).
 assert (continuous:continuity_pt inverse y).
 { eapply (continuity_pt_recip_interv T inverse (inverse lo) (inverse hi)).
   - destruct (Rle_dec (inverse hi) (inverse lo));[|lra].
     destruct (Rlt_dec (inverse hi) (inverse lo)) as [strict|equal];[pose proof (rising _ _ strict);rewrite !inverse_right in H;lra|].
     assert(inverse hi=inverse lo) by lra;apply (f_equal T) in H;rewrite !inverse_right in H;lra.
   - intros;apply rising;auto.
   - intros;apply inverse_right.
   - intros x X U;rewrite !inverse_right in X,U;split;apply ordered;lra.
   - intros;eapply dcont;apply D.
   - rewrite !inverse_right;exact mid. }
 assert (pr:forall x,inverse lo<=x<=inverse hi -> derivable_pt T x) by (intros;exists (/v x);apply D).
 assert (value:derive_pt T (inverse y) (pr _ domain)=/v(inverse y)) by (eapply uniqueness_limite;[apply (proj2_sig (pr _ domain))|apply D]).
 pose proof(pos(inverse y)) as positive.
 pose proof(derivable_pt_lim_recip_interv T inverse lo hi y pr continuous ab mid domain right ltac:(rewrite value;apply Rinv_neq_0_compat;lra)) as V.
 rewrite value in V;replace (1 / /v(inverse y)) with (v(inverse y)) in V by (field;lra);exact V.
Qed.
Theorem trajectory s x a:exists f,f a=x /\ forall t,derivable_pt_lim f t (s*v(f t)).
Proof.
 set (f:=fun t=>inverse(T x+s*(t-a))). exists f;split.
 - unfold f;replace (T x+s*(a-a)) with (T x) by ring;apply inverse_left.
 - intro t. pose proof (derivable_pt_lim_minus _ _ t _ _ (derivable_pt_lim_id t) (derivable_pt_lim_const a t)) as A.
   pose proof (derivable_pt_lim_mult _ _ t _ _ (derivable_pt_lim_const s t) A) as B.
   pose proof (derivable_pt_lim_plus _ _ t _ _ (derivable_pt_lim_const (T x) t) B) as C.
   pose proof (derivable_pt_lim_comp _ _ t _ _ C (inverse_derivative(T x+s*(t-a)))) as Z.
   cbv [minus_fct mult_fct plus_fct comp fct_cte id] in Z. unfold f.
   replace (s*v(inverse(T x+s*(t-a)))) with (v(inverse(T x+s*(t-a)))*(0+(0*(t-a)+s*(1-0)))) by ring.
   exact Z.
Qed.
End Inversion.
End GlobalClock.

Module DomeFlow.
Import DomeMotion DomeCharts.
Lemma linear_positive E x:0<E -> speed E x<=(2+2*E)*(1+Rabs x).
Proof.
 intro pos;pose proof(pos_V x);pose proof(Rabs_pos x);pose proof(sqrt_pos(Rabs x)).
 pose proof(sqrt_sqrt (Rabs x) (Rabs_pos x));pose proof(sqrt_sqrt (2*(E+potential x)) ltac:(lra)).
 fold (speed E x) in H3;unfold potential in H3.
 set (a:=Rabs x) in *. set (b:=2+2*E). set (d:=b*(1+a)).
 assert (C:sqrt a<=1+a) by nra. assert (p:a*sqrt a<=a*(1+a)) by nra.
 assert (A:d>=2*(1+a)) by (unfold d,b;nra).
 assert (B:d>=2+2*E) by (unfold d,b;nra).
 pose proof(speed_positive E pos x);nra.
Qed.
Lemma linear_negative E x:E<0 -> cube_speed E x<=(3-3*E)*(1+Rabs x).
Proof.
 intro en;set (y:=cube_speed E x);set (d:=(3-3*E)*(1+Rabs x)).
 pose proof(cube E x en) as C;fold y in C;unfold cube_arg in C.
 pose proof(cube_pos E x);fold y in H;pose proof(Rabs_pos x).
 pose proof (Rsqr_abs x);unfold Rsqr in H1.
 assert (A:d>=3-3*E) by (unfold d;nra).
 assert (B:d>=Rabs x) by (unfold d;nra).
 assert (d*d>=x*x) by nra. assert (d*d>= - E) by nra.
 assert (y*(y*y)<=3*(d*d)) by nra.
 destruct(Rle_dec y d);auto. assert (y*y>d*d) by nra.
 assert (y*(y*y)>3*(y*y)) by nra;nra.
Qed.
Lemma positive_root q p E:energy q p=E -> 0<E -> sgn p*speed E q=p.
Proof.
 intros en pos;rewrite <- (sign_abs p) at 2;f_equal;unfold energy in en;unfold speed.
 pose proof(pos_V q);pose proof(sqrt_sqrt (2*(E+potential q)) ltac:(lra)).
 pose proof(sqrt_pos (2*(E+potential q)));pose proof(Rsqr_abs p);unfold Rsqr in *;pose proof(Rabs_pos p);nra.
Qed.
Lemma negative_root q p E:energy q p=E -> E<0 -> sgn q*(cube_speed E p)^2=q.
Proof.
 intros en neg;rewrite <-(sign_abs q) at 2;f_equal.
 set (u:=sqrt(Rabs q));set (v:=cube_speed E p).
 pose proof(cube E p neg) as eq;fold v in eq. unfold cube_arg in eq.
 pose proof(sqrt_sqrt (Rabs q) (Rabs_pos q)) as u2;fold u in u2.
 unfold energy,potential in en;fold u in en.
 assert (v=u).
 { pose proof(cube_pos E p);fold v in H;pose proof(sqrt_pos(Rabs q));fold u in H0.
   apply Rmult_eq_reg_r with (u*u+u*v+v*v);[nra|nra]. }
 subst v;nra.
Qed.
Lemma signed_force s y: (s= -1 \/ s=1) -> 0<y -> force(s*y^2)=s*y.
Proof.
 intros [H|H] pos;subst s;unfold force;destruct Rlt_dec;try nra.
 - replace (-(-1*y^2)) with (Rsqr y) by (unfold Rsqr;ring);rewrite sqrt_Rsqr by lra;ring.
 - replace (1*y^2) with (Rsqr y) by (unfold Rsqr;ring);rewrite sqrt_Rsqr by lra;ring.
Qed.
Theorem global_nonzero a x w:energy x w<>0 ->
 exists q p:R->R, q a=x /\ p a=w /\ solution q p /\
 forall r u,solution r u -> r a=x -> u a=w -> forall t,q t=r t /\ p t=u t.
Proof.
 intro nz;set (E:=energy x w) in *. assert (make:exists q p:R->R, q a=x /\ p a=w /\ solution q p).
 { destruct (Rlt_dec 0 E) as [pos|other].
   - set (s:=sgn w).
     destruct(GlobalClock.trajectory (speed E) (speed_positive _ pos)
       (fun z=>dcont _ _ _ (speed_derivative E z pos)) (2+2*E) ltac:(lra)
       (fun z=>linear_positive E z pos) s x a) as (q&start&D).
     exists q,(fun t=>s*speed E (q t));split;[exact start|];split.
     + rewrite start;apply positive_root;auto.
     + intro t;split;[apply D|].
       pose proof (derivable_pt_lim_comp _ _ t _ _ (D t) (speed_derivative E (q t) pos)) as A.
       pose proof (derivable_pt_lim_mult _ _ t _ _ (derivable_pt_lim_const s t) A) as B.
       cbv [mult_fct comp fct_cte] in B.
       replace (force(q t)) with (0*speed E(q t)+s*(force(q t)/speed E(q t)*(s*speed E(q t)))).
       * exact B.
       * pose proof(sign_sq w);fold s in H;pose proof(speed_positive E pos (q t)).
         replace (0*speed E(q t)+s*(force(q t)/speed E(q t)*(s*speed E(q t)))) with ((s*s)*force(q t)) by (field;lra).
         rewrite H;ring.
   - assert (neg:E<0) by lra. set (s:=sgn x);set (v:=cube_speed E).
     destruct(GlobalClock.trajectory v (cube_pos E)
       (fun z=>dcont _ _ _ (cube_derivative E z neg)) (3-3*E) ltac:(lra)
       (fun z=>linear_negative E z neg) s w a) as (p&start&D).
     exists (fun t=>s*(v(p t))^2),p;split;[rewrite start;apply negative_root;auto|];split;[exact start|].
     intro t;split.
     + pose proof (derivable_pt_lim_comp _ _ t _ _ (D t) (cube_derivative E (p t) neg)) as A;fold v in A.
       pose proof (derivable_pt_lim_mult _ _ t _ _ A A) as B.
       pose proof (derivable_pt_lim_mult _ _ t _ _ (derivable_pt_lim_const s t) B) as C.
       cbv [mult_fct comp fct_cte] in C.
       eapply derivable_pt_lim_ext with (f:=fun t=>s*(v(p t)*v(p t)));[intros;ring|].
       replace (p t) with (0*(v(p t)*v(p t))+s*((p t/(2*v(p t)^2)*(s*v(p t)))*v(p t)+v(p t)*(p t/(2*v(p t)^2)*(s*v(p t))))).
       * exact C.
       * pose proof(sign_sq x);fold s in H;pose proof(cube_pos E (p t));fold v in H0.
         replace (0*(v(p t)*v(p t))+s*((p t/(2*v(p t)^2)*(s*v(p t)))*v(p t)+v(p t)*(p t/(2*v(p t)^2)*(s*v(p t))))) with ((s*s)*p t) by (field;lra).
         rewrite H;ring.
     + rewrite signed_force;[apply D|unfold s,sgn;destruct Rlt_dec;auto|apply cube_pos]. }
 destruct make as (q&p&Q&P&S);exists q,p;split;auto;split;auto;split;auto.
 intros r u T R U;apply (unique_nonzero q p r u a S T);[congruence|congruence|rewrite Q,P;exact nz].
Qed.
End DomeFlow.
Print Assumptions DomeFlow.global_nonzero.

(** The energy used to construct the flow is the one used for the
    rectangle covers of the exceptional set above. *)
Lemma dome_flow_energy q p : DomeMotion.energy q p = DomeCover.energy q p.
Proof. unfold DomeMotion.energy,DomeMotion.potential,DomeCover.energy. replace (p^2) with (p*p) by ring;reflexivity. Qed.

Module DomeAreaSlices.
(** At fixed nonzero energy the physical coordinate u has area density
    1/v(u) per unit energy. Its integral on an interval is a clock
    difference. Translate covers in both directions, including covers of
    arbitrary subsets without a measurability assumption on the slice. *)
Section AtEnergy.
Variable v:R->R.
Variable positive:forall x,0<v x.
Variable continuous:continuity v.
Variable K:R.
Variable bound:0<K.
Variable growth:forall x,v x<=K*(1+Rabs x).
Let T:=TravelTime.clock v positive continuous.
Let inv:=GlobalClock.inverse v positive continuous K bound growth.
Definition translate t x := inv (T x+t).
Lemma shifted t x : T(translate t x)=T x+t.
Proof. apply GlobalClock.inverse_right. Qed.
Lemma ordered t x y : x<y <-> translate t x<translate t y.
Proof.
 assert (up:forall a b,a<b -> T a<T b) by (intros;apply GlobalClock.rising;auto).
 split;intro H;apply Rnot_le_lt;intro L.
 - assert (W:T(translate t y)<=T(translate t x)) by (destruct L as [L| ->];[apply Rlt_le,up;auto|lra]).
   rewrite !shifted in W;pose proof(up x y H);lra.
 - pose proof(up _ _ H) as W;rewrite !shifted in W.
   destruct L as [L|L];[pose proof(up _ _ L)|];try lra;subst;lra.
Qed.
Lemma backwards t x : translate (-t) (translate t x)=x.
Proof. unfold translate at 1;rewrite shifted;replace (T x+t+-t) with (T x) by ring;apply GlobalClock.inverse_left. Qed.
Definition covered_at (A:R->Prop) budget := exists a b:nat->R,
 (forall i,a i<=b i) /\ (forall x,A x -> exists i,a i<x<b i) /\
 forall n,sum_f_R0 (fun i=>T(b i)-T(a i)) n <= budget.
Definition image t (A:R->Prop) y := exists x,A x /\ translate t x=y.
Lemma push_cover t A budget : covered_at A budget -> covered_at (image t A) budget.
Proof.
 intros (a&b&ord&cover&cost);exists (fun i=>translate t (a i)),(fun i=>translate t (b i));split.
 - intro i;destruct(ord i) as [L|E];[apply Rlt_le,ordered;exact L|rewrite E;lra].
 - split.
   + intros y (x&Ax&<-);destruct(cover x Ax) as (i&lo&hi);exists i;split;apply ordered;auto.
   + intro n;replace (sum_f_R0 (fun i=>T(translate t (b i))-T(translate t (a i))) n)
       with (sum_f_R0 (fun i=>T(b i)-T(a i)) n);[auto|].
     apply sum_eq;intros;rewrite !shifted;ring.
Qed.
Theorem same_cover_costs t A budget : covered_at A budget <-> covered_at (image t A) budget.
Proof.
 split;[apply push_cover|];intro X.
 destruct(push_cover (-t) _ _ X) as (a&b&order&cover&cost).
 exists a,b;repeat split;auto. intros x Ax;apply cover;exists (translate t x);split.
 - exists x;auto.
 - apply backwards.
Qed.
Lemma transports_path f s a t : (forall u,derivable_pt_lim f u (s*v(f u))) ->
 translate (s*(t-a)) (f a)=f t.
Proof.
 intro path;apply (TravelTime.injective v positive continuous);rewrite shifted.
 pose proof(TravelTime.uniform v positive continuous f s path a t);unfold T;lra.
Qed.
End AtEnergy.
End DomeAreaSlices.
Print Assumptions DomeAreaSlices.same_cover_costs.
