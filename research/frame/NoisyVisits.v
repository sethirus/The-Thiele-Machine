(** Entry to a kept or nearly kept answer. Infinite sums are specified by
    their least upper bound over finite subsets, with no enumeration. *)
From Coq Require Import Reals Lra Lia List Classical ClassicalDescription Permutation.
From Kernel Require Import PermanentCertificationEntropy.
Require Import HeatChecks.
Import ListNotations.
Open Scope R_scope.

Section Visits.
Context {X : Type}.
Definition upper (f : X -> R) b :=
  forall l, NoDup l -> rsum l f <= b.
Definition sums f t := upper f t /\ forall b, upper f b -> t <= b.
Definition dec (i j : X) := excluded_middle_informative (i=j).

Lemma enlarge (f : X -> R) (nn : forall i, 0 <= f i) l :
  NoDup l -> forall u, incl l u -> rsum l f <= rsum u f.
Proof.
  induction 1 as [|a l out nd IH]; intros u inside.
  - rewrite rsum_nil. apply rsum_nonneg, nn.
  - destruct (in_split _ _ (inside a (or_introl eq_refl))) as [p [q eq]]. subst u.
    rewrite (rsum_permutation _ _ f (Permutation_sym (Permutation_middle p q a))).
    rewrite !rsum_cons. apply Rplus_le_compat_l, IH.
    intros i hi. specialize (inside i (or_intror hi)).
    apply in_app_iff in inside. apply in_app_iff.
    destruct inside as [h|[e|h]]; [left|subst; contradiction|right]; assumption.
Qed.

Lemma combine (W : X -> X -> R) (g : X -> R) (nn : forall i j, 0 <= W i j)
    (least : forall i b, upper (W i) b -> g i <= b) l b :
  (forall u, NoDup u -> rsum l (fun i => rsum u (W i)) <= b) -> rsum l g <= b.
Proof.
  revert b. induction l as [|i l IH]; intros b cap.
  - exact (cap [] (NoDup_nil _)).
  - rewrite rsum_cons. enough (g i <= b - rsum l g) by lra. apply least. intros u nu.
    enough (rsum l g <= b - rsum u (W i)) by lra. apply IH. intros v nv.
    set (w := nodup dec (u++v)). specialize (cap w (NoDup_nodup _ _)).
    rewrite rsum_cons in cap.
    assert (a : rsum u (W i) <= rsum w (W i)).
    { apply enlarge; auto. intros x h. unfold w. rewrite nodup_In, in_app_iff. auto. }
    assert (c : rsum l (fun j => rsum v (W j)) <= rsum l (fun j => rsum w (W j))).
    { apply rsum_le. intros j _. apply enlarge; auto.
      intros x h. unfold w. rewrite nodup_In, in_app_iff. auto. }
    lra.
Qed.

Lemma scale_least (f : X -> R) t (s : sums f t) c (hc : 0 <= c) b :
  upper (fun i => c * f i) b -> c*t <= b.
Proof.
  intro cap. destruct (Req_dec c 0) as [e|ne].
  - specialize (cap [] (NoDup_nil _)). rewrite rsum_nil in cap. subst. lra.
  - assert (pos : 0 < c) by lra.
    assert (cancel : b/c*c=b) by (field; assumption).
    assert (u : t <= b/c).
    { apply (proj2 s). intros l nd. specialize (cap l nd). rewrite rsum_scal in cap.
      apply Rmult_le_reg_r with c; [assumption|]. rewrite cancel; lra. }
    apply Rmult_le_compat_l with (r:=c) in u; [|assumption].
    rewrite (Rmult_comm c (b/c)), cancel in u; lra.
Qed.

Variable P : X -> X -> R.
Hypothesis nn : forall i j, 0 <= P i j.
Hypothesis rows : forall i, sums (P i) 1.
Hypothesis cols : forall j, upper (fun i => P i j) 1.

Theorem leaky_bound (Y : list X) o e (nd : NoDup Y) (out : ~In o Y)
    (stay : forall i, In i Y -> 1-e <= rsum Y (P i)) :
  rsum Y (P o) <= 1 /\ rsum Y (P o) <= INR (length Y)*e.
Proof.
  split; [apply (proj1 (rows o)), nd|].
  pose proof (rsum_le Y (fun _ => 1-e) (fun i => rsum Y (P i)) stay) as a. rewrite sum_constant in a.
  assert (b : rsum Y (fun j => rsum (o::Y) (fun i => P i j)) <= rsum Y (fun _ => 1)).
  { apply rsum_le. intros j _. apply cols. constructor; assumption. }
  rewrite <- (rsum_swap _ _ P), sum_constant, rsum_cons in b. change (rsum Y (P o) + rsum Y (fun i => rsum Y (P i)) <= INR (length Y)*1) in b. nra.
Qed.

Definition keep (Y : X -> Prop) (i:X) :=
  if excluded_middle_informative (Y i) then true else false.

Lemma keep_iff Y x : keep Y x = true <-> Y x.
Proof. unfold keep. destruct excluded_middle_informative; intuition discriminate. Qed.

Lemma restrict_sum (f:X -> R) (Y:X -> Prop) (closed:forall i, ~Y i -> f i=0) l :
  rsum l f = rsum (filter (keep Y) l) f.
Proof.
  induction l; [reflexivity|]. cbn [filter]. rewrite rsum_cons, IHl.
  destruct (keep Y a) eqn:h; [reflexivity|].
  rewrite closed; [lra|]. rewrite <- keep_iff. congruence.
Qed.

Theorem closed_finite (Y:list X) o y (nd:NoDup Y) (out:~In o Y) (hy:In y Y)
    (closed:forall i j, In i Y -> ~In j Y -> P i j = 0) : P o y = 0.
Proof.
  assert (stay : forall i, In i Y -> 1-0 <= rsum Y (P i)).
  { intros i hi. rewrite Rminus_0_r. apply (proj2 (rows i)). intros l nl.
    rewrite (restrict_sum _ (fun z => In z Y) (fun j => closed i j hi)).
    apply enlarge; [auto|apply NoDup_filter; auto|].
    intros z hz. apply filter_In in hz. destruct hz as [_ k]. apply keep_iff in k. exact k. }
  pose proof (proj2 (leaky_bound Y o 0 nd out stay)).
  assert (rsum [y] (P o) <= rsum Y (P o)).
  { apply enlarge; [auto|constructor; [intro k; inversion k|constructor]|].
    intros j [e|e]; [now subst|contradiction]. }
  rewrite rsum_cons, rsum_nil in H0. specialize (nn o y). lra.
Qed.

(** All finite rectangles have the same cap, so no limit exchange is
    needed to establish the collision bound (even on arbitrary sets). *)
Theorem collision_contract p q (np:forall i, 0<=p i) (nq:forall i, 0<=q i)
    (push:forall j, sums (fun i => p i*P i j) (q j)) B
    (cap:upper (fun i => p i*p i) B) : upper (fun j => q j*q j) B.
Proof.
  intros l nl. set (t:=rsum l (fun j => q j*q j)).
  enough (H : rsum l (fun j => 2*q j*q j) <= B+t).
  { assert (E:rsum l (fun j => 2*q j*q j) = 2*t).
    { unfold t. rewrite <- rsum_scal. apply rsum_ext_in. intros. ring. }
    fold t. lra. }
  apply (combine (fun j i => 2*q j*(p i*P i j))).
  - intros. repeat apply Rmult_le_pos; auto; lra.
  - intros j. apply scale_least; [apply push|specialize (nq j); lra].
  - intros u nu.
    apply Rle_trans with (rsum l (fun j =>
      rsum u (fun i => p i*p i*P i j) + rsum u (fun i => q j*q j*P i j))).
    { apply rsum_le. intros j _. rewrite <- rsum_plus. apply rsum_le.
      intros i _. pose proof (Rmult_le_pos _ _ (Rle_0_sqr (p i-q j)) (nn i j)).
      unfold Rsqr in H. nra. }
    rewrite rsum_plus. apply Rplus_le_compat.
    + rewrite (rsum_swap l u (fun j i => p i*p i*P i j)).
      eapply Rle_trans; [|exact (cap u nu)]. apply rsum_le. intros i _.
      rewrite rsum_scal. pose proof (proj1 (rows i) l nl).
      change (rsum l (P i) <= 1) in H.
      change (p i*p i * rsum l (P i) <= p i*p i).
      nra.
    + unfold t. apply rsum_le. intros j _. rewrite rsum_scal.
      pose proof (cols j u nu). nra.
Qed.

(** A stationary probability cannot absorb any positive outside flow.
    Use the supremum only for the total stationary weight of YES. *)
Theorem stationary_closed (Y:X -> Prop) (w:X -> R) (pos:forall i,0<w i)
    (bounded:upper w 1) (stationary:forall j,upper (fun i=> w i*P i j) (w j))
    (closed:forall i j,Y i -> ~Y j -> P i j=0)
    o y (out:~Y o) (hy:Y y) : P o y=0.
Proof.
  set (A:=fun r => exists l, NoDup l /\ (forall i,In i l -> Y i) /\ r=rsum l w).
  assert (bn:bound A).
  { exists 1. intros r [l [nl [_ ->]]]. auto. }
  assert (ne:exists r,A r).
  { exists 0, []. split; [constructor|]. split; [intros i h; inversion h|reflexivity]. }
  destruct (completeness A bn ne) as [b [ub lub]].
  enough (h:b<=b-w o*P o y) by (specialize (pos o); specialize (nn o y); nra).
  apply lub. intros r [l [nl [yl ->]]].
  apply (combine (fun i j=> w i*P i j)).
  - intros i j. apply Rmult_le_pos; [specialize (pos i);lra|auto].
  - intros i c cap. pose proof (scale_least _ _ (rows i) (w i) (Rlt_le _ _ (pos i)) c cap). lra.
  - intros u nu. set (v:=nodup dec (y::filter (keep Y) u)).
    assert (nv:NoDup v) by apply NoDup_nodup.
    assert (yv:forall j,In j v -> Y j).
    { intros j hj. unfold v in hj. rewrite nodup_In in hj.
      destruct hj as [->|h]; [auto|]. apply filter_In in h.
      destruct h as [_ k]. apply keep_iff in k. exact k. }
    assert (no: NoDup (o::l)) by (constructor; [intro k;apply out,yl,k|auto]).
    assert (cost:rsum v (fun j=>rsum (o::l) (fun i=>w i*P i j))<=b).
    { apply Rle_trans with (rsum v w).
      - apply rsum_le. intros. apply stationary,no.
      - apply ub. exists v. auto. }
    rewrite <- (rsum_swap _ _ (fun i j=>w i*P i j)), rsum_cons in cost.
    assert (one:rsum [y] (fun j=>w o*P o j)<=rsum v (fun j=>w o*P o j)).
    { apply enlarge.
      - intros j. apply Rmult_le_pos; [specialize (pos o);lra|auto].
      - constructor; [intro k; inversion k|constructor].
      - intros j [h|h]; [unfold v; rewrite nodup_In; left; exact h|contradiction]. }
    rewrite rsum_cons, rsum_nil in one.
    eapply Rle_trans with (rsum l (fun i=>rsum v (fun j=>w i*P i j))); [|lra].
    apply rsum_le. intros i hi.
    rewrite (restrict_sum (fun j=>w i*P i j) Y) by
      (intros j hj;rewrite (closed i j (yl i hi) hj);ring).
    apply enlarge.
    + intros j. apply Rmult_le_pos; [specialize (pos i);lra|auto].
    + apply NoDup_filter,nu.
    + intros j h. unfold v. rewrite nodup_In. right. exact h.
Qed.

(** The finite comparison needs only the row rule. *)
Theorem even_step (l:list X) (nonempty:(0<length l)%nat)
    (row:forall i,In i l -> rsum l (P i)=1) :
  let m:=INR (length l) in
  let c:=fun j=>rsum l (fun i=>P i j) in
  let q:=fun j=>/m*c j in
  rsum l (fun j=>q j*q j)>= /m /\
  (rsum l (fun j=>q j*q j)= /m <-> forall j,In j l -> c j=1) /\
  ((~forall j,In j l -> c j=1) -> entropy l q < log2 m).
Proof.
  intros m c q. assert (pm:0<m) by (apply lt_0_INR;auto).
  assert (im:m*/m=1) by (field;lra).
  assert (total:rsum l q=1).
  { unfold q,c. rewrite rsum_scal, <- (rsum_swap _ _ P).
    rewrite (rsum_ext_in l _ (fun _=>1)), sum_constant.
    - fold m. nra.
    - intros. apply row;auto. }
  assert (dist:distribution l q).
  { split; [|auto]. intros j. apply Rmult_le_pos; [left; apply Rinv_0_lt_compat;auto|].
    apply rsum_nonneg;auto. }
  assert (eq:forall j,q j= /m <-> c j=1).
  { intro j. unfold q. split; [intro h;rewrite <- (Rmult_1_r (/m)) in h at 2;
      apply Rmult_eq_reg_l with (/m);[exact h|apply Rinv_neq_0_compat;lra]|intros ->;ring]. }
  set (f:=fun j=>(q j- /m)*(q j- /m)).
  assert (id:rsum l f=rsum l (fun j=>q j*q j)- /m).
  { rewrite (rsum_ext_in l f (fun j=>q j*q j-2*/m*q j+ /m*/m)).
    - rewrite rsum_plus, rsum_minus, rsum_scal, total, sum_constant.
      fold m. rewrite <- Rmult_assoc, im. ring.
    - intros. unfold f. ring. }
  assert (posf:forall j,0<=f j) by (intros;apply Rle_0_sqr).
  split; [pose proof (rsum_nonneg l f posf);lra|].
  split.
  - split.
    + intros e j hj. apply eq. destruct (Req_dec (q j) (/m));auto.
      assert (0<rsum l f).
      { apply rsum_pos_witness; [auto|]. exists j. split;auto. unfold f;nra. }
      lra.
    + intro h. assert (rsum l f=0).
      { apply rsum_zero. intros j hj. unfold f. rewrite (proj2 (eq j) (h j hj)). ring. }
      lra.
  - intro h. destruct (even_unique l q dist nonempty) as [le tight].
    fold m in le,tight. destruct (Rle_lt_or_eq_dec _ _ le); [auto|].
    exfalso. apply h. intros j hj. apply eq. now apply tight.
Qed.

Lemma diagonal (l:list X) i c (nd:NoDup l) (hi:In i l) :
  rsum l (fun j=>if dec i j then c else 0)=c.
Proof.
  induction nd as [|x l out nd IH]; [contradiction|].
  rewrite rsum_cons. destruct (dec i x) as [->|ne].
  - rewrite rsum_zero; [lra|]. intros j hj. destruct (dec x j);congruence || auto.
  - rewrite IH; [lra|]. destruct hi;congruence || auto.
Qed.

(** On the finite state list o::Y, one outside state suffices. *)
Theorem leaky_attained (Y:list X) o r e
    (nd:NoDup Y) (out:~In o Y) (size:(0<length Y)%nat)
    (range:0<=r<=1) (fits:r<=INR (length Y)*e) :
  exists K:X->X->R,
    (forall i j,0<=K i j<=1) /\
    (forall i, In i (o::Y) -> rsum (o::Y) (K i)=1) /\
    (forall j, In j (o::Y) -> rsum (o::Y) (fun i=>K i j)=1) /\
    (forall i, In i Y -> 1-e<=rsum Y (K i)) /\
    rsum Y (K o)=r.
Proof.
  set (m:=INR (length Y)). set (a:=r/m).
  assert (hm:1<=m) by (change (INR 1<=INR (length Y));apply le_INR;lia).
  assert (ma:m*a=r) by (unfold a;field;lra).
  fold m in fits.
  assert (ra:0<=a<=1 /\ a<=e) by (repeat split;nra).
  set (K:=fun i j=> if dec i o then (if dec j o then 1-r else a)
    else if dec j o then a else if dec i j then 1-a else 0).
  assert (sym:forall i j,K i j=K j i).
  { intros. unfold K. repeat destruct dec;congruence. }
  assert (entry:rsum Y (K o)=r).
  { rewrite (rsum_ext_in Y _ (fun _=>a)); [rewrite sum_constant;exact ma|].
    intros j hj. unfold K. destruct (dec o o), (dec j o);subst j || idtac;tauto. }
  assert (inside:forall i, In i Y -> rsum Y (K i)=1-a).
  { intros i hi. rewrite (rsum_ext_in Y _ (fun j=>if dec i j then 1-a else 0)).
    - now apply diagonal.
    - intros j hj. unfold K. destruct (dec i o), (dec j o);try subst i;try subst j;tauto. }
  assert (stoch:forall i, In i (o::Y) -> rsum (o::Y) (K i)=1).
  { intros i [<-|hi];rewrite rsum_cons.
    - rewrite entry. unfold K. destruct (dec o o);[lra|contradiction].
    - rewrite inside by auto. unfold K. destruct (dec i o), (dec o o); try subst i;try tauto;lra. }
  exists K. split; [intros;unfold K;repeat destruct dec;lra|].
  split; [assumption|]. split.
  - intros j hj. rewrite (rsum_ext_in _ _ (K j)); [now apply stoch|auto].
  - split; [intros;rewrite inside by assumption;lra|auto].
Qed.
End Visits.

(** Reading a transition table in a different order leaves both of the
    even-start comparisons unchanged. The two orders are independent. *)
Lemma step_order_invariant {X:Type} (P:X->X->R) rows rows' cols cols'
    (p:Permutation rows rows') (q:Permutation cols cols') :
  let finish:=fun l j=> /INR (length l)*rsum l (fun i=>P i j) in
  entropy cols (finish rows)=entropy cols' (finish rows') /\
  rsum cols (fun j=>finish rows j*finish rows j)=
  rsum cols' (fun j=>finish rows' j*finish rows' j).
Proof.
  intro finish.
  assert (same:forall j,finish rows j=finish rows' j).
  { intro j. unfold finish. rewrite (Permutation_length p),(rsum_permutation _ _ _ p). reflexivity. }
  unfold entropy. split;rewrite (rsum_permutation _ _ _ q);apply rsum_ext_in;
    intros;now rewrite same.
Qed.
