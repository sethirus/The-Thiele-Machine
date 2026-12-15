(** Chapter 20. Measure the output memory in its own eigenbasis, while
    retaining the bath energy basis. Only these diagonal data enter Q. *)
From Coq Require Import Reals List Lia Lra FunctionalExtensionality Permutation.
From Kernel Require Import PermanentCertificationEntropy.
Require Import ch20_heat_floor_proof ch20_near_reset QuantumVisits.
Import ListNotations HeatFloorProof.
Open Scope R_scope.

Lemma same_sum {A} (l:list A) f : sum l f = rsum l f.
Proof. induction l; [reflexivity|]. simpl. now rewrite IHl. Qed.

Section Measurements.
Context {X:Type}.
Variable l:list X.
Hypothesis nd:NoDup l.
Hypothesis all:forall i, In i l.
(* D gives the output diagonal on diagonal inputs. Its two bases need
   not agree. No assumption that the output operator is diagonal. *)
Variable D:(X->R)->X->R.
Hypothesis linear:forall u v c j,D (fun i=>u i+c*v i) j=D u j+c*D v j.
Hypothesis positive:forall u,(forall i,0<=u i)->forall j,0<=D u j.
Hypothesis trace:forall u,sum l (D u)=sum l u.
Hypothesis unital:forall j,D (fun _=>1) j=1.
Definition table i:=D (unit i).

Lemma expand_input u j : D u j=sum l (fun i=>u i*table i j).
Proof.
  rewrite same_sum. apply (expand (fun v=>D v j));auto.
Qed.

Theorem measured_step :
  doubly_stochastic l table /\ forall u, D u = HeatFloorProof.apply l table u.
Proof.
  split.
  - split.
    + intros i j _ _. apply positive. intro x. unfold unit. destruct NoisyVisits.dec;lra.
    + split.
      * intros i hi. unfold table. rewrite trace,(sum_single _ _ i nd hi).
        -- unfold unit. destruct NoisyVisits.dec;congruence.
        -- intros k _ ne. unfold unit. destruct NoisyVisits.dec;congruence.
      * intros j _. specialize (unital j). rewrite expand_input in unital.
        rewrite <- unital. apply sum_ext. intros;ring.
  - intro u. apply functional_extensionality. apply expand_input.
Qed.
End Measurements.

(** A linear positive unital trace-preserving step. The triple is
    memory, bath, driver. A singleton driver includes the pair case. *)
Theorem spectral_heat {A B C} (m:list A) (b:list B) (d:list C)
    (p:A->R) (r:C->R) (E:B->R) k T
    (D: (A*(B*C)->R)->A*(B*C)->R)
    (K:0<k) (temp:0<T) (ne:b<>[]) (ndd:NoDup d)
    (dp:distribution m p) (dr:distribution d r) :
  let l:=list_prod m (list_prod b d) in
  NoDup l -> (forall i,In i l) ->
  (forall u v c j,D (fun i=>u i+c*v i) j=D u j+c*D v j) ->
  (forall u,(forall i,0<=u i)->forall j,0<=D u j) ->
  (forall u,sum l (D u)=sum l u) -> (forall j,D (fun _=>1) j=1) ->
  (forall i j,snd (snd i)<>snd (snd j)->D (unit i) j=0) ->
  let final:=D (prod_dist p (prod_dist (gibbs b (k*T) E) r)) in
  k*T*(H m p-H m (mem_after b d final)) <=
    mean_energy b E (bath_after m d final) - mean_energy b E (gibbs b (k*T) E) /\
  support m p<=support m (mem_after b d final).
Proof.
  intros l nd all lin pos tr id keep. cbv zeta.
  destruct (measured_step l nd all D lin pos tr id) as [ds step].
  rewrite step. split.
  - apply heat_floor_driver_doubly_stochastic;auto.
    intros. apply keep;auto.
  - apply driver_support;auto. intros. apply keep;auto.
Qed.

(** Units, a zero-probability endpoint and the limit of the floor. *)
Lemma entropy_units {X} (l:list X) p (nn:forall x,In x l->0<=p x) :
  H l p=ln 2*entropy l p.
Proof.
  induction l as [|a l ih]; [unfold H,entropy; simpl;ring|].
  specialize (ih (fun x h=>nn x (or_intror h))).
  specialize (nn a (or_introl eq_refl)).
  unfold H,entropy in *. simpl sum. rewrite rsum_cons.
  unfold surprisal_term at 1. destruct Rlt_dec.
  - unfold log2. pose proof ln2_pos.
    rewrite Rmult_plus_distr_l.
    assert (ln 2*(- (p a*(ln (p a)/ln 2)))= - (p a*ln (p a))) by (field;lra).
    lra.
  - assert (p a=0) by lra. rewrite H0. lra.
Qed.

Lemma fixed_limit x:Un_cv (fun _=>x) x.
Proof. intros eps e. exists 0%nat. intros. now rewrite Rdist_eq. Qed.

Lemma xln_limit (p:nat->R) x (nn:forall n,0<=p n) (nx:0<=x) (cv:Un_cv p x) :
  Un_cv (fun n=>p n * ln (p n)) (x*ln x).
Proof.
  destruct (Req_dec x 0) as [->|ne].
  - rewrite Rmult_0_l. intros eps ep.
    destruct (cv (Rmin 1 ((eps/2)*(eps/2))) ltac:(apply Rmin_pos;nra)) as [N lim].
    exists N. intros n hn. specialize (lim n hn). specialize (nn n).
    unfold Rdist in *. rewrite Rminus_0_r, Rabs_right in lim by lra.
    rewrite Rminus_0_r. destruct (Req_dec (p n) 0) as [->|nz].
    + rewrite Rmult_0_l,Rabs_R0. lra.
    + pose proof (Rmin_l 1 (eps/2*(eps/2))).
      pose proof (Rmin_r 1 (eps/2*(eps/2))).
      pose proof (NearReset.first_term (p n) ltac:(lra)).
      pose proof (sqrt_sqrt (p n) nn). apply Rabs_def1;nra.
  - apply CV_mult;auto. intros eps ep.
    destruct (ln_continue x ltac:(lra) eps ep) as [a [ha lim]].
    destruct (cv (Rmin a x) ltac:(apply Rmin_pos;lra)) as [N bound].
    exists N. intros n hn. specialize (bound n hn).
    destruct (Req_dec x (p n)) as [eq|diff].
    + rewrite eq,Rdist_eq. lra.
    + apply lim. change (((0<p n) /\ x<>p n) /\ Rdist (p n) x<a).
      pose proof (Rmin_l a x). pose proof (Rmin_r a x).
      pose proof (Rabs_def2 _ _ bound). unfold Rdist in *. intuition lra.
Qed.

Theorem step_entropy_limit {X} (l:list X) (p:nat->X->R) q
    (nn:forall n x,In x l->0<=p n x)
    (nq:forall x,In x l->0<=q x)
    (converges:forall x,In x l->Un_cv (fun n=>p n x) (q x)) :
    Un_cv (fun n=>H l (p n)) (H l q).
Proof.
  unfold H. apply CV_opp.
  induction l as [|i l ih];[exact (fixed_limit 0)|].
  simpl sum. apply CV_plus.
  - apply (xln_limit (fun n=>p n i));auto using in_eq.
  - apply ih;auto using in_cons.
Qed.

Theorem heat_limit {X} (l:list X) kT start (p:nat->X->R) q
    (ds:distribution l start) (dp:forall n, distribution l (p n))
    (dq:distribution l q) (converges:forall x,In x l->Un_cv (fun n=>p n x) (q x)) :
  Un_cv (fun n=>kT*(H l start-H l (p n)))
        (kT*ln 2*(entropy l start-entropy l q)).
Proof.
  replace (kT*ln 2*(entropy l start-entropy l q)) with (kT*(H l start-H l q))
    by (rewrite (entropy_units _ _ (proj1 ds)),(entropy_units _ _ (proj1 dq));ring).
  apply CV_mult;[apply fixed_limit|]. apply CV_minus;[apply fixed_limit|].
  apply step_entropy_limit; [intro n;apply (proj1 (dp n))|apply (proj1 dq)|auto].
Qed.

Theorem price_in_heat scale loss a b Q
    (pos:0<scale) (floor:scale*ln 2*loss<=Q)
    (first:a<=loss) (second:b<=loss) :
    scale*ln 2*Rmax a b<=Q /\ (loss=1->scale*ln 2<=Q) /\ (0<loss->0<Q).
Proof.
  pose proof ln2_pos. assert (p:0<scale*ln 2) by nra.
  split;[eapply Rle_trans;[|exact floor];apply Rmult_le_compat_l;[lra|apply Rmax_lub;auto]|].
  split;intro;nra.
Qed.

(** For negative absolute temperature, it is the same entropy calculation
    until the final multiplication. *)
Theorem negative_temperature {A B} (m:list A) (b:list B) kT E p W
    (neg:kT<0) (ne:b<>[]) (dp:distribution m p)
    (ds:doubly_stochastic (list_prod m b) W) :
  let g:=gibbs b kT E in
  let out:=HeatFloorProof.apply (list_prod m b) W (prod_dist p g) in
  let loss:=H m p-H m (margL b out) in
  let heat:=mean_energy b E (margR m out)-mean_energy b E g in
  heat<=kT*loss /\ (0<loss->heat<0).
Proof.
  intros g out loss heat.
  pose proof (gibbs_distribution b kT E ne) as dg.
  pose proof (prod_distribution m b p g dp dg) as d0.
  pose proof (apply_distribution _ _ _ ds d0) as d1.
  pose proof (memory_loss_bound m b p g out dp dg d1
    (ds_entropy _ _ _ ds (proj1 d0)) (fun i _ _=>gibbs_pos b kT E i ne)) as h.
  unfold g in h. unfold H at 3 in h.
  fold (cross b (gibbs b kT E) (gibbs b kT E)) in h.
  rewrite !cross_gibbs in h by (auto;try lra;apply (proj2 (margR_distribution m b out d1)) || apply (proj2 dg)).
  assert (loss<=heat/kT) by (unfold loss,heat,g;unfold Rdiv in *;lra).
  assert (heat/kT*kT=heat) by (field;lra). split;nra.
Qed.

(** Independent counterexamples to removing the preparation or motion
    premises. The paired-slot exchange includes off-support inputs. *)
Definition erase (s:bool*bool):=(false,snd s).
Definition swap (s:bool*bool):=(snd s,fst s).
Definition controlled (s:bool*bool):=(xorb (fst s) (snd s),snd s).
Definition slots (s:bool*bool*bool) :=
  let '(m,b,d):=s in
  if Bool.eqb m (Bool.eqb b d) then (negb m,negb b,d) else s.

Theorem reset_controls :
  (forall m b,erase (m,b)=(false,b)) /\
  (forall b,erase (false,b)=erase (true,b)) /\
  (forall s,swap (swap s)=s /\ controlled (controlled s)=s) /\
  (forall m,swap (m,false)=(false,m) /\ controlled (m,m)=(false,m)) /\
  (forall e (E:bool->R),E false=E true->E (snd (swap (e,false)))=E false).
Proof.
  repeat split; try reflexivity; intros; repeat match goal with
    | x:bool*bool |- _ => destruct x
    | x:bool |- _ => destruct x
  end;cbv [swap controlled snd fst slots Bool.eqb negb xorb];congruence.
Qed.

Theorem driver_slots :
  (forall s,slots (slots s)=s /\ snd (slots s)=snd s) /\
  (forall m b,fst (fst (slots (m,b,b)))=false) /\
  (forall m b d (E:bool->R),E false=E true->E (snd (fst (slots (m,b,d))))=E b).
Proof.
  repeat split;intros;repeat match goal with
    | x:bool*bool*bool |- _ => destruct x
    | x:bool*bool |- _ => destruct x
    | x:bool |- _ => destruct x
  end;cbv [slots snd fst Bool.eqb negb];congruence.
Qed.

Definition two:=[false;true].
Definition fair (_:bool):R:=1/2.
Definition blank (x:bool):R:=if x then 0 else 1.
Definition inverted (x:bool):R:=if x then 3/4 else 1/4.

Theorem equal_levels scale a :
  (forall i,gibbs two scale (fun _=>a) i=fair i) /\
  H two blank=0 /\ H two fair=ln 2 /\ H two blank<H two fair.
Proof.
  assert (h:H two blank=0) by (unfold H,two,blank;simpl;rewrite ln_1;ring).
  assert (f:H two fair=ln 2).
  { unfold H,two,fair;simpl. unfold Rdiv. rewrite ln_mult,ln_Rinv by (try apply Rinv_0_lt_compat;lra). rewrite ln_1. field. }
  split;[|pose proof ln2_pos;intuition lra].
  intro i. unfold gibbs,partition,boltzmann,two,fair;simpl.
  pose proof (exp_pos (-a/scale)). field;lra.
Qed.

Theorem inverted_swap c (pos:0<c) :
  let gap:=c*ln 3 in let E:=fun i:bool=>if i then gap else 0 in
  (forall i,gibbs two (-c) E i=inverted i) /\
  H two inverted < H two fair /\
  mean_energy two E fair-mean_energy two E inverted= -gap/4 /\ -gap/4<0.
Proof.
  intros gap E.
  assert (lg:0<ln 3) by (rewrite <-ln_1;apply ln_increasing;lra).
  split.
  - intro i. unfold gibbs,partition,boltzmann,two,E,inverted. destruct i;simpl;
      replace (-0/ -c) with 0 by (field;lra);
      replace (-gap/ -c) with (ln 3) by (unfold gap;field;lra);
      rewrite exp_0,exp_ln by lra;field.
  - split.
    + assert (d:PermanentCertificationEntropy.distribution two inverted).
      { split;[intros [];unfold inverted;lra|unfold two,inverted;simpl;field]. }
      destruct (HeatChecks.even_unique two inverted d ltac:(unfold two;simpl;lia)) as [le eq].
      assert (ne:entropy two inverted <> log2 (INR (length two))).
      { intro h. specialize (eq). pose proof (proj1 eq h false (or_introl eq_refl)).
        unfold inverted,two in H0. simpl in H0. lra. }
      rewrite (entropy_units two inverted) by (intros [];unfold inverted;lra).
      rewrite (proj1 (proj2 (proj2 (equal_levels 1 0)))).
      assert (log2 (INR (length two))=1).
      { unfold two,log2;simpl. replace (1+1) with 2 by ring. pose proof ln2_pos. field;lra. }
      pose proof ln2_pos. nra.
    + unfold mean_energy,two,E,fair,inverted,gap;simpl. split;[field|nra].
Qed.

(** The heat comparison is independent of how the two bases are listed. *)
Theorem step_heat_order_invariant {A B} (m m':list A) (b b':list B)
    (pm:Permutation m m') (pb:Permutation b b') p q g h kT E :
    mean_energy b E h-mean_energy b E g-kT*(H m p-H m q)=
    mean_energy b' E h-mean_energy b' E g-kT*(H m' p-H m' q).
Proof.
  unfold mean_energy,H. now rewrite !(sum_perm b b' _ pb),!(sum_perm m m' _ pm).
Qed.
