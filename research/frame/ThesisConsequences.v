(** The deductions in the remark "What follows from it"
    (spec:thesis-consequences), each proved from the proposition it cites.

    The thesis is used only as a hypothesis, in the form the cited
    proposition takes it: a table of chances whose columns sum to one
    (spec:noisy), or a map on operators that fixes the identity
    (spec:quantum). Nothing here says the hypothesis holds of any system.

    The dimension form of the product step, the count of outside finishes
    and the sentences on the cooling test are in ThesisConsequences.lean. *)
From Coq Require Import Reals Lra Lia List ZArith FinFun Classical ClassicalDescription
  FunctionalExtensionality.
From Kernel Require Import PermanentCertificationEntropy.
Require Import HeatChecks NoisyVisits QuantumVisits ch20_heat_floor_proof.
Import ListNotations.
Open Scope R_scope.

(** A type is listed when one finite list holds all of it. *)
Definition listed (A:Type) := exists l:list A, forall x:A, In x l.

(** Two finite factors give a finite product. *)
Theorem finite_product (M O:Type) : listed M -> listed O -> listed (M*O).
Proof.
  intros [lm hm] [lo ho]. exists (list_prod lm lo). intros [m o]. apply in_prod; auto.
Qed.

Section Tables.
Context {X:Type}.

(** A step is a table of chances with rows summing to one. The thesis adds
    that every column sums to one as well. Sums are least upper bounds of
    finite subsums, as in NoisyVisits, so X may be infinite. *)
Definition step (P:X->X->R) := (forall i j, 0<=P i j) /\ forall i, sums (P i) 1.
Definition keeps_even (P:X->X->R) := forall j, sums (fun i=>P i j) 1.
Definition closed (P:X->X->R) (Y:X->Prop) := forall i j, Y i -> ~Y j -> P i j=0.
Definition enters (P:X->X->R) (Y:X->Prop) := exists o y, ~Y o /\ Y y /\ P o y<>0.

(** Second sentence of the remark, from spec:noisy(a). *)
Theorem entry_needs_infinite_yes P Y :
  step P -> keeps_even P -> closed P Y -> enters P Y ->
  ~exists l, forall x, Y x <-> In x l.
Proof.
  intros [nn rows] cols cl (o & y & ho & hy & pos) [l hl]. apply pos.
  apply (closed_finite P nn rows (fun j=>proj1 (cols j)) (nodup dec l) o y).
  - apply NoDup_nodup.
  - rewrite nodup_In. intro h. apply ho, hl, h.
  - rewrite nodup_In. apply hl, hy.
  - intros i j hi hj. rewrite nodup_In in hi, hj.
    apply cl; [apply hl, hi|intro k; apply hj, hl, k].
Qed.

Theorem entry_needs_infinite_whole P Y :
  step P -> keeps_even P -> closed P Y -> enters P Y -> ~listed X.
Proof.
  intros s k c e [l hl]. apply (entry_needs_infinite_yes P Y s k c e).
  exists (filter (keep Y) l). intro x. rewrite filter_In, keep_iff.
  split; [intro; split; auto|tauto].
Qed.

(** On a finite set the two kinds of sum agree. *)
Lemma listed_sum (l:list X) (f:X->R) :
  NoDup l -> (forall x, In x l) -> (forall x, 0<=f x) ->
  forall t, sums f t <-> t=rsum l f.
Proof.
  intros nd all nn t.
  assert (s:sums f (rsum l f)).
  { split; [intros u hu; apply enlarge; auto; intros x _; apply all|].
    intros b cap. apply cap, nd. }
  split; [|intros ->; exact s].
  intros [u least]. destruct s as [u' least'].
  apply Rle_antisym; [apply least, u'|apply least', u].
Qed.

(** The even spread is invariant under a step exactly when the step
    keeps it even: every column of the table sums to one. *)
Lemma step_keeps_even_invariant (l:list X) P :
  NoDup l -> (forall x, In x l) -> (0<length l)%nat -> step P ->
  let m:=INR (length l) in
  keeps_even P <-> forall j, /m*rsum l (fun i=>P i j) = /m.
Proof.
  intros nd all pos [nn rows] m.
  assert (even:keeps_even P <-> forall j, In j l -> rsum l (fun i=>P i j)=1).
  { split.
    - intros k j _. symmetry.
      apply (listed_sum l (fun i=>P i j) nd all (fun i=>nn i j)), k.
    - intros h j. apply (listed_sum l (fun i=>P i j) nd all (fun i=>nn i j)).
      symmetry. apply h, all. }
  assert (mpos:0<m) by (unfold m; apply lt_0_INR; exact pos).
  rewrite even. split.
  - intros h j. rewrite (h j (all j)). ring.
  - intros h j _. apply (Rmult_eq_reg_l (/m)).
    + rewrite (h j). ring.
    + apply Rinv_neq_0_compat. lra.
Qed.

(** The sentence on what would contradict the thesis, on finitely many
    states, from spec:noisy(b). The finish q is one step from the even
    spread. Its collision sum exceeds the even value exactly when some
    column fails to sum to one, and then its entropy is below the even
    value as well. *)
Theorem concentrating_contradicts_thesis (l:list X) P :
  NoDup l -> (forall x, In x l) -> (0<length l)%nat -> step P ->
  let m:=INR (length l) in
  let q:=fun j=> /m*rsum l (fun i=>P i j) in
  (/m<rsum l (fun j=>q j*q j) <-> ~keeps_even P) /\
  (~keeps_even P -> entropy l q<log2 m).
Proof.
  intros nd all pos [nn rows] m q.
  assert (row:forall i, In i l -> rsum l (P i)=1).
  { intros i _. symmetry. apply (listed_sum l (P i) nd all (nn i)), rows. }
  assert (even:keeps_even P <-> forall j, In j l -> rsum l (fun i=>P i j)=1).
  { split.
    - intros k j _. symmetry.
      apply (listed_sum l (fun i=>P i j) nd all (fun i=>nn i j)), k.
    - intros h j. apply (listed_sum l (fun i=>P i j) nd all (fun i=>nn i j)).
      symmetry. apply h, all. }
  pose proof (even_step P nn l pos row) as h. cbv zeta in h.
  destruct h as (_ & eq & ent).
  change (rsum l (fun j=>q j*q j)= /m <->
    (forall j, In j l -> rsum l (fun i=>P i j)=1)) in eq.
  assert (ge:/m<=rsum l (fun j=>q j*q j)).
  { apply Rge_le. exact (proj1 (even_step P nn l pos row)). }
  rewrite even. split; [|exact ent]. split.
  - intros gt k. pose proof (proj2 eq k). lra.
  - intro k. destruct (Req_dec (rsum l (fun j=>q j*q j)) (/m)) as [e|e]; [|lra].
    destruct (k (proj1 eq e)).
Qed.
End Tables.

(** Fourth sentence, in the counting form: with a finite carrier M of the
    reading, the outside O has no finite list of states. *)
Theorem fixed_carrier_infinite_outside (M O:Type) (P:M*O->M*O->R) Y :
  step P -> keeps_even P -> closed P Y -> enters P Y -> listed M -> ~listed O.
Proof.
  intros s k c e fm fo.
  exact (entry_needs_infinite_whole P Y s k c e (finite_product M O fm fo)).
Qed.

(** Third sentence, from spec:quantum(c), in the coordinates of
    QuantumVisits. Y lists the YES basis vectors and N the NO ones. For a
    diagonal input with weights a, d a is the diagonal of the output and
    entry a its other entries. The record spells out what the word "step"
    carries: linearity, positivity, a Hermitian output, trace preservation
    and a YES that stays. The thesis adds that the identity is fixed. *)
Section Operators.
Context {X:Type}.
Variable Y:list X.
Variable d:(X->R)->X->R.
Variable entry:(X->R)->X->X->point.

Record channel (N:list X) : Prop := {
  linear : forall u v c i, d (fun j=>u j+c*v j) i=d u i+c*d v i;
  positive : forall a, (forall i, 0<=a i) -> forall i j, pair_positive d entry a i j;
  hermitian : forall a i j, entry a j i=(fst (entry a i j), -snd (entry a i j));
  trace_kept : forall i, rsum (Y++N) (d (QuantumVisits.unit i))=1;
  yes_stays : forall i, In i Y -> forall j, In j N -> d (QuantumVisits.unit i) j=0 }.
Definition unital := forall i, d (fun _=>1) i=1.
Definition no_input (a:X->R) := (forall i, 0<=a i) /\ forall i, In i Y -> a i=0.
Definition raises (a:X->R) :=
  hit Y d a<>0 \/ exists i j, In i Y /\ (entry a i j<>zero \/ entry a j i<>zero).

Theorem permanent_subspace_no_entry (N:list X) a :
  NoDup (Y++N) -> (forall i, In i (Y++N)) -> channel N -> unital -> no_input a ->
  hit Y d a=0 /\ forall i j, In i Y -> entry a i j=zero /\ entry a j i=zero.
Proof.
  intros nd complete [lin pos herm trace stays] one [prep outside]. split.
  - assert (diag:forall v, (forall i, 0<=v i) -> forall i, 0<=d v i).
    { intros v hv i. pose proof (proj1 (pos v hv i i) 0). lra. }
    assert (linhit:forall u v c, hit Y d (fun j=>u j+c*v j)=hit Y d u+c*hit Y d v).
    { intros u v c. unfold hit. rewrite <- rsum_scal, <- rsum_plus.
      apply rsum_ext_in. intros. apply lin. }
    apply (positive_unital_no_entry (hit Y d) linhit Y N nd complete).
    + intro i. apply rsum_nonneg. apply diag. intros j.
      unfold QuantumVisits.unit. destruct dec; lra.
    + unfold hit. rewrite (rsum_ext_in Y _ (fun _=>1)), sum_constant by auto. ring.
    + intros i h. specialize (trace i).
      assert (add:forall l, rsum (l++N) (d (QuantumVisits.unit i)) =
        rsum l (d (QuantumVisits.unit i))+rsum N (d (QuantumVisits.unit i))).
      { induction l; simpl; [ring|rewrite IHl; ring]. }
      rewrite add, (rsum_zero N _ (stays i h)) in trace. unfold hit. lra.
    + exact outside.
  - exact (channel_support Y N d entry nd complete lin one trace stays pos herm a prep outside).
Qed.

Theorem permanent_entry_rules_out_finite a :
  unital -> no_input a -> raises a ->
  ~exists N, NoDup (Y++N) /\ (forall i, In i (Y++N)) /\ channel N.
Proof.
  intros one input up (N & nd & complete & ch).
  destruct (permanent_subspace_no_entry N a nd complete ch one input) as [zero_hit none].
  destruct up as [h|(i & j & hi & [h|h])]; [contradiction| |];
    destruct (none i j hi); contradiction.
Qed.
End Operators.

(** The sentence on the bilateral shift, as far as QuantumVisits states
    spec:quantum(b). The whole is indexed by a carrier place in Z and an
    outside state. The outside type has one member, which is dimension one.
    The shift acts on the carrier place alone. It is invertible, keeps
    every squared norm, keeps YES inside YES, and sends a NO vector into
    YES. The carrier has no finite list of places. *)
Definition one := Datatypes.unit.
Definition widen (U:(Z->point)->Z->point) (v:Z*one->point) (p:Z*one) : point :=
  U (fun j=>v (j, snd p)) (fst p).
Definition above_wide (v:Z*one->point) := forall o, above (fun j=>v (j, o)).
Definition rung_wide (n:Z) (p:Z*one) : point := rung n (fst p).

Lemma rsum_through {A B} (f:A->B) (g:B->R) l :
  rsum (map f l) g=rsum l (fun x=>g (f x)).
Proof.
  induction l as [|a l IH]; [reflexivity|]. cbn [map]. now rewrite !rsum_cons, IH.
Qed.

Lemma through_one (g:Z*one->R) t : sums g t <-> sums (fun j=>g (j, tt)) t.
Proof.
  assert (e:forall b, upper g b <-> upper (fun j=>g (j, tt)) b).
  { intro b. split.
    - intros cap l nd. rewrite <- (rsum_through (fun j=>(j, tt)) g l). apply cap.
      apply Injective_map_NoDup; [|exact nd]. intros x y k. now inversion k.
    - intros cap l nd.
      rewrite (rsum_ext_in l g (fun p=>g (fst p, tt))) by (intros [j []] _; reflexivity).
      rewrite <- (rsum_through fst (fun j=>g (j, tt)) l). apply cap.
      apply Injective_map_NoDup; [|exact nd]. intros [x []] [y []] k. simpl in k. now subst. }
  unfold sums. split; intros [u least]; split;
    [apply e|intros; apply least; apply e|apply e|intros; apply least; apply e]; auto.
Qed.

Lemma integers_unlisted : ~listed Z.
Proof.
  intros [l all].
  assert (bound:exists m:Z, forall x, In x l -> (x<m)%Z).
  { clear all. induction l as [|a l [m h]]; [exists 0%Z; intros x []|].
    exists (Z.max m (a+1)). intros x [<-|k]; [lia|specialize (h x k); lia]. }
  destruct bound as [m h]. specialize (h m (all m)). lia.
Qed.

Theorem shift_outside_of_dimension_one :
  (forall o:one, o=tt) /\ ~listed Z /\
  (forall v, widen down (widen up v)=v /\ widen up (widen down v)=v) /\
  (forall v t, sums (fun p=>mass (v p)) t <-> sums (fun p=>mass (widen up v p)) t) /\
  (forall v, above_wide v -> above_wide (widen up v)) /\
  ~above_wide (rung_wide 0) /\ widen up (rung_wide 0)=rung_wide 1 /\
  above_wide (rung_wide 1).
Proof.
  destruct ladder_unitary as (_ & inverse & norm).
  destruct ladder_entry as (keeps & _ & _ & outside & moved & inside).
  split; [intros []; reflexivity|]. split; [exact integers_unlisted|]. split.
  { intro v. split; apply functional_extensionality; intros [j []]; unfold widen; simpl.
    - change (down (up (fun k=>v (k, tt))) j=v (j, tt)).
      now rewrite (proj1 (inverse _)).
    - change (up (down (fun k=>v (k, tt))) j=v (j, tt)).
      now rewrite (proj2 (inverse _)). }
  split.
  { intros v t. rewrite (through_one (fun p=>mass (v p))),
      (through_one (fun p=>mass (widen up v p))).
    exact (norm (fun j=>v (j, tt)) t). }
  split; [intros v h o; exact (keeps _ (h o))|].
  split; [intro h; exact (outside (h tt))|].
  split; [|intros o; exact inside].
  apply functional_extensionality. intros [j o]. unfold widen, rung_wide. simpl.
  change (up (rung 0) j=rung 1 j). now rewrite moved.
Qed.

(** The sentence on the heat bath restates spec:thermal-floor. A table
    with rows and columns summing to one on the joint states of memory and
    bath is the thesis's hypothesis there. Q is the bath's gain in mean
    energy and lost the drop in the memory's entropy, in natural units. *)
Theorem bath_room_costs_heat {A B} (LM:list A) (LB:list B) (k T:R)
    (E:B->R) (pM:A->R) (W:A*B->A*B->R) :
  0<k -> 0<T -> LB<>[] -> HeatFloorProof.distribution LM pM ->
  HeatFloorProof.doubly_stochastic (list_prod LM LB) W ->
  let g:=HeatFloorProof.gibbs LB (k*T) E in
  let after:=HeatFloorProof.apply (list_prod LM LB) W (HeatFloorProof.prod_dist pM g) in
  let Q:=HeatFloorProof.mean_energy LB E (HeatFloorProof.margR LM after)
         -HeatFloorProof.mean_energy LB E g in
  let lost:=HeatFloorProof.H LM pM-HeatFloorProof.H LM (HeatFloorProof.margL LB after) in
  Q>=k*T*lost.
Proof.
  intros hk hT hB hp hW g after Q lost. apply Rle_ge.
  exact (HeatFloorProof.heat_floor_doubly_stochastic LM LB k T E pM W hk hT hB hp hW).
Qed.
