(** Quantum steps in coordinates. The finite unitary case is also proved
    directly in Minimal.QuantumChairs and the Lean support replay. *)
From Coq Require Import Reals Lra Lia List ZArith FunctionalExtensionality.
From Kernel Require Import PermanentCertificationEntropy.
Require Import HeatChecks NoisyVisits.
Import ListNotations.
Open Scope R_scope.

Definition point := (R*R)%type.
Definition zero : point := (0,0).
Definition mass (z:point) := fst z * fst z + snd z * snd z.
Definition up (v:Z->point) (j:Z) := v (Z.pred j).
Definition down (v:Z->point) (j:Z) := v (Z.succ j).
Definition above (v:Z->point) := forall j, (j<=0)%Z -> v j=zero.
Definition rung (n j:Z) : point := if Z.eq_dec n j then (1,0) else zero.

Lemma translate (f:Z->R) (s:Z->Z) (inj:forall x y,s x=s y -> x=y) b :
  upper f b -> upper (fun i=>f (s i)) b.
Proof.
  intros cap l nd. rewrite <- (rsum_map l s f). apply cap.
  induction nd; simpl;constructor;auto.
  intro h. apply in_map_iff in h. destruct h as [y [e h]].
  apply inj in e. subst;contradiction.
Qed.

Theorem ladder_unitary :
  (forall (a:point->point->point) v w,
    up (fun j=>a (v j) (w j))=fun j=>a (up v j) (up w j)) /\
  (forall v,down (up v)=v /\ up (down v)=v) /\
  (forall v t, sums (fun j=>mass (v j)) t <-> sums (fun j=>mass (up v j)) t).
Proof.
  split; [reflexivity|]. split.
  - intro v. split;apply functional_extensionality; intro j; unfold down,up;
      now rewrite ?Z.pred_succ, ?Z.succ_pred.
  - intros v t.
    assert (e:forall b, upper (fun j=>mass (v j)) b <-> upper (fun j=>mass (up v j)) b).
    { intro b. split.
      - apply (translate (fun j=>mass (v j)) Z.pred). intros;lia.
      - intro h. pose proof (translate _ Z.succ (fun x y e=>Z.succ_inj x y e) _ h) as k.
        intros l nd. specialize (k l nd). rewrite (rsum_ext_in _ _ (fun j=>mass (v j))) in k; [auto|intros;unfold up;now rewrite Z.pred_succ]. }
    unfold sums. split;intros [u l];split;[apply e|intros;apply l;apply e|apply e|intros;apply l;apply e];auto.
Qed.

Theorem ladder_entry :
  (forall v,above v -> above (up v)) /\
  (forall v,above v -> v 0%Z=zero) /\
  sums (fun j=>mass (rung 0 j)) 1 /\
  ~above (rung 0) /\ up (rung 0)=rung 1 /\ above (rung 1).
Proof.
  split; [intros v h j hj; apply h;lia|].
  split; [intros v h;apply h;lia|].
  assert (r:mass (rung 0 0)=1) by (unfold rung; destruct Z.eq_dec;[unfold mass;simpl;ring|congruence]).
  split.
  - split.
    + intros l nd. destruct (in_dec Z.eq_dec 0%Z l) as [hi|ho].
      * rewrite (rsum_ext_in _ _ (fun j=>if dec 0%Z j then 1 else 0)).
        -- right. now apply diagonal.
        -- intros j _. destruct dec as [<-|ne];auto. unfold rung. destruct Z.eq_dec;[contradiction|].
           unfold mass,zero;simpl;ring.
      * rewrite rsum_zero;[lra|]. intros j hj. unfold rung. destruct Z.eq_dec;[subst;contradiction|].
        unfold mass,zero;simpl;ring.
    + intros b cap. specialize (cap [0%Z] ltac:(constructor; [intro k;inversion k|constructor])).
      rewrite rsum_cons,rsum_nil,r in cap. lra.
  - split; [intro h;specialize (h 0%Z ltac:(lia)); rewrite h in r;unfold mass,zero in r;simpl in r;lra|].
    split.
    + apply functional_extensionality. intro j. unfold up,rung. repeat destruct Z.eq_dec;try lia;auto.
    + intros j hj. unfold rung. destruct Z.eq_dec;[lia|auto].
Qed.

(** The input basis is chosen separately for each NO preparation, by
    diagonalizing that input inside NO. The output need not be diagonal.
    F is the YES weight after the map on a diagonal input. *)
Section Readout.
Context {X:Type}.
Definition unit (i j:X) : R := if dec i j then 1 else 0.
Variable F : (X -> R) -> R.
Hypothesis linear : forall u v c,
  F (fun j=>u j+c*v j)=F u+c*F v.

Lemma expand (l:list X) (a:X->R) (nd:NoDup l) (complete:forall i,In i l) :
  F a=rsum l (fun i=>a i*F (unit i)).
Proof.
  assert (z:F (fun _=>0)=0).
  { specialize (linear (fun _=>0) (fun _=>0) 1). cbv beta in linear.
    replace (fun _ : X=>0+1*0) with (fun _:X=>0) in linear by
      (apply functional_extensionality;intro;ring). lra. }
  set (coordinates:=fun u j=>rsum u (fun i=>a i*unit i j)).
  assert (eq:forall u,F (coordinates u)=rsum u (fun i=>a i*F (unit i))).
  { induction u as [|i u IH]; [exact z|].
    replace (coordinates (i::u)) with (fun j=>coordinates u j+a i*unit i j).
    - rewrite linear,IH,rsum_cons. ring.
    - apply functional_extensionality. intro j. unfold coordinates. rewrite rsum_cons. ring. }
  rewrite <- eq. f_equal. apply functional_extensionality. intro j. unfold coordinates.
  rewrite (rsum_ext_in _ _ (fun i=>if dec j i then a j else 0)).
  - symmetry. apply diagonal;auto.
  - intros i _. unfold unit. repeat destruct dec;subst;try congruence;ring.
Qed.

Theorem positive_unital_no_entry (Y N:list X)
    (nd:NoDup (Y++N)) (complete:forall i,In i (Y++N))
    (positive:forall i,0<=F (unit i))
    (unital:F (fun _=>1)=INR (length Y))
    (stays:forall i,In i Y -> F (unit i)=1)
    (a:X->R) (outside:forall i,In i Y->a i=0) :
  F a=0.
Proof.
  assert (add:forall (l:list X) g,rsum (l++N) g=rsum l g+rsum N g).
  { induction l;intros;simpl;[ring|rewrite IHl;ring]. }
  rewrite (expand _ _ nd complete),add in unital.
  rewrite (rsum_ext_in Y _ (fun _=>1)),sum_constant in unital
    by (intros;rewrite stays by auto; ring).
  rewrite (expand _ _ nd complete). apply rsum_zero.
  intros i hi. apply in_app_iff in hi. destruct hi as [h|h].
  - rewrite outside by auto. ring.
  - assert (F (unit i)=0).
    { destruct (Rle_lt_or_eq_dec _ _ (positive i)) as [p|p];[|lra].
      assert (0<rsum N (fun j=>1*F (unit j))).
      { apply rsum_pos_witness.
        - intros j _. specialize (positive j). lra.
        - exists i. split;auto;lra. }
      lra. }
    rewrite H. ring.
Qed.

End Readout.

(** A real quadratic form on two coordinates, tested with real or purely
    imaginary first coordinate. A zero diagonal kills both cross terms. *)
Lemma cross_term (b d:R) (q:forall t:R,0<=d+2*t*b) : b=0.
Proof.
  destruct (Req_dec b 0);auto.
  specialize (q ((-1-d)/(2*b))).
  replace (d+2*((-1-d)/(2*b))*b) with (-1) in q by (field;auto). lra.
Qed.

Section Channel.
Context {X:Type}.
Variable Y N:list X.
Variable d:(X->R)->X->R.
Variable entry:(X->R)->X->X->point.
Definition hit a:=rsum Y (d a).
Definition pair_positive a i j :=
  (forall t:R,0<=d a j+2*t*fst (entry a i j)+t*t*d a i) /\
  (forall t:R,0<=d a j+2*t*snd (entry a i j)+t*t*d a i).
Theorem channel_support
    (nd:NoDup (Y++N)) (complete:forall i,In i (Y++N))
    (lin:forall u v c i,d (fun j=>u j+c*v j) i=d u i+c*d v i)
    (identity:forall i,d (fun _=>1) i=1)
    (trace:forall i,rsum (Y++N) (d (unit i))=1)
    (stays:forall i,In i Y -> forall j,In j N -> d (unit i) j=0)
    (positive:forall a, (forall i,0<=a i) -> forall i j, pair_positive a i j)
    (hermitian:forall a i j,entry a j i=(fst (entry a i j),-snd (entry a i j)))
    (a:X->R) (prep:forall i,0<=a i) (outside:forall i,In i Y->a i=0) :
    forall i j,In i Y -> entry a i j=zero /\ entry a j i=zero.
Proof.
  assert (diag:forall v,(forall i,0<=v i)->forall i,0<=d v i).
  { intros v hv i. pose proof (proj1 (positive v hv i i) 0). lra. }
  assert (zero_hit:hit a=0).
  { assert (linhit:forall u v c,hit (fun j=>u j+c*v j)=hit u+c*hit v).
    { intros u v c. unfold hit. rewrite <- rsum_scal, <- rsum_plus. apply rsum_ext_in. auto. }
    apply (positive_unital_no_entry hit linhit Y N nd complete).
    - intro i. apply rsum_nonneg. apply diag. intros j. unfold unit. destruct dec; lra.
    - unfold hit. rewrite (rsum_ext_in Y _ (fun _=>1)),sum_constant by auto. ring.
    - intros i h. specialize (trace i).
      assert (add:forall l, rsum (l++N) (d (unit i)) =
        rsum l (d (unit i))+rsum N (d (unit i))).
      { induction l;simpl;[ring|rewrite IHl;ring]. }
      rewrite add,(rsum_zero N _ (stays i h)) in trace. unfold hit. lra.
    - exact outside. }
  intros i j h.
  assert (z:d a i=0).
  { destruct (Rle_lt_or_eq_dec _ _ (diag a prep i)) as [p|p];[|lra].
    pose proof (rsum_pos_witness Y (d a) (fun i _=>diag a prep i)
      (ex_intro _ i (conj h p))). unfold hit in zero_hit. lra. }
  destruct (positive a prep i j) as [re im].
  assert (x:fst (entry a i j)=0) by
    (apply cross_term with (d a j); intro t; specialize (re t); rewrite z in re; lra).
  assert (y:snd (entry a i j)=0) by
    (apply cross_term with (d a j); intro t; specialize (im t); rewrite z in im; lra).
  rewrite (hermitian a i j),x,y,Ropp_0. split;[rewrite (surjective_pairing (entry a i j)),x,y|];reflexivity.
Qed.
End Channel.
