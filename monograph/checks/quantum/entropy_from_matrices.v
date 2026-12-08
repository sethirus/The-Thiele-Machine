(* SCOPE NOTE: standalone proof scope. The noise step acts on positive Hermitian matrices. Its entropy estimate instantiates the scalar and tensor-layer bounds. *)
Require Import Reals Lra List.
From mathcomp Require Import all_ssreflect all_algebra.
Require Import ch21_matrix_resolvent ch21_dephasing_share ch21_tensor_layer ch21_dephasing_after_the_tick hermitian_resolvent.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory Num.Theory Order.Theory ResolventMatrix.
Delimit Scope R_scope with coqR.
Local Open Scope ring_scope.

(** A complex scalar field over the real numbers used for logarithms.
    The coordinates only express elementary arithmetic of the real part. *)
Record real_coordinates (K:numClosedFieldType) := {
  read_real : K -> R;
  write_real : R -> K;
  read_zero : read_real 0=0%coqR;
  read_one : read_real 1= 1%coqR;
  read_add : forall z w, read_real (z+w)=(read_real z+read_real w)%coqR;
  read_neg : forall z, read_real (-z)=(-read_real z)%coqR;
  read_mul : forall z w, z \is Num.real -> read_real (z*w)=(read_real z*read_real w)%coqR;
  read_inv : forall z, z \is Num.real -> z!=0 -> read_real z^-1=(/read_real z)%coqR;
  read_order : forall z w, z \is Num.real -> w \is Num.real ->
       ((z<=w) <-> (read_real z<=read_real w)%coqR);
  read_strict : forall z w, z \is Num.real -> w \is Num.real ->
       ((z<w) <-> (read_real z<read_real w)%coqR);
  write_range : forall x, write_real x \is Num.real;
  read_written : forall x, read_real (write_real x)=x
}.

Section Memory.
Variable K:numClosedFieldType.
Variable coords : real_coordinates K.
Local Notation read := (read_real coords).
Variable n:nat.
Implicit Types (A U : 'M[K]_n) (s r:K).

Definition list_sum {I:Type} (f:I->R) (xs:list I) :=
  List.fold_right (fun i t => (f i+t)%coqR) 0%coqR xs.
Lemma read_sum (I:eqType) (xs:list I) (f:I->K) :
 read (\sum_(i<-xs) f i)=list_sum (fun i=>read (f i)) xs.
Proof. elim: xs=> [|i xs ih];[by rewrite big_nil read_zero|by rewrite big_cons read_add ih]. Qed.
Lemma moment_sum (I:Type) (f:R->R) (g:I->R) xs :
 EntropySpectrum.moment f (List.map g xs) = list_sum (fun i=>f (g i)) xs.
Proof. by elim: xs=> [|i xs ih] //=; rewrite ih. Qed.

Definition levels A := List.map (fun i => read (level A i)) (index_enum [finType of 'I_n]).
Lemma levels_good A : adjoint A=A -> semidefinite A -> List.Forall (Rle 0) (levels A).
Proof.
move=> h ps; apply/List.Forall_forall=> x /List.in_map_iff [i [<- _]].
have le := level_nonneg h ps i.
have re := ger0_real le.
have ord := (proj1 (@read_order _ coords 0 _ (real0 _) re)) le.
by rewrite read_zero in ord.
Qed.
Lemma levels_trace A : adjoint A=A -> EntropySpectrum.mass (levels A)=read (\tr A).
Proof. move=> h; rewrite level_trace // read_sum /levels /EntropySpectrum.mass moment_sum; reflexivity. Qed.
Lemma levels_inverse A r : adjoint A=A -> semidefinite A -> 0<r ->
 EntropySpectrum.resolvent (levels A) (read r)=read (\tr (invmx (A+r%:M))).
Proof.
move=> h ps hr; rewrite shifted_level_trace // read_sum /levels /EntropySpectrum.resolvent moment_sum.
suff eq : forall i, read ((level A i+r)^-1) = (/ (read (level A i) + read r))%coqR.
  elim: (index_enum _) => [|i xs ih] //=; by rewrite eq ih.
move=> i; have le:=level_nonneg h ps i; have p:=ltr_wpDl le hr.
by rewrite read_inv ?(gtr0_real p) ?(lt0r_neq0 p) // read_add.
Qed.

Lemma same_trace U A s : adjoint U=U -> U *m U= 1%:M ->
  \tr (output U A s)=\tr (mean U A).
Proof.
move=> hu sqU.
have uunit : U \in unitmx := (mulmx1_unit sqU).1.
have ui : adjoint U=invmx U by rewrite hu (inverse_of_right sqU).
have trflip : \tr (flip U A)=\tr A by rewrite /flip ui similarity_trace.
have trmean : \tr (mean U A)=\tr A.
  by rewrite /mean mxtraceZ linearD /= trflip -mulr2n -[\tr A *+ 2]mulr_natr mulrCA mulVf ?pnatr_eq0 // mulr1.
have traxis : \tr (contrast U A)=0 by rewrite /contrast linearB /= trmean subrr.
rewrite /output linearD /=.
by rewrite [\tr (s*:contrast U A)]mxtraceZ traxis mulr0 addr0.
Qed.

Lemma mode_inputs s y : -1<=s<=1 -> -1<y<1 ->
 (-1<=read s<=1)%coqR /\ (-1<read y<1)%coqR.
Proof.
move=> /andP [lo hi] /andP [ly uy]; have sr:=ler1_real hi; have yr:=ler1_real (ltW uy).
have real_one : (1:K) \is Num.real := real1 _.
have real_neg : (-1:K) \is Num.real by rewrite realN real1.
have a := (proj1 (@read_order _ coords _ _ real_neg sr)) lo.
have b := (proj1 (@read_order _ coords _ _ sr real_one)) hi.
have c := (proj1 (@read_strict _ coords _ _ real_neg yr)) ly.
have d := (proj1 (@read_strict _ coords _ _ yr real_one)) uy.
rewrite ?read_neg ?read_one in a b c d; by repeat split.
Qed.

Definition plus_sum (s:R) (rows:list (R*R)) := list_sum (fun row=>(fst row/(1+s*snd row))%coqR) rows.
Definition abs_modes (rows:list (R*R)) := List.map (fun row=>(fst row,(snd row*snd row)%coqR)) rows.
Lemma paired_modes rows (s:R) : (-1<=s<=1)%coqR ->
 List.Forall (fun row=>(0<=fst row /\ -1<snd row<1)%coqR) rows ->
 ((plus_sum s rows + plus_sum (-s) rows)/2 - plus_sum 0 rows)%coqR =
   ResolventModes.weighted s (abs_modes rows).
Proof.
move=> hs hr; elim: rows / hr=> [|[w y] rows [hw hy] hr ih].
- cbn; field.
- change ((((w/(1+s*y)+plus_sum s rows)+(w/(1+-s*y)+plus_sum (-s) rows))/2
    -(w/(1+0*y)+plus_sum 0 rows))%coqR =
    (w*ResolventModes.mode s (y*y) + ResolventModes.weighted s (abs_modes rows))%coqR).
  rewrite -ih /ResolventModes.mode; cbn [snd] in hy.
  have bound : (-1<s*y<1)%coqR.
    destruct (Rle_dec 0 s), (Rle_dec 0 y); nra.
  field; nra.
Qed.

Definition inverse_read U A s r := read (\tr (invmx (output U A s+r%:M))).
Lemma inverse_even U A s r : adjoint U=U -> U *m U= 1%:M ->
 inverse_read U A (-s) r=inverse_read U A s r.
Proof. move=> hu u2; unfold inverse_read,output; by rewrite ![mean U A+_*:contrast U A+_]addrAC (even_inverse_trace _ _ _ hu u2). Qed.

Lemma actual_modes U A r : adjoint A=A -> semidefinite A -> 0<r ->
 exists rows:list (R*R), List.Forall (fun row=>(0<=fst row /\ -1<snd row<1)%coqR) rows /\
 forall s, -1<=s<=1 -> inverse_read U A s r = plus_sum (read s) rows.
Proof.
move=> h p hr; have [w [y [wpos [yb expansion]]]] := density_matrix_modes U h p hr.
pose rows := List.map (fun i=>(read (w i),read (y i))) (index_enum [finType of 'I_n]).
exists rows; split.
  apply/List.Forall_forall=> row /List.in_map_iff [i [<- _]]; simpl.
  have wy:=wpos i; have re:=gtr0_real wy.
  have wr:= (proj1 (@read_strict _ coords 0 _ (real0 _) re)) wy; rewrite read_zero in wr.
  have trivial : -(1:K)<=(0:K)<=(1:K).
    apply/andP; split; [rewrite oppr_le0; exact: ler01|exact: ler01].
  have [_ bound]:=mode_inputs trivial (yb i).
  by split; [apply Rlt_le|].
move=> s hs; rewrite /inverse_read /output addrAC (expansion _ hs) read_sum /plus_sum /rows.
have entry i : read (w i / (1+s*y i))=(read (w i)/(1+read s*read (y i)))%coqR.
  have /andP [_ sh]:=hs; have sr:=ler1_real sh; have /andP [_ yi]:=yb i.
  have yr:=ler1_real (ltW yi); have wr:=gtr0_real (wpos i).
  rewrite read_mul // read_inv ?realD ?real1 ?realM //; last exact: mode_denominator hs (yb i).
  by rewrite read_add read_mul // read_one.
elim: (index_enum _) => [|i xs ih] //=; by rewrite entry ih.
Qed.
Lemma weighted_from_read U A s r rows :
 adjoint U=U -> U *m U= 1%:M -> -1<=s<=1 ->
 List.Forall (fun row=>(0<=fst row /\ -1<snd row<1)%coqR) rows ->
 (forall t, -1<=t<=1 -> inverse_read U A t r=plus_sum (read t) rows) ->
 (inverse_read U A s r-inverse_read U A 0 r)%coqR = ResolventModes.weighted (read s) (abs_modes rows).
Proof.
move=> hu u2 hs good expn.
have zero : -(1:K)<=(0:K)<=(1:K) by apply/andP; split; [rewrite oppr_le0|]; exact: ler01.
have neg : -1<= -s<=1.
  have /andP [lo hi]:=hs; apply/andP; split; [by rewrite lerN2|by rewrite lerNl].
have /andP [lo hi]:=hs; have sr:=ler1_real hi.
have rn : (-1:K) \is Num.real by rewrite realN real1.
have h1 := (proj1 (@read_order _ coords _ _ rn sr)) lo.
have h2 := (proj1 (@read_order _ coords _ _ sr (real1 _))) hi.
rewrite read_neg read_one in h1; rewrite read_one in h2.
rewrite -(paired_modes (s:=read s) (conj h1 h2) good).
have refl:=inverse_even A s r hu u2; rewrite expn // (expn _ hs) read_neg in refl.
rewrite (expn _ zero) read_zero (expn _ hs) refl; field.
Qed.

Definition von_neumann_nats A := (-EntropySpectrum.neg_entropy (levels A))%coqR.
Theorem single_site_entropy U A s : adjoint U=U -> U *m U= 1%:M ->
 adjoint A=A -> semidefinite A -> -1<=s<=1 ->
 (von_neumann_nats (mean U A) - von_neumann_nats (output U A s) <=
    read s*read s*(von_neumann_nats (mean U A)-von_neumann_nats A))%coqR.
Proof.
move=> hu u2 ha pos hs.
have sz : -(1:K)<=(0:K)<=(1:K) by apply/andP; split; [rewrite oppr_le0|]; exact: ler01.
have so : -(1:K)<=(1:K)<=(1:K).
  have /andP [l z]:=sz; apply/andP; split; [exact: le_trans l z|exact: lexx].
have /andP [_ sh]:=hs; have sr:=ler1_real sh.
have center : output U A 0=mean U A by rewrite /output scale0r addr0.
have tip : output U A 1=A by rewrite /output scale1r mean_plus.
have hh t (tt:-1<=t<=1) : adjoint (output U A t)=output U A t.
  by apply: output_herm ha _; apply: ler1_real; case/andP: tt.
have p t (tt:-1<=t<=1) := output_psd U pos tt.
have claim : (EntropySpectrum.neg_entropy (levels (output U A s)) -
      EntropySpectrum.neg_entropy (levels (output U A 0)) <=
       read s*read s*(EntropySpectrum.neg_entropy (levels (output U A 1)) -
      EntropySpectrum.neg_entropy (levels (output U A 0))))%coqR.
  apply: EntropySpectrum.entropy_from_resolvents.
  - exact: levels_good (hh _ hs) (p _ hs).
  - exact: levels_good (hh _ sz) (p _ sz).
  - exact: levels_good (hh _ so) (p _ so).
  - by rewrite /levels !List.map_length.
  - by rewrite /levels !List.map_length.
  - rewrite (levels_trace (hh _ hs)) (levels_trace (hh _ sz)).
    by rewrite (same_trace A s hu u2) (same_trace A 0 hu u2).
  - rewrite (levels_trace (hh _ so)) (levels_trace (hh _ sz)).
    by rewrite (same_trace A 1 hu u2) (same_trace A 0 hu u2).
  - move=> t ht; pose r:=write_real coords t.
    have posr : 0<r.
      apply: (proj2 (@read_strict _ coords 0 r (real0 _) (write_range _ _))).
      by rewrite read_zero /r read_written.
    have [rows [good expansion]] := actual_modes U ha pos posr.
    have val u (H:-1<=u<=1) : EntropySpectrum.resolvent (levels (output U A u)) t =
      inverse_read U A u r.
      by rewrite -[t](read_written coords t) levels_inverse //; [apply: hh|apply: p].
    rewrite (val _ hs) (val _ sz) (val _ so).
    rewrite (weighted_from_read hu u2 hs good expansion) (weighted_from_read hu u2 so good expansion) read_one.
    apply: ResolventModes.spectral_contraction.
    + have rn : (-1:K) \is Num.real by rewrite realN real1.
      have z:= (proj1 (@read_order _ coords _ _ rn sr)) ((andP hs).1).
      have o:= (proj1 (@read_order _ coords _ _ sr (real1 _))) sh.
      by rewrite read_neg read_one in z; rewrite read_one in o; split.
    + clear expansion; elim: rows / good=> [|[w y] xs [wp yp] hx ih]; constructor=>//.
      cbn in wp,yp |- *; split=>//; nra.
rewrite center tip in claim; unfold von_neumann_nats; nra.
Qed.
End Memory.
Print Assumptions single_site_entropy.


Section DensityLayer.
Variable K:numClosedFieldType.
Variable coords:real_coordinates K.
Variable n:nat.
Variable label:nat -> 'I_n -> bool.
Variable s:K.
Hypothesis coeff:-1<=s<=1.
Definition ensemble := {A:'M[K]_n | adjoint A=A /\ semidefinite A}.
Lemma ensemble_ext (x y:ensemble) : proj1_sig x=proj1_sig y -> x=y.
Proof.
case: x=> x hx; case: y=> y hy /= e; subst y; f_equal; exact: Classical_Prop.proof_irrelevance.
Qed.
Definition channel (i:nat) (a:K) (ha:-1<=a<=1) (x:ensemble) : ensemble.
Proof.
case: x=> A [h p]; exists (output (phase_gate K (label i)) A a); split.
- apply: output_herm h _; exact: ler1_real (andP ha).2.
- exact: output_psd p ha.
Defined.
Lemma zrange : -(1:K)<=(0:K)<=(1:K).
Proof. apply/andP; split; [rewrite oppr_le0|]; exact: ler01. Qed.
Definition noise i := channel i coeff.
Definition erase i := channel i zrange.
Definition entropy (x:ensemble) := von_neumann_nats coords (proj1_sig x).
Lemma channel_val i a ha (x:ensemble) : proj1_sig (@channel i a ha x) =
  output (phase_gate K (label i)) (proj1_sig x) a.
Proof. by case: x=> A [h p]. Qed.
Local Opaque channel output phase_gate.
Lemma coord i a ha x u v : proj1_sig (@channel i a ha x) u v =
 if label i u == label i v then proj1_sig x u v else a * proj1_sig x u v.
Proof. by rewrite channel_val site_entries. Qed.
Lemma erase_after i x : erase i (noise i x) = erase i x.
Proof.
apply: ensemble_ext; apply/matrixP=> j k; rewrite /erase /noise !coord.
by case: (label i j == label i k); rewrite ?mul0r.
Qed.
(** A noise step leaves every diagonal matrix entry unchanged. *)
Lemma step_diagonal_invariant i x u :
 proj1_sig (noise i x) u u = proj1_sig x u u.
Proof. by rewrite /noise coord eqxx. Qed.
Lemma commute i j x : erase i (noise j x)=noise j (erase i x).
Proof.
apply: ensemble_ext; apply/matrixP=> a b; rewrite /erase /noise !coord.
by case: (label i a == label i b); case: (label j a == label j b); rewrite ?mul0r ?mulr0.
Qed.
Local Transparent output.
Lemma single i x : (TensorLayer.defect erase entropy i (noise i x) <=
  read_real coords s*read_real coords s*TensorLayer.defect erase entropy i x)%coqR.
Proof.
rewrite /TensorLayer.defect erase_after /entropy /erase /noise !channel_val.
case: x=> A [h p]; cbn [proj1_sig].
rewrite /output scale0r addr0.
apply: single_site_entropy; [exact: phase_adjoint|exact: phase_square|exact: h|exact: p|exact: coeff].
Qed.
Theorem tensor_entropy
 (other:forall i j x, i<>j ->
    (TensorLayer.defect erase entropy i (noise j x)<=TensorLayer.defect erase entropy i x)%coqR)
 ids : List.NoDup ids -> forall x,
 ((1-read_real coords s*read_real coords s)*TensorLayer.coherence erase entropy ids x <=
   entropy (TensorLayer.noisy noise ids x)-entropy x)%coqR.
Proof.
intro uniq; apply: TensorLayer.layer_gain; try assumption; try nra.
- exact: erase_after.
- move=> i j x _; exact: commute.
- exact: single.
Qed.
(** The control between noise layers is allowed to raise entropy. The read
    bound is measured after each layer, including the last. *)
Theorem matrix_tick_budget ids (unique:List.NoDup ids)
 (other:forall i j x,i<>j ->
    (TensorLayer.defect erase entropy i (noise j x)<=TensorLayer.defect erase entropy i x)%coqR)
 (run:nat->ensemble) T p M ell (chance:(0<=p<=1)%coqR)
 (coefficient:read_real coords s=(1-2 * p)%coqR)
 (control:forall j,Nat.lt j T ->
   (entropy (TensorLayer.noisy noise ids (run j))<=entropy (run (S j)))%coqR)
 (readout:forall j,Nat.lt j T ->
   (ell<=TensorLayer.coherence erase entropy ids (TensorLayer.noisy noise ids (run j)))%coqR)
 (capacity:(entropy (run T)<=M)%coqR) :
 (4 * p*(1-p)*INR T*ell<=(1-2 * p)^2*(M-entropy (run O)))%coqR.
Proof.
 apply: (RealBudget.ticks_bound (fun j=>entropy(run j))
   (fun j=>TensorLayer.coherence erase entropy ids (run j))
   (fun j=>TensorLayer.coherence erase entropy ids (TensorLayer.noisy noise ids (run j))))=>//.
 - move=> j hj; have c:=control j hj.
   rewrite /TensorLayer.coherence (@TensorLayer.layer_diagonal _ erase noise erase_after) //.
   + lra.
   + move=> i k x _; exact: commute.
 - move=> j _; rewrite -coefficient.
   replace ((read_real coords s)^2)%coqR with (read_real coords s*read_real coords s)%coqR by ring.
   apply: TensorLayer.tensorizes; try assumption; try nra.
   + exact: erase_after.
   + move=> i k x _; exact: commute.
   + exact: single.
Qed.
(** The printed fidelity bounds use bits. Matrix logarithms above use nats. *)
Section DecodedRun.
Variable ids:list nat.
Hypothesis distinct_sites:List.NoDup ids.
Hypothesis monotone_elsewhere:forall i j x,i<>j ->
    (TensorLayer.defect erase entropy i (noise j x)<=TensorLayer.defect erase entropy i x)%coqR.
Variable run:nat->ensemble.
Variable T:nat.
Variables p room F:R.
Variable comparison:nat->R.
Hypothesis chance:(0<=p<=1)%coqR.
Hypothesis coeff_p:read_real coords s=(1-2 * p)%coqR.
Hypothesis control:forall j,Nat.lt j T ->
   (entropy (TensorLayer.noisy noise ids (run j))<=entropy (run (S j)))%coqR.
Hypothesis cap:(entropy (run T)<=room*ln 2)%coqR.
Hypothesis measured:forall j,Nat.lt j T ->
    (F*(ln F-ln(comparison j))+(1-F)*(ln(1-F)-ln(1-comparison j))<=
      TensorLayer.coherence erase entropy ids (TensorLayer.noisy noise ids (run j)))%coqR.
Lemma decoded_bits ell :
 (forall j,Nat.lt j T -> (ell<=BinaryRead.cost F (comparison j))%coqR) ->
 (4 * p*(1-p)*INR T*ell<=(1-2 * p)^2*(room-entropy (run O)/ln 2))%coqR.
Proof.
 intro read. have base:=BinaryRead.positive_base.
 have r j (h:Nat.lt j T) : (ln 2*ell<=TensorLayer.coherence erase entropy ids
       (TensorLayer.noisy noise ids (run j)))%coqR.
   eapply Rle_trans; [apply Rmult_le_compat_l; [lra|exact: read j h]|].
   rewrite BinaryRead.cost_in_nats; exact: measured.
 have H:=matrix_tick_budget distinct_sites monotone_elsewhere chance coeff_p control r cap.
 apply Rmult_le_reg_r with (ln 2); first exact base.
 replace (((1-2 * p)^2*(room-entropy (run O)/ln 2))*ln 2)%coqR
   with ((1-2 * p)^2*(room*ln 2-entropy (run O)))%coqR by (field;lra).
 nra.
Qed.
Theorem decoded_one_bit : (1/2<=F<=1)%coqR ->
 (forall j,Nat.lt j T -> (0<comparison j<=1/2)%coqR) ->
 (4 * p*(1-p)*INR T*(1-BinaryRead.entropy F)<=
   (1-2 * p)^2*(room-entropy (run O)/ln 2))%coqR.
Proof.
 move=> good sep; apply: decoded_bits=> j h; apply: BinaryRead.one_bit_readout good (sep j h).
Qed.
Theorem decoded_k_bits k : (0<=F<=1)%coqR ->
 (forall j,Nat.lt j T -> (0<comparison j<1 /\ comparison j<=/(2^k))%coqR) ->
 (4 * p*(1-p)*INR T*(INR k*F-BinaryRead.entropy F)<=
  (1-2 * p)^2*(room-entropy (run O)/ln 2))%coqR.
Proof.
 move=> good sep; apply: decoded_bits=> j h; have [inside small]:=sep j h.
 exact: BinaryRead.k_bit_readout good inside small.
Qed.
(** Select a particular decoded comparison from the run, measured in trace
    norm. Binary data processing supplies half the squared distance in nats. *)
Theorem nearby_comparison {X : Type} (family : nat -> X) (distance : X -> R)
    (separable : X -> Prop) :
  Nat.lt O T ->
  (forall j, Nat.lt j T -> separable (family j)) ->
  (forall j, Nat.lt j T ->
    ((distance (family j))^2 / 2 <= TensorLayer.coherence erase entropy ids
        (TensorLayer.noisy noise ids (run j)))%coqR) ->
  exists j, Nat.lt j T /\ separable (family j) /\
    (4 * p * (1 - p) * INR T * (distance (family j))^2 <=
       2 * ((1 - 2 * p)^2 * (room * ln 2 - entropy (run O))))%coqR.
Proof.
  move=> steps sep cost.
  eapply ComparisonTime.some_comparison; [exact steps | exact sep |].
  move=> ell lower.
  have read j (h:Nat.lt j T) := Rle_trans _ _ _ (lower j h) (cost j h).
  exact: (matrix_tick_budget distinct_sites monotone_elsewhere chance coeff_p control read cap).
Qed.
End DecodedRun.
End DensityLayer.
Print Assumptions tensor_entropy.

Print Assumptions matrix_tick_budget.

Print Assumptions decoded_one_bit.
Print Assumptions decoded_k_bits.
Print Assumptions nearby_comparison.
