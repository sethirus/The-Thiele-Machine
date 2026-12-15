(* SCOPE NOTE: standalone proof scope. The price comparison is an inequality for logarithms of probabilities, including the two boundary probabilities. *)
(** Chapter 2, rows 9b and 48c. Costs below are in nats. *)
From Coq Require Import Reals Psatz Lia Bool.
Open Scope R_scope.

Lemma log_upper x : 0 < x -> ln x <= x-1.
Proof. intro H. pose proof (exp_ineq1_le (ln x)). rewrite exp_ln in * by lra; lra. Qed.

Lemma log_ratio x y : 0 < x -> 0 < y -> ln (x/y) = ln x-ln y.
Proof. intros X Y. unfold Rdiv. rewrite ln_mult, ln_Rinv; auto using Rinv_0_lt_compat; ring. Qed.

Definition cross (p q:R) := -p * ln q - (1-p)*ln(1-q).
Lemma fixed_guess_minimum p q : 0<p<1 -> 0<q<1 -> cross p p <= cross p q.
Proof.
  intros P Q.
  pose proof (log_upper (q/p) (Rdiv_lt_0_compat _ _ (proj1 Q) (proj1 P))) as U.
  assert (0 < (1-q)/(1-p)) as Pos by (apply Rdiv_lt_0_compat; lra).
  pose proof (log_upper _ Pos) as V.
  rewrite log_ratio in U,V by lra.
  pose proof (Rmult_le_compat_l _ _ _ (Rlt_le _ _ (proj1 P)) U) as M.
  assert (0<=1-p) as K by lra.
  pose proof (Rmult_le_compat_l _ _ _ K V) as L.
  assert (p*(q/p-1)+(1-p)*((1-q)/(1-p)-1)=0) by (field; lra).
  unfold cross. lra.
Qed.

Fixpoint prefix_sum (f:nat->R) (n:nat) :=
  match n with O=>0 | S k=>prefix_sum f k + f k end.
Definition unseen (j:nat) := (/2)^j.
Lemma unseen_next j : unseen (S j)=unseen j/2.
Proof. unfold unseen; simpl; field. Qed.
Lemma unseen_pos j : 0<unseen j.
Proof. apply pow_lt; lra. Qed.
Lemma unseen_le j : unseen j<=1.
Proof. induction j; [unfold unseen; simpl; lra|rewrite unseen_next; lra]. Qed.
Lemma unseen_sums n :
  prefix_sum unseen n=2*(1-unseen n) /\
  prefix_sum (fun j=>INR j*unseen j) n=2-2*(INR n+1)*unseen n.
Proof.
  induction n as [|n [A B]]; [compute; split; ring|].
  simpl prefix_sum. rewrite A,B,unseen_next,S_INR. split; field.
Qed.

Definition first_weight n := 1-unseen n.
Definition total_weight n := INR n/2.
Definition fixed_cost n q :=
  -(first_weight n)*ln q-(total_weight n-first_weight n)*ln(1-q).
Lemma iid_cost n q :
  prefix_sum (fun j=>cross (unseen j) q / 2) n = fixed_cost n q.
Proof.
  induction n; [unfold fixed_cost,first_weight,total_weight,unseen; simpl; field|].
  simpl prefix_sum. rewrite IHn. unfold fixed_cost,first_weight,total_weight,cross.
  rewrite S_INR,unseen_next. field.
Qed.
Lemma total_minimum n q : 0 < first_weight n / total_weight n < 1 ->
  0 < total_weight n -> 0<q<1 ->
  fixed_cost n (first_weight n / total_weight n) <= fixed_cost n q.
Proof.
  set (A:=first_weight n). set (T:=total_weight n). intros P Tpos Q.
  pose proof (fixed_guess_minimum _ _ P Q) as M.
  apply (Rmult_le_compat_l T) in M; [|lra]. unfold cross in M.
  assert (T*(A/T)=A) by (field; lra).
  assert (Id : forall z, T * (- (A/T)*ln z - (1-A/T)*ln(1-z)) = -A*ln z-(T-A)*ln(1-z)) by (intro z; field; lra).
  rewrite !Id in M. exact M.
Qed.

Lemma entropy_tail x : 0 < x < 1 ->
  x*(1-x) <= -(1-x)*ln(1-x) <= x.
Proof.
  intro X. pose proof (log_upper (1-x) ltac:(lra)) as Upper.
  pose proof (log_upper (1/(1-x)) ltac:(apply Rdiv_lt_0_compat; lra)) as H.
  rewrite log_ratio,ln_1 in H by lra.
  assert ((1-x)*(1/(1-x))=1) by (field; lra).
  assert (0<=1-x) as P by lra. apply (Rmult_le_compat_l _ _ _ P) in H.
  nra.
Qed.

Lemma log_two : 0<ln 2<=1.
Proof. pose proof (ln_increasing 1 2 ltac:(lra) ltac:(lra)).
  rewrite ln_1 in *. pose proof (log_upper 2 ltac:(lra)). lra.
Qed.

Lemma quadratic_below_pow n : (4<=n)%nat -> (n*n<=2^n)%nat.
Proof. intro N. induction N; simpl Nat.pow in *; nia. Qed.

Lemma small_tail n : (4<=n)%nat -> unseen n * INR n * INR n <= 1.
Proof.
  intro N. pose proof (le_INR _ _ (quadratic_below_pow n N)) as B.
  rewrite mult_INR,pow_INR in B. change (INR 2) with 2 in B.
  assert (H: unseen n*2^n=1).
  { unfold unseen. rewrite <- Rpow_mult_distr. replace (/2*2) with 1 by field.
    apply pow1. }
  pose proof (unseen_pos n). nra.
Qed.

Theorem logarithmic_total n : (4<=n)%nat ->
  let t:=total_weight n in let a:=first_weight n in let u:=INR n in
  Rabs (fixed_cost n (a/t) - (ln u+1-ln 2)) <= 4/u.
Proof.
  intro N. cbv zeta.
  set (u:=INR n). set (e:=unseen n). set (a:=first_weight n). set (t:=total_weight n).
  assert (U:4<=u) by (pose proof (le_INR 4 n N) as K; simpl in K; unfold u; lra).
  assert (T:t=u/2) by reflexivity.
  assert (A:a=1-e) by reflexivity.
  pose proof (small_tail n N) as E. fold e u in E.
  pose proof (unseen_pos n) as Ep. fold e in Ep.
  assert (e<1) by nra. assert (0<a<1) as Ap by lra.
  assert (0<t) as Tp by lra.
  set (p:=a/t). assert (t*p=a) as TpA by (unfold p; field; lra).
  assert (0<p<1) as P by nra.
  pose proof (entropy_tail p P) as B.
  assert (0<=t) as Tle by lra.
  destruct B as [Bl Bh]. apply (Rmult_le_compat_l _ _ _ Tle) in Bl,Bh.
  pose proof (entropy_tail (1-a) ltac:(lra)) as D.
  replace (1-(1-a)) with a in D by ring.
  pose proof log_two as L.
  pose proof (log_upper u ltac:(lra)) as Lu.
  pose proof (ln_increasing 1 u ltac:(lra) ltac:(lra)) as Lp. rewrite ln_1 in Lp.
  assert (Lpform:ln p=ln a-ln u+ln 2).
  { unfold p. rewrite T,!log_ratio by lra. ring. }
  set (b := -(t-a)*ln(1-p)).
  assert (Bform : b=t*(-(1-p)*ln(1-p))).
  { unfold b; replace (t-a) with (t*(1-p)) by nra; ring. }
  rewrite <- Bform in Bl,Bh. rewrite TpA in Bh.
  replace (t*(p*(1-p))) with (a*(1-p)) in Bl by (rewrite <- TpA; ring).
  assert (Inv : u * /u=1) by (field; lra).
  assert (E1:e<=/u) by nra.
  assert (Elog:e*ln u<=/u) by nra.
  assert (PU:p*u=2*a) by nra.
  assert (P2:a*p<=2/u).
  { apply (Rmult_le_reg_r u); [lra|]. replace (a*p*u) with (a*(p*u)) by ring.
    rewrite PU. unfold Rdiv. nra. }
  assert (Diff : fixed_cost n p - (ln u+1-ln 2) =
    -e*ln u+e*ln 2-a*ln a+b-1).
  { unfold fixed_cost; fold a t; rewrite Lpform. unfold b. rewrite A; ring. }
  rewrite Diff. apply Rabs_le. unfold Rdiv in *. nra.
Qed.

Lemma log_unseen j : ln (unseen j) = - INR j * ln 2.
Proof. unfold unseen. rewrite ln_pow,ln_Rinv by lra. ring. Qed.
Lemma clock_tick j : cross (unseen j) (unseen j) <=
  INR j*unseen j*ln 2+unseen j.
Proof.
  unfold cross. rewrite log_unseen.
  destruct j as [|j].
  - change (unseen 0) with 1; simpl INR. ring_simplify; lra.
  - assert (0 < unseen (S j) < 1).
    { rewrite unseen_next. pose proof (unseen_pos j). pose proof (unseen_le j). lra. }
    pose proof (entropy_tail _ H); nra.
Qed.

Theorem clocked_total n :
  prefix_sum (fun j=>cross (unseen j) (unseen j)/2) n <= 1+ln 2.
Proof.
  assert (H : 2*prefix_sum (fun j=>cross (unseen j) (unseen j)/2) n <=
    prefix_sum (fun j=>INR j*unseen j) n*ln 2 + prefix_sum unseen n).
  { induction n; simpl; [lra|]. pose proof (clock_tick n). lra. }
  destruct (unseen_sums n) as [A B]. rewrite A,B in H.
  pose proof (pos_INR n). pose proof (unseen_pos n). pose proof log_two.
  assert (0 <= (INR n+1)*unseen n*ln 2) by (repeat apply Rmult_le_pos; lra). nra.
Qed.

Definition fair := /2.
Lemma fair_min q : 0<q<1 -> ln 2<=cross fair q.
Proof.
  intro Q. pose proof (fixed_guess_minimum fair q ltac:(unfold fair; lra) Q).
  assert (cross fair fair=ln 2).
  { unfold cross,fair. replace (1-/2) with (/2) by field.
    rewrite ln_Rinv by lra. field. }
  lra.
Qed.
Definition overwrite_cost (later:nat) (q0 q1:R) :=
  (-(ln q0+ln q1)+INR later*(cross fair q0+cross fair q1))/2.
Theorem overwrite_floor later q0 q1 : 0<q0<1 -> 0<q1<1 ->
  INR later*ln 2 <= overwrite_cost later q0 q1.
Proof.
  intros Q0 Q1. pose proof (fair_min _ Q0). pose proof (fair_min _ Q1).
  pose proof (log_upper q0 ltac:(lra)). pose proof (log_upper q1 ltac:(lra)).
  unfold overwrite_cost. pose proof (pos_INR later). nra.
Qed.
Theorem overwrite_fair later : overwrite_cost later fair fair=INR (S later)*ln 2.
Proof.
  unfold overwrite_cost,cross,fair. replace (1-/2) with (/2) by field.
  rewrite S_INR,ln_Rinv by lra; field.
Qed.
Definition overwrite (old letter:bool) := letter.
Definition seen_b (old letter:bool) := orb old letter.
Lemma overwrite_keeps_only_constants (read:bool->bool)
  (kept : forall old letter, read old=true -> read (overwrite old letter)=true) :
  read false=read true.
Proof.
  specialize (kept false true) as U. specialize (kept true false) as V.
  unfold overwrite in *. destruct (read false),(read true); intuition congruence.
Qed.
Lemma first_b_is_kept :
  seen_b false false=false /\ seen_b false true=true /\
  forall letter, seen_b true letter=true.
Proof. repeat split. Qed.

Print Assumptions total_minimum.
Print Assumptions logarithmic_total.
Print Assumptions clocked_total.
Print Assumptions overwrite_floor.
Print Assumptions overwrite_fair.
Print Assumptions overwrite_keeps_only_constants.
Print Assumptions first_b_is_kept.

Lemma strict_log_upper x : 0<x -> x<>1 -> ln x < x-1.
Proof.
  intros X D. assert (L:ln x<>0).
  { intro H. apply D. apply ln_inv; try lra. now rewrite ln_1. }
  pose proof (exp_ineq1 (ln x) L). rewrite exp_ln in * by lra; lra.
Qed.
Lemma first_guess_unique p q : 0<p<1 -> 0<q<1 -> p<>q -> cross p p < cross p q.
Proof.
  intros P Q D. assert (U:0<q/p) by (apply Rdiv_lt_0_compat; lra).
  assert (V:0<(1-q)/(1-p)) by (apply Rdiv_lt_0_compat; lra).
  assert (E:q/p<>1).
  { intro H. assert (K:p*(q/p)=q) by (field; lra). rewrite H in K; lra. }
  pose proof (strict_log_upper _ U E) as A. pose proof (log_upper _ V) as B.
  rewrite log_ratio in A,B by lra.
  apply (Rmult_lt_compat_l p) in A; [|lra]. apply (Rmult_le_compat_l (1-p)) in B; [|lra].
  assert (p*(q/p-1)+(1-p)*((1-q)/(1-p)-1)=0) by (field; lra). unfold cross; lra.
Qed.
Theorem optimal_iid_run n : (2<=n)%nat ->
  let p:=first_weight n / total_weight n in
  0<p<1 /\ forall q, 0<q<1 -> fixed_cost n p <= fixed_cost n q /\
    (fixed_cost n p = fixed_cost n q -> q=p).
Proof.
  destruct n as [|n]; [lia|]. intro N. cbv zeta.
  set (a:=first_weight (S n)). set (t:=total_weight (S n)). set (p:=a/t).
  assert (A:0<a<1).
  { unfold a,first_weight. rewrite unseen_next. pose proof (unseen_pos n). pose proof (unseen_le n). lra. }
  assert (T:1<=t).
  { unfold t,total_weight. pose proof (le_INR 2 (S n) N) as L. simpl INR at 1 in L; lra. }
  assert (Prod:t*p=a) by (unfold p; field; lra).
  assert (P:0<p<1) by nra. split; [assumption|]. intros q Q. split.
  - exact (total_minimum (S n) q P ltac:(change (0<t); lra) Q).
  - intro Eq. destruct (Req_dec q p) as [Y|D]; auto. exfalso.
    pose proof (first_guess_unique _ _ P Q ltac:(congruence)) as H.
    assert (Id:forall z,t*cross p z=fixed_cost (S n) z).
    { intro z. unfold cross,fixed_cost; fold a t. unfold p; field; lra. }
    apply (Rmult_lt_compat_l t) in H; [|lra]. now rewrite !Id,Eq in H; lra.
Qed.
Print Assumptions optimal_iid_run.

(* Refit the fixed guess at each horizon. Both error bars contribute. *)
Definition fitted n := fixed_cost n (first_weight n / total_weight n).
Theorem extra_bit (n:nat) (H:(4<=n)%nat) :
  Rabs ((fitted (2*n)%nat - fitted n) / ln 2 - 1) <= 6/(INR n * ln 2).
Proof.
  pose proof (logarithmic_total n H) as A.
  pose proof (logarithmic_total (2*n) ltac:(lia)) as B.
  cbv zeta in A,B. fold (fitted n) in A. fold (fitted (2*n)%nat) in B.
  assert (N:0<INR n) by (apply lt_0_INR;lia).
  assert (P:0<ln 2) by (rewrite <- ln_1; apply ln_increasing; lra).
  rewrite mult_INR in B. change (INR 2) with 2 in B.
  rewrite ln_mult in B by lra.
  replace (4/(2*INR n)) with (2/INR n) in B by (field; lra).
  apply Rabs_le.
  assert (both: forall x y, Rabs x <= y -> -y <= x <= y).
  { intros x y L. pose proof (Rle_abs x). pose proof (Rle_abs (-x)) as R. rewrite Rabs_Ropp in R. lra. }
  apply both in A. apply both in B.
  replace (6/(INR n * ln 2)) with ((6/INR n)/ln 2) by (field; lra).
  set (d:=fitted (2*n)%nat - fitted n).
  replace (d/ln 2-1) with ((d-ln 2)/ln 2) by (field;lra).
  replace (- (6/INR n / ln 2)) with ((- (6/INR n)) / ln 2) by (unfold Rdiv; ring).
  unfold d. split; apply Rmult_le_compat_r; try (left; apply Rinv_0_lt_compat; exact P);
    unfold Rdiv in *; lra.
Qed.
Print Assumptions extra_bit.
