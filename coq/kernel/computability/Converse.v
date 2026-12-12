(** Converse: what a Thiele machine with effective rules does, a finite
    Turing machine does too.

    A Thiele machine is effective here when its states, instructions and
    readings are named by numbers and three W programs compute its rules on
    those names: the next state from a state and an instruction, the price
    of an instruction, and the reading of a state.  A program computes a
    rule when, started from any store holding the arguments in registers 0
    and 1, it finishes with the answer in register 0.

    Results (closed):
      exec_frame               a program leaves every register at or above
                               its register bound as it found it.
      effective_run_simulated  for an effective Thiele machine, one finite
                               Turing table takes a state and a list of
                               instructions and halts holding the state the
                               run ends in, the run's total price, and that
                               state's reading.
      effective_thiele_turing  a relation an effective Thiele machine
                               computes, with its tick, input, stopping
                               test and output computed by W programs, is
                               computed by a finite Turing table.
      universal_runs_effective the universal Thiele machine of Universal.v
                               computes it too, given that table. *)

From Coq Require Import List Arith.PeanoNat Lia.
Import ListNotations.
From Kernel Require Import AxCore AxThiele ProperSubsumption ShadowTuring TuringComplete
  WLang WLib WTuring UInterp Universal.
Import ProperSubsumption.

(** * Programs leave high registers alone *)

Lemma exec_frame : forall s v v', exec s v v' ->
  forall K, wvars K s -> forall z, K <= z -> v' z = v z.
Proof.
  induction 1; intros K Hw z Hz; simpl in Hw;
    repeat match goal with H : _ /\ _ |- _ => destruct H end; try reflexivity.
  - apply upd_neq. lia.
  - apply upd_neq. lia.
  - rewrite (IHexec2 K) by assumption. apply (IHexec1 K); assumption.
  - apply (IHexec K); assumption.
  - apply (IHexec K); assumption.
  - rewrite (IHexec2 K) by (simpl; auto). apply (IHexec1 K); assumption.
Qed.

Lemma runs_frame : forall P v Q K, wvars K P -> runs P v Q ->
  runs P v (fun v' => Q v' /\ forall z, K <= z -> v' z = v z).
Proof.
  intros P v Q K Hw [v' [Hx HQ]]. exists v'. split; [exact Hx |]. split; [exact HQ |].
  intros z Hz. apply (exec_frame P v v' Hx K Hw z Hz).
Qed.

(** Setting a register to a fixed number. *)
Fixpoint incs (r n : nat) : stmt := match n with 0 => Skip | S k => Seq (Inc r) (incs r k) end.

Definition setc (r n : nat) : stmt := Seq (clr r) (incs r n).

Lemma incs_spec : forall r n v,
  runs (incs r n) v (fun v' => v' r = v r + n /\ forall z, z <> r -> v' z = v z).
Proof.
  intros r n. induction n as [|n IH]; intro v; simpl.
  - apply runs_skip. split; [lia | reflexivity].
  - apply runs_seq, runs_inc'. intros v1 H1 F1. eapply runs_conseq; [apply IH |].
    intros v2 [H2 F2]. split; [rewrite H2, H1; lia |]. intros z Hz. rewrite F2, F1 by exact Hz. reflexivity.
Qed.

Lemma setc_spec : forall r n v,
  runs (setc r n) v (fun v' => v' r = n /\ forall z, z <> r -> v' z = v z).
Proof.
  intros r n v. unfold setc. apply runs_seq. eapply runs_conseq; [apply clr_spec |].
  intros v1 [H1 F1]. eapply runs_conseq; [apply incs_spec |]. intros v2 [H2 F2].
  split; [lia |]. intros z Hz. rewrite F2, F1 by exact Hz. reflexivity.
Qed.

(** Register bounds of compiled pieces, checked by unfolding. *)
Lemma wvars_clr : forall K x, x < K -> wvars K (clr x).
Proof. intros. simpl. tauto. Qed.

Lemma wvars_mov : forall K x y, x < K -> y < K -> wvars K (mov x y).
Proof. intros. simpl. tauto. Qed.

Lemma wvars_cpy : forall K x y t, x < K -> y < K -> t < K -> wvars K (cpy x y t).
Proof. intros. simpl. tauto. Qed.

Lemma wvars_unconsp : forall K l h z, l < K -> h < K -> z < K -> wvars K (unconsp l h z).
Proof. intros. simpl. tauto. Qed.

Lemma wvars_incs : forall K r n, r < K -> wvars K (incs r n).
Proof. intros K r n Hr. induction n; simpl; tauto. Qed.

Lemma wvars_setc : forall K r n, r < K -> wvars K (setc r n).
Proof. intros. simpl. split; [tauto | apply wvars_incs; assumption]. Qed.

Lemma ax_run_app : forall A P (X : AxSys A P) (l1 l2 : list (ax_instr A P X)) s,
  ax_run (l1 ++ l2) s = ax_run l2 (ax_run l1 s).
Proof. intros A P X l1. induction l1 as [|i l1 IH]; intros l2 s; simpl; auto. Qed.

Lemma ax_run_repeat_S : forall A P (X : AxSys A P) (i : ax_instr A P X) n s,
  ax_run (repeat i (S n)) s = ax_step A P X (ax_run (repeat i n) s) i.
Proof.
  intros A P X i n. induction n as [|n IH]; intro s; [reflexivity |].
  change (ax_run (repeat i (S (S n))) s) with (ax_run (repeat i (S n)) (ax_step A P X s i)).
  rewrite IH. reflexivity.
Qed.

Ltac nd_lia := repeat (constructor; [cbn [In]; intuition lia |]); constructor.

Ltac frl :=
  cbv beta in *;
  repeat match goal with
  | F : forall z, ~ In z _ -> ?a z = ?b z |- context [?a ?n] =>
      rewrite (F n) by (cbn [In]; intuition lia)
  | F : forall z, z <> _ -> ?a z = ?b z |- context [?a ?n] =>
      rewrite (F n) by lia
  | F : forall z, _ <= z -> ?a z = ?b z |- context [?a ?n] =>
      rewrite (F n) by lia
  end.

Section Effective.

Variable A : Type.
Variable P : BPre A.
Variable X : AxSys A P.

(** An effective Thiele machine: numbers naming states, instructions and
    readings, and programs computing the rules on those names. *)
Record effective : Type := {
  cs : ax_state A P X -> nat;
  ci : ax_instr A P X -> nat;
  ca : A -> nat;
  pstep : stmt;
  pcost : stmt;
  pread : stmt;
  pstep_ok : forall s i v, v 0 = cs s -> v 1 = ci i ->
               runs pstep v (fun v' => v' 0 = cs (ax_step A P X s i));
  pcost_ok : forall i v, v 0 = ci i -> runs pcost v (fun v' => v' 0 = ax_cost A P X i);
  pread_ok : forall s v, v 0 = cs s -> runs pread v (fun v' => v' 0 = ca (ax_rec A P X s))
}.

Variable E : effective.

(** Registers at and above [N] belong to the simulator. *)
Definition N : nat := S (list_max [2; maxvar (pstep E); maxvar (pcost E); maxvar (pread E)]).

Lemma N_ge : forall k, In k [2; maxvar (pstep E); maxvar (pcost E); maxvar (pread E)] -> k < N.
Proof.
  intros k Hk. unfold N.
  pose proof (proj1 (list_max_le [2; maxvar (pstep E); maxvar (pcost E); maxvar (pread E)] _) (le_n _)) as H.
  rewrite Forall_forall in H. specialize (H k Hk). lia.
Qed.

Lemma wvars_N : forall p, In p [pstep E; pcost E; pread E] -> wvars N p.
Proof.
  intros p Hp. apply (wvars_mono p (S (maxvar p))); [| apply wvars_maxvar].
  assert (maxvar p < N); [| lia]. apply N_ge. simpl in Hp |- *. intuition (subst; auto).
Qed.

Lemma N3 : 2 < N.
Proof. apply N_ge. simpl. auto. Qed.

Notation rS := N (only parsing).
Notation rLS := (N + 1) (only parsing).
Notation rC := (N + 2) (only parsing).
Notation rMM := (N + 3) (only parsing).
Notation rT1 := (N + 4) (only parsing).

Definition SK : nat := N + 5.

Definition sim_body : stmt :=
  Seq (unconsp rLS rMM rT1)
  (Seq (clr 0) (Seq (cpy rMM 0 rT1) (Seq (pcost E) (Seq (mov 0 rC)
  (Seq (clr 0) (Seq (cpy rS 0 rT1) (Seq (clr 1) (Seq (mov rMM 1)
  (Seq (pstep E) (Seq (clr rS) (mov 0 rS))))))))))).

Definition sim_finish : stmt :=
  Seq (clr 0) (Seq (cpy rS 0 rT1) (Seq (pread E) (Seq (clr 2) (Seq (mov 0 2)
  (Seq (clr 0) (Seq (mov rS 0) (Seq (clr 1) (mov rC 1)))))))).

Definition sim : stmt :=
  Seq (clr rS) (Seq (mov 0 rS) (Seq (clr rLS) (Seq (mov 1 rLS) (Seq (clr rC)
  (Seq (While rLS sim_body) sim_finish))))).

Lemma sim_regs : wvars SK sim.
Proof.
  pose proof N3 as H3.
  pose proof (wvars_mono (pstep E) N SK ltac:(unfold SK; lia) (wvars_N (pstep E) ltac:(simpl; auto))).
  pose proof (wvars_mono (pcost E) N SK ltac:(unfold SK; lia) (wvars_N (pcost E) ltac:(simpl; auto))).
  pose proof (wvars_mono (pread E) N SK ltac:(unfold SK; lia) (wvars_N (pread E) ltac:(simpl; auto))).
  unfold sim, sim_body, sim_finish, SK in *.
  repeat match goal with
  | |- wvars _ (Seq _ _) => split
  | |- wvars _ (While _ _) => split; [lia |]
  | |- wvars _ (clr _) => apply wvars_clr; lia
  | |- wvars _ (mov _ _) => apply wvars_mov; lia
  | |- wvars _ (cpy _ _ _) => apply wvars_cpy; lia
  | |- wvars _ (unconsp _ _ _) => apply wvars_unconsp; lia
  end; assumption.
Qed.

Definition sim_inv (s : ax_state A P X) (ms : list (ax_instr A P X)) (w : store) : Prop :=
  exists pre suf, ms = pre ++ suf /\ w rS = cs E (ax_run pre s) /\ w rC = ax_total pre /\
                  w rLS = lcode (map (ci E) suf).

Lemma sim_body_spec : forall s ms w, sim_inv s ms w -> w rLS <> 0 ->
  runs sim_body w (fun w' => sim_inv s ms w' /\ w' rLS < w rLS).
Proof.
  intros s ms w [pre [suf [Hms [HS [HC HLS]]]]] Hnz. pose proof N3 as H3.
  destruct suf as [| i suf]; [simpl in HLS; contradiction |].
  unfold sim_body.
  apply runs_seq. eapply runs_conseq;
    [apply (unconsp_spec rLS rMM rT1 w (ci E i) (lcode (map (ci E) suf))); [nd_lia | exact HLS] |].
  intros w1 [HM1 [HLS1 [_ F1]]].
  apply runs_seq. eapply runs_conseq; [apply clr_spec' |]. intros w2 [H02 F2].
  apply runs_seq. eapply runs_conseq; [apply (cpy_spec' rMM 0 rT1); lia |]. intros w3 [HM3 [H03 [_ F3]]].
  apply runs_seq. eapply runs_conseq.
  { apply (runs_frame (pcost E) w3 (fun v' => v' 0 = ax_cost A P X i) N (wvars_N (pcost E) ltac:(simpl; auto))).
    apply (pcost_ok E i). rewrite H03, H02, Nat.add_0_l. frl. exact HM1. }
  intros w4 [H04 F4].
  apply runs_seq. eapply runs_conseq; [apply (mov_spec' 0 rC); lia |]. intros w5 [_ [HC5 F5]].
  apply runs_seq. eapply runs_conseq; [apply clr_spec' |]. intros w6 [H06 F6].
  apply runs_seq. eapply runs_conseq; [apply (cpy_spec' rS 0 rT1); lia |]. intros w7 [HS7 [H07 [_ F7]]].
  apply runs_seq. eapply runs_conseq; [apply clr_spec' |]. intros w8 [H18 F8].
  apply runs_seq. eapply runs_conseq; [apply (mov_spec' rMM 1); lia |]. intros w9 [_ [H19 F9]].
  apply runs_seq. eapply runs_conseq.
  { apply (runs_frame (pstep E) w9 (fun v' => v' 0 = cs E (ax_step A P X (ax_run pre s) i)) N
             (wvars_N (pstep E) ltac:(simpl; auto))).
    apply (pstep_ok E (ax_run pre s) i).
    - frl. rewrite H07, H06, Nat.add_0_l. frl. exact HS.
    - rewrite H19, H18, Nat.add_0_l. frl. exact HM1. }
  intros w10 [H010 F10].
  apply runs_seq. eapply runs_conseq; [apply clr_spec' |]. intros w11 [HS11 F11].
  eapply runs_conseq; [apply (mov_spec' 0 rS); lia |]. intros w12 [_ [HS12 F12]].
  split.
  - exists (pre ++ [i]), suf. split; [rewrite Hms, <- app_assoc; reflexivity |].
    split; [| split].
    + rewrite HS12, HS11. frl. rewrite H010, ax_run_app. reflexivity.
    + frl. rewrite HC5. frl. rewrite H04, HC. rewrite ax_total_app. simpl. lia.
    + frl. exact HLS1.
  - frl. rewrite HLS1, HLS. simpl. pose proof (pr_ge_r (ci E i) (lcode (map (ci E) suf))). lia.
Qed.

Definition sim_init (s : ax_state A P X) (ms : list (ax_instr A P X)) : store := fun z =>
  if Nat.eqb z 0 then cs E s else if Nat.eqb z 1 then lcode (map (ci E) ms) else 0.

Definition sim_out (s : ax_state A P X) (ms : list (ax_instr A P X)) (w : store) : Prop :=
  w 0 = cs E (ax_run ms s) /\ w 1 = ax_total ms /\ w 2 = ca E (ax_rec A P X (ax_run ms s)).

Theorem sim_spec : forall s ms, runs sim (sim_init s ms) (sim_out s ms).
Proof.
  intros s ms. pose proof N3 as H3. unfold sim.
  apply runs_seq. eapply runs_conseq; [apply clr_spec' |]. intros w1 [HS1 F1].
  apply runs_seq. eapply runs_conseq; [apply (mov_spec' 0 rS); lia |]. intros w2 [_ [HS2 F2]].
  apply runs_seq. eapply runs_conseq; [apply clr_spec' |]. intros w3 [HL3 F3].
  apply runs_seq. eapply runs_conseq; [apply (mov_spec' 1 rLS); lia |]. intros w4 [_ [HL4 F4]].
  apply runs_seq. eapply runs_conseq; [apply clr_spec' |]. intros w5 [HC5 F5].
  apply runs_seq.
  eapply runs_conseq.
  - apply (runs_while rLS sim_body (sim_inv s ms) (fun w => w rLS)).
    + intros w Hw Hnz. apply sim_body_spec; assumption.
    + intros w Hw Hz. exact (conj Hw Hz).
    + exists [], ms. split; [reflexivity |]. split; [| split].
      * frl. rewrite HS2. frl. rewrite HS1. reflexivity.
      * exact HC5.
      * frl. rewrite HL4. frl. rewrite HL3. reflexivity.
  - intros w [[pre [suf [Hms [HS [HC HLS]]]]] Hz].
    rewrite Hz in HLS. symmetry in HLS. apply lcode_zero in HLS.
    destruct suf; [| discriminate]. rewrite app_nil_r in Hms. subst pre.
    unfold sim_finish.
    apply runs_seq. eapply runs_conseq; [apply clr_spec' |]. intros w6 [H06 F6].
    apply runs_seq. eapply runs_conseq; [apply (cpy_spec' rS 0 rT1); lia |]. intros w7 [HS7 [H07 [_ F7]]].
    apply runs_seq. eapply runs_conseq.
    { apply (runs_frame (pread E) w7 (fun v' => v' 0 = ca E (ax_rec A P X (ax_run ms s))) N
               (wvars_N (pread E) ltac:(simpl; auto))).
      apply (pread_ok E (ax_run ms s)). rewrite H07, H06, Nat.add_0_l. frl. exact HS. }
    intros w8 [H08 F8].
    apply runs_seq. eapply runs_conseq; [apply clr_spec' |]. intros w9 [H29 F9].
    apply runs_seq. eapply runs_conseq; [apply (mov_spec' 0 2); lia |]. intros w10 [_ [H210 F10]].
    apply runs_seq. eapply runs_conseq; [apply clr_spec' |]. intros w11 [H011 F11].
    apply runs_seq. eapply runs_conseq; [apply (mov_spec' rS 0); lia |]. intros w12 [_ [H012 F12]].
    apply runs_seq. eapply runs_conseq; [apply clr_spec' |]. intros w13 [H113 F13].
    eapply runs_conseq; [apply (mov_spec' rC 1); lia |]. intros w14 [_ [H114 F14]].
    split; [| split].
    + frl. rewrite H012, H011, Nat.add_0_l. frl. exact HS.
    + rewrite H114, H113, Nat.add_0_l. frl. exact HC.
    + frl. rewrite H210, H29, Nat.add_0_l. frl. exact H08.
Qed.

(** The simulator as a finite Turing table. *)
Definition sim_tm : ftm := wtm sim SK.

Theorem effective_run_simulated : forall s ms,
  (exists t, tm_computes (ftm_delta sim_tm) (win SK (sim_init s ms)) t) /\
  (forall t, tm_computes (ftm_delta sim_tm) (win SK (sim_init s ms)) t ->
     tread 0 t = cs E (ax_run ms s) /\ tread 1 t = ax_total ms /\
     tread 2 t = ca E (ax_rec A P X (ax_run ms s))).
Proof.
  intros s ms. pose proof N3 as H3.
  assert (HK : 0 < SK) by (unfold SK; lia).
  destruct (w_to_turing sim SK HK sim_regs (sim_init s ms)) as [Hc1 Hc2].
  destruct (sim_spec s ms) as [v [Hx Hv]]. split.
  - destruct (Hc1 v Hx) as [t [Ht _]]. exists t. exact Ht.
  - intros t Ht. destruct (Hc2 t Ht) as [v' [Hx' Hr]].
    pose proof (exec_deterministic _ _ _ _ Hx Hx') as <-.
    destruct Hv as [H0 [H1 H2]].
    rewrite !Hr by (unfold SK; lia). auto.
Qed.

(** * Computing a relation *)

Section Relation.

Variable starts : ax_state A P X -> Prop.
Variable XI XO : Type.
Variable tick : ax_instr A P X.
Variable input : XI -> ax_state A P X.
Variable stopped : ax_state A P X -> Prop.
Variable output : ax_state A P X -> XO.
Variable cI : XI -> nat.
Variable cO : XO -> nat.
Hypothesis cO_inj : forall o o', cO o = cO o' -> o = o'.
Variable pin pstop pout : stmt.
Hypothesis pin_ok : forall x v, v 0 = cI x -> runs pin v (fun v' => v' 0 = cs E (input x)).
Hypothesis pstop_ok : forall s v, v 0 = cs E s -> runs pstop v (fun v' => v' 0 <> 0 <-> stopped s).
Hypothesis pout_ok : forall s v, v 0 = cs E s -> runs pout v (fun v' => v' 0 = cO (output s)).

Definition M2 : nat := S (list_max [N; maxvar pin; maxvar pstop; maxvar pout]).

Lemma M2_ge : forall k, In k [N; maxvar pin; maxvar pstop; maxvar pout] -> k < M2.
Proof.
  intros k Hk. unfold M2.
  pose proof (proj1 (list_max_le [N; maxvar pin; maxvar pstop; maxvar pout] _) (le_n _)) as H.
  rewrite Forall_forall in H. specialize (H k Hk). lia.
Qed.

Lemma wvars_M2 : forall p, In p [pstep E; pin; pstop; pout] -> wvars M2 p.
Proof.
  intros p Hp. assert (HN : N < M2) by (apply M2_ge; simpl; auto).
  destruct Hp as [<- | Hp].
  - apply (wvars_mono _ N); [lia | apply wvars_N; simpl; auto].
  - apply (wvars_mono p (S (maxvar p))); [| apply wvars_maxvar].
    assert (maxvar p < M2); [| lia]. apply M2_ge. simpl in Hp |- *. intuition (subst; auto).
Qed.

Lemma M2_gt : 2 < M2.
Proof. pose proof N3. assert (N < M2) by (apply M2_ge; simpl; auto). lia. Qed.

Notation fS := M2 (only parsing).
Notation fNS := (M2 + 1) (only parsing).
Notation fT := (M2 + 2) (only parsing).

Definition FK : nat := M2 + 3.

Definition ftest : stmt :=
  Seq (clr 0) (Seq (cpy fS 0 fT) (Seq pstop (Seq (setc fNS 1) (IfZ 0 Skip (Dec fNS))))).

Definition fbody : stmt :=
  Seq (clr 0) (Seq (cpy fS 0 fT) (Seq (setc 1 (ci E tick)) (Seq (pstep E)
  (Seq (clr fS) (Seq (mov 0 fS) ftest))))).

Definition fout : stmt := Seq (clr 0) (Seq (cpy fS 0 fT) pout).

Definition fprog : stmt :=
  Seq pin (Seq (clr fS) (Seq (mov 0 fS) (Seq ftest (Seq (While fNS fbody) fout)))).

Lemma fprog_regs : wvars FK fprog.
Proof.
  pose proof M2_gt as H3.
  pose proof (wvars_mono (pstep E) M2 FK ltac:(unfold FK; lia) (wvars_M2 (pstep E) ltac:(simpl; auto))).
  pose proof (wvars_mono pin M2 FK ltac:(unfold FK; lia) (wvars_M2 pin ltac:(simpl; auto))).
  pose proof (wvars_mono pstop M2 FK ltac:(unfold FK; lia) (wvars_M2 pstop ltac:(simpl; auto))).
  pose proof (wvars_mono pout M2 FK ltac:(unfold FK; lia) (wvars_M2 pout ltac:(simpl; auto))).
  unfold fprog, fbody, fout, ftest, FK in *.
  repeat match goal with
  | |- _ /\ _ => split
  | |- True => exact Logic.I
  | |- wvars _ (Seq _ _) => cbn [wvars]
  | |- wvars _ (While _ _) => cbn [wvars]
  | |- wvars _ (IfZ _ _ _) => cbn [wvars]
  | |- wvars _ Skip => exact Logic.I
  | |- wvars _ (Dec _) => cbn [wvars]
  | |- wvars _ (Inc _) => cbn [wvars]
  | |- wvars _ (clr _) => apply wvars_clr
  | |- wvars _ (mov _ _) => apply wvars_mov
  | |- wvars _ (cpy _ _ _) => apply wvars_cpy
  | |- wvars _ (setc _ _) => apply wvars_setc
  | |- _ < _ => lia
  end; try assumption.
  all: try exact Logic.I.
Qed.

Definition tested (s : ax_state A P X) (w : store) : Prop :=
  w fS = cs E s /\ (w fNS = 0 <-> stopped s).

Lemma ftest_spec : forall s w, w fS = cs E s -> runs ftest w (tested s).
Proof.
  intros s w HS. pose proof M2_gt as H3. unfold ftest.
  apply runs_seq. eapply runs_conseq; [apply clr_spec' |]. intros w1 [H01 F1].
  apply runs_seq. eapply runs_conseq; [apply (cpy_spec' fS 0 fT); lia |]. intros w2 [HS2 [H02 [_ F2]]].
  apply runs_seq. eapply runs_conseq.
  { apply (runs_frame pstop w2 (fun v' => v' 0 <> 0 <-> stopped s) M2 (wvars_M2 pstop ltac:(simpl; auto))).
    apply pstop_ok. rewrite H02, H01, Nat.add_0_l. frl. exact HS. }
  intros w3 [Hst F3].
  apply runs_seq. eapply runs_conseq; [apply setc_spec |]. intros w4 [HNS4 F4].
  apply runs_ifz; intro Hz.
  - apply runs_skip. split.
    + frl. exact HS.
    + rewrite HNS4. split; [discriminate |]. intro Hs. exfalso. apply (proj2 Hst Hs). rewrite <- (F4 0 ltac:(lia)). exact Hz.
  - apply runs_dec'. intros w5 HNS5 F5. split.
    + frl. exact HS.
    + rewrite HNS5, HNS4. split; [intros _ | reflexivity]. apply Hst. rewrite <- (F4 0 ltac:(lia)). exact Hz.
Qed.

Definition runt (x : XI) (n : nat) : ax_state A P X := ax_run (repeat tick n) (input x).

Lemma fbody_spec : forall x k w, tested (runt x k) w ->
  runs fbody w (tested (runt x (S k))).
Proof.
  intros x k w [HS _]. pose proof M2_gt as H3. unfold fbody.
  apply runs_seq. eapply runs_conseq; [apply clr_spec' |]. intros w1 [H01 F1].
  apply runs_seq. eapply runs_conseq; [apply (cpy_spec' fS 0 fT); lia |]. intros w2 [HS2 [H02 [_ F2]]].
  apply runs_seq. eapply runs_conseq; [apply setc_spec |]. intros w3 [H13 F3].
  apply runs_seq. eapply runs_conseq.
  { apply (runs_frame (pstep E) w3 (fun v' => v' 0 = cs E (ax_step A P X (runt x k) tick)) M2
             (wvars_M2 (pstep E) ltac:(simpl; auto))).
    apply pstep_ok; [frl; rewrite H02, H01, Nat.add_0_l; frl; exact HS | exact H13]. }
  intros w4 [H04 F4].
  apply runs_seq. eapply runs_conseq; [apply clr_spec' |]. intros w5 [HS5 F5].
  apply runs_seq. eapply runs_conseq; [apply (mov_spec' 0 fS); lia |]. intros w6 [_ [HS6 F6]].
  apply ftest_spec. rewrite HS6, HS5, Nat.add_0_l. frl. rewrite H04. unfold runt.
  rewrite ax_run_repeat_S. reflexivity.
Qed.

Definition first_stop (x : XI) (n : nat) : Prop :=
  stopped (runt x n) /\ forall k, k < n -> ~ stopped (runt x k).

Lemma floop_halts : forall x n, first_stop x n -> forall d k w, k + d = n -> tested (runt x k) w ->
  runs (While fNS fbody) w (fun w' => w' fS = cs E (runt x n)).
Proof.
  intros x n [Hs Hb] d. induction d as [|d IH]; intros k w Hk Hw.
  - rewrite Nat.add_0_r in Hk. subst k. destruct Hw as [HS Hi].
    exists w. split; [apply E_While_done; apply Hi; exact Hs | exact HS].
  - assert (Hnz : w fNS <> 0) by (intro H0; apply (Hb k ltac:(lia)); apply (proj2 Hw); exact H0).
    destruct (fbody_spec x k w Hw) as [w1 [Hx1 Hw1]].
    destruct (IH (S k) w1 ltac:(lia) Hw1) as [w2 [Hx2 HS2]].
    exists w2. split; [eapply E_While_loop; eassumption | exact HS2].
Qed.

Lemma floop_back : forall x w w', exec (While fNS fbody) w w' ->
  forall k, tested (runt x k) w -> (forall j, j < k -> ~ stopped (runt x j)) ->
  exists n, first_stop x n /\ w' fS = cs E (runt x n).
Proof.
  intros x w w' Hx. remember (While fNS fbody) as s eqn:Es.
  induction Hx; inversion Es; subst; intros k Hw Hb.
  - exists k. destruct Hw as [HS Hi]. split; [split; [apply Hi; exact H | exact Hb] | exact HS].
  - pose proof (runs_exec _ _ _ _ (fbody_spec x k v Hw) Hx1) as Hw1.
    apply (IHHx2 eq_refl (S k) Hw1). intros j Hj.
    destruct (Nat.eq_dec j k) as [-> | Hne]; [| apply Hb; lia].
    intro Hs. apply H. apply (proj2 Hw). exact Hs.
Qed.

Definition fn_init (x : XI) : store := fun z => if Nat.eqb z 0 then cI x else 0.

Lemma fprog_prefix : forall x,
  runs (Seq pin (Seq (clr fS) (Seq (mov 0 fS) ftest))) (fn_init x) (tested (runt x 0)).
Proof.
  intros x. pose proof M2_gt as H3.
  apply runs_seq. eapply runs_conseq; [apply (pin_ok x); reflexivity |]. intros w1 H01.
  apply runs_seq. eapply runs_conseq; [apply clr_spec' |]. intros w2 [HS2 F2].
  apply runs_seq. eapply runs_conseq; [apply (mov_spec' 0 fS); lia |]. intros w3 [_ [HS3 F3]].
  apply ftest_spec. rewrite HS3, HS2, Nat.add_0_l. frl. exact H01.
Qed.

Lemma fout_spec : forall s w, w fS = cs E s -> runs fout w (fun w' => w' 0 = cO (output s)).
Proof.
  intros s w HS. pose proof M2_gt as H3. unfold fout.
  apply runs_seq. eapply runs_conseq; [apply clr_spec' |]. intros w1 [H01 F1].
  apply runs_seq. eapply runs_conseq; [apply (cpy_spec' fS 0 fT); lia |]. intros w2 [HS2 [H02 [_ F2]]].
  apply pout_ok. rewrite H02, H01, Nat.add_0_l. frl. exact HS.
Qed.

Lemma exec_seq_inv : forall a b v v', exec (Seq a b) v v' -> exists v1, exec a v v1 /\ exec b v1 v'.
Proof. intros a b v v' H. inversion H; subst. eexists; split; eassumption. Qed.

Lemma fprog_halts : forall x n, first_stop x n ->
  runs fprog (fn_init x) (fun w' => w' 0 = cO (output (runt x n))).
Proof.
  intros x n Hn. destruct (fprog_prefix x) as [w1 [Hx1 Hw1]].
  destruct (floop_halts x n Hn n 0 w1 eq_refl Hw1) as [w2 [Hx2 HS2]].
  destruct (fout_spec _ w2 HS2) as [w3 [Hx3 H3]].
  exists w3. split; [| exact H3].
  unfold fprog. apply exec_seq_inv in Hx1. destruct Hx1 as [u1 [Hp Hr]].
  apply exec_seq_inv in Hr. destruct Hr as [u2 [Hc Hr]].
  apply exec_seq_inv in Hr. destruct Hr as [u3 [Hm Ht]].
  econstructor; [exact Hp |]. econstructor; [exact Hc |]. econstructor; [exact Hm |].
  econstructor; [exact Ht |]. econstructor; [exact Hx2 | exact Hx3].
Qed.

Lemma fprog_back : forall x w', exec fprog (fn_init x) w' ->
  exists n, first_stop x n /\ w' 0 = cO (output (runt x n)).
Proof.
  intros x w' Hx. unfold fprog in Hx.
  apply exec_seq_inv in Hx. destruct Hx as [u1 [Hp Hx]].
  apply exec_seq_inv in Hx. destruct Hx as [u2 [Hc Hx]].
  apply exec_seq_inv in Hx. destruct Hx as [u3 [Hm Hx]].
  apply exec_seq_inv in Hx. destruct Hx as [u4 [Ht Hx]].
  apply exec_seq_inv in Hx. destruct Hx as [u5 [Hl Ho]].
  assert (Hw4 : tested (runt x 0) u4).
  { apply (runs_exec _ _ _ _ (fprog_prefix x)).
    econstructor; [exact Hp |]. econstructor; [exact Hc |]. econstructor; [exact Hm | exact Ht]. }
  destruct (floop_back x u4 u5 Hl 0 Hw4 (fun j Hj => ltac:(lia))) as [n [Hn HS5]].
  exists n. split; [exact Hn |]. exact (runs_exec _ _ _ _ (fout_spec _ u5 HS5) Ho).
Qed.

(** The finite Turing table for the relation. *)
Definition fn_tm : ftm := wtm fprog FK.

Lemma FK_pos : 0 < FK.
Proof. unfold FK. lia. Qed.

(** The converse: a relation that a Thiele machine with effective rules
    computes is computed by the finite Turing table [fn_tm].  The input
    [x] goes onto the tape as its code [cI x]; the table halts exactly when
    the Thiele run stops, and the answer [o] is read back as [cO o]. *)
Theorem effective_thiele_turing : forall f : XI -> XO -> Prop,
  thiele_computes A P X starts XI XO tick input stopped output f ->
  forall x o, f x o <->
    exists t, tm_computes (ftm_delta fn_tm) (win FK (fn_init x)) t /\ tread 0 t = cO o.
Proof.
  intros f [_ [_ Hf]] x o.
  destruct (w_to_turing fprog FK FK_pos fprog_regs (fn_init x)) as [Hc1 Hc2].
  split.
  - intro Hxo. destruct (proj1 (Hf x o) Hxo) as [n [Hs [Ho Hb]]].
    destruct (fprog_halts x n (conj Hs Hb)) as [w' [Hx Hw']].
    destruct (Hc1 w' Hx) as [t [Ht Hr]]. exists t. split; [exact Ht |].
    rewrite (Hr 0 FK_pos), Hw'. unfold runt. rewrite Ho. reflexivity.
  - intros [t [Ht Hr]]. destruct (Hc2 t Ht) as [w' [Hx Hw]].
    destruct (fprog_back x w' Hx) as [n [[Hs Hb] Hw']].
    apply (proj2 (Hf x o)). exists n. split; [exact Hs |]. split; [| exact Hb].
    apply cO_inj. rewrite <- Hr, (Hw 0 FK_pos), Hw'. reflexivity.
Qed.

(** And the one universal machine runs it: [UTM], given the table [fn_tm]
    and the coded input, halts with a tape whose read-back carries [cO o]
    exactly when the Thiele machine computes [o] from [x]. *)
Theorem universal_runs_effective : forall f : XI -> XO -> Prop,
  thiele_computes A P X starts XI XO tick input stopped output f ->
  forall x o, f x o <->
    exists t', tm_computes (ftm_delta UTM) (uinput fn_tm (win FK (fn_init x))) t' /\
               tread 0 (uread t') = cO o.
Proof.
  intros f Hc x o. rewrite (effective_thiele_turing f Hc x o). split.
  - intros [t [Ht Hr]]. destruct (proj1 (universal_turing_machine _ _ _) Ht) as [t' [Ht' Hu]].
    exists t'. split; [exact Ht' |]. rewrite Hu. exact Hr.
  - intros [t' [Ht' Hr]]. exists (uread t'). split; [| exact Hr].
    apply (proj2 (universal_turing_machine _ _ _)). exists t'. split; [exact Ht' | reflexivity].
Qed.

End Relation.

End Effective.
