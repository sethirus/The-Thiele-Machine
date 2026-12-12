(** UInterp: one fixed W program that runs every finite Turing machine
    table.

    The program [U] holds a table, written as one number, and a Turing
    configuration: state, the tape left of the head as a list code, the
    head symbol, and the tape right of the head as a list code.  Each pass
    of its main loop looks the state and head symbol up in the table, first
    matching entry first, exactly as [ftm_delta] reads it.  With an entry
    it writes, moves and changes state; with none it stops.

    Results (closed):
      lookup_spec     the lookup finds what [ftm_delta] finds.
      pass_spec       one pass is one Turing step, or the stop.
      U_halts         a table that halts on its input makes [U] finish,
                      holding the halting tape.
      U_back          when [U] finishes, the table halted on its input
                      with the tape [U] holds.
      U_correct       both together. *)

From Coq Require Import List Bool Arith.PeanoNat Lia.
Import ListNotations.
From Kernel Require Import ProperSubsumption ShadowTuring TuringComplete WLang WLib WTuring.
Import ProperSubsumption.

(** * Writing tables and tapes as numbers *)

Definition dcode (d : Direction) : nat := match d with L => 0 | R => 1 | Stay => 2 end.

Definition ecode (e : entry) : nat :=
  pr (e_q e) (pr (e_s e) (pr (e_w e) (pr (dcode (e_d e)) (e_n e)))).

Definition tcode (M : ftm) : nat := lcode (map ecode M).

Lemma lcode_zero : forall l, lcode l = 0 -> l = [].
Proof. intros [|h t]; simpl; [reflexivity | discriminate]. Qed.

(** * Registers *)

Notation rT := 0 (only parsing).
Notation rQ := 1 (only parsing).
Notation rL := 2 (only parsing).
Notation rH := 3 (only parsing).
Notation rR := 4 (only parsing).
Notation rGO := 5 (only parsing).
Notation rTT := 6 (only parsing).
Notation rF := 7 (only parsing).
Notation rW := 8 (only parsing).
Notation rD := 9 (only parsing).
Notation rN := 10 (only parsing).
Notation rE := 11 (only parsing).
Notation rEQ := 12 (only parsing).
Notation rES := 13 (only parsing).
Notation rE2 := 14 (only parsing).
Notation a1 := 15 (only parsing).
Notation a2 := 16 (only parsing).
Notation a3 := 17 (only parsing).
Notation a4 := 18 (only parsing).
Notation a5 := 19 (only parsing).

(** The number of registers [U] uses. *)
Definition UK : nat := 20.

(** * Frames as lists *)

Lemma clr_spec' : forall x v,
  runs (clr x) v (fun v' => v' x = 0 /\ forall z, ~ In z [x] -> v' z = v z).
Proof.
  intros. eapply runs_conseq; [apply clr_spec |]. intros v' [K1 K2]. split; [exact K1 |].
  intros z Hz. apply K2. intro E. apply Hz. left. auto.
Qed.

Lemma mov_spec' : forall x y v, x <> y ->
  runs (mov x y) v (fun v' => v' x = 0 /\ v' y = v y + v x /\ forall z, ~ In z [x; y] -> v' z = v z).
Proof.
  intros. eapply runs_conseq; [apply mov_spec; auto |]. intros v' [K1 [K2 K3]].
  repeat split; auto. intros z Hz. apply K3; intro E; apply Hz; simpl; auto.
Qed.

Lemma cpy_spec' : forall x y t v, x <> y -> x <> t -> y <> t ->
  runs (cpy x y t) v (fun v' => v' x = v x /\ v' y = v y + v x /\ v' t = 0 /\
                                forall z, ~ In z [y; t] -> v' z = v z).
Proof.
  intros. eapply runs_conseq; [apply cpy_spec; auto |]. intros v' [K1 [K2 [K3 K4]]].
  repeat split; auto. intros z Hz. apply K4; intro E; apply Hz; simpl; auto.
Qed.

Ltac notin_tac := simpl; intuition congruence.

Ltac nodup_tac := repeat (constructor; [notin_tac |]); constructor.

(** Walking a register's value back through the frames. *)
Ltac fr :=
  cbv beta in *;
  repeat match goal with
  | F : forall z, ~ In z _ -> ?a z = ?b z |- context [?a ?n] =>
      rewrite (F n) by notin_tac
  | F : forall z, z <> _ -> ?a z = ?b z |- context [?a ?n] =>
      rewrite (F n) by (discriminate || congruence || (simpl in *; intuition congruence))
  end.

(** * Looking an entry up *)

Definition match_entry : stmt :=
  Seq (unpairp rE rW rE2) (Seq (unpairp rE2 rD rN) (Seq (Inc rF) (clr rTT))).

Definition cmp : stmt := IfZ a1 (IfZ a5 match_entry Skip) Skip.

Definition cleanup : stmt := Seq (clr rEQ) (Seq (clr rES) (Seq (clr rE) (Seq (clr a1) (clr a5)))).

Definition lookup_body : stmt :=
  Seq (unconsp rTT rE a1)
  (Seq (unpairp rE rEQ rE2)
  (Seq (unpairp rE2 rES rE)
  (Seq (absdiff rEQ rQ a1 a2 a3 a4)
  (Seq (absdiff rES rH a5 a2 a3 a4)
  (Seq cmp cleanup))))).

Definition lookup : stmt := Seq (clr rF) (Seq (clr rTT) (Seq (cpy rT rTT a1) (While rTT lookup_body))).

Definition lookup_mods : list nat := [rTT; rF; rW; rD; rN; rE; rEQ; rES; rE2; a1; a2; a3; a4; a5].

Lemma cleanup_spec : forall w,
  runs cleanup w (fun w' => forall z, ~ In z [rEQ; rES; rE; a1; a5] -> w' z = w z).
Proof.
  intro w. unfold cleanup.
  apply runs_seq. eapply runs_conseq; [apply clr_spec' |]. intros w1 [_ F1].
  apply runs_seq. eapply runs_conseq; [apply clr_spec' |]. intros w2 [_ F2].
  apply runs_seq. eapply runs_conseq; [apply clr_spec' |]. intros w3 [_ F3].
  apply runs_seq. eapply runs_conseq; [apply clr_spec' |]. intros w4 [_ F4].
  eapply runs_conseq; [apply clr_spec' |]. intros w5 [_ F5].
  intros z Hz. notin Hz.
  rewrite F5, F4, F3, F2, F1 by notin_tac. reflexivity.
Qed.

Definition lookup_inv (M : ftm) (v w : store) : Prop :=
  (forall z, ~ In z lookup_mods -> w z = v z) /\
  ((w rF = 0 /\ exists suf, w rTT = tcode suf /\
                            find (ekey (v rQ) (v rH)) M = find (ekey (v rQ) (v rH)) suf) \/
   (w rF = 1 /\ w rTT = 0 /\ exists e, find (ekey (v rQ) (v rH)) M = Some e /\
                                       w rW = e_w e /\ w rD = dcode (e_d e) /\ w rN = e_n e)).

Lemma ekey_true : forall q s e, ekey q s e = true <-> e_q e = q /\ e_s e = s.
Proof. intros q s e. unfold ekey. rewrite andb_true_iff, !Nat.eqb_eq. tauto. Qed.

Lemma lookup_body_spec : forall M v w e suf,
  (forall z, ~ In z lookup_mods -> w z = v z) -> w rF = 0 -> w rTT = tcode (e :: suf) ->
  find (ekey (v rQ) (v rH)) M = find (ekey (v rQ) (v rH)) (e :: suf) ->
  runs lookup_body w (fun w' => lookup_inv M v w' /\ w' rTT < w rTT).
Proof.
  intros M v w e suf Fw HF HTT Hfind. unfold lookup_body.
  apply runs_seq. eapply runs_conseq;
    [apply (unconsp_spec rTT rE a1 w (ecode e) (tcode (suf))); [nodup_tac | exact HTT] |].
  intros w1 [HE1 [HTT1 [Ha1 F1]]].
  apply runs_seq. eapply runs_conseq; [apply (unpairp_spec rE rEQ rE2); nodup_tac |].
  intros w2 [Hp2 [HE2 F2]]. rewrite HE1 in Hp2. unfold ecode in Hp2. rewrite unp_pr in Hp2.
  injection Hp2 as HEQ2 HE22.
  apply runs_seq. eapply runs_conseq; [apply (unpairp_spec rE2 rES rE); nodup_tac |].
  intros w3 [Hp3 [HE23 F3]]. rewrite HE22, unp_pr in Hp3. injection Hp3 as HES3 HE3.
  apply runs_seq. eapply runs_conseq; [apply (absdiff_spec rEQ rQ a1 a2 a3 a4); nodup_tac |].
  intros w4 [Ha14 [Ha24 [Ha34 [Ha44 F4]]]].
  apply runs_seq. eapply runs_conseq; [apply (absdiff_spec rES rH a5 a2 a3 a4); nodup_tac |].
  intros w5 [Ha55 [Ha25 [Ha35 [Ha45 F5]]]].
  assert (Ea1 : w5 a1 = (e_q e - v rQ) + (v rQ - e_q e)).
  { fr. rewrite Ha14. fr. rewrite HEQ2. try rewrite (Fw rQ) by notin_tac. reflexivity. }
  assert (Ea5 : w5 a5 = (e_s e - v rH) + (v rH - e_s e)).
  { rewrite Ha55. fr. rewrite HES3. try rewrite (Fw rH) by notin_tac. reflexivity. }
  assert (ETT5 : w5 rTT = tcode suf) by (fr; exact HTT1).
  assert (EF5 : w5 rF = 0) by (fr; exact HF).
  assert (EE5 : w5 rE = pr (e_w e) (pr (dcode (e_d e)) (e_n e))) by (fr; exact HE3).
  assert (F5' : forall z, ~ In z lookup_mods -> w5 z = v z).
  { intros z Hz. unfold lookup_mods in Hz. notin Hz. fr; first [reflexivity | apply Fw; unfold lookup_mods; notin_tac]. }
  clear F1 F2 F3 F4 F5 HE1 HTT1 Ha1 HE2 HEQ2 HE22 HE23 HES3 HE3 Ha14 Ha24 Ha34 Ha44 Ha55 Ha25 Ha35 Ha45.
  assert (Hlt : tcode suf < w rTT).
  { rewrite HTT. unfold tcode. simpl. pose proof (pr_ge_r (ecode e) (lcode (map ecode suf))). lia. }
  apply runs_seq. unfold cmp. apply runs_ifz; intro Hz1; [apply runs_ifz; intro Hz5 |].
  - (* the entry matches *)
    assert (Hk : ekey (v rQ) (v rH) e = true) by (apply ekey_true; lia).
    simpl in Hfind. rewrite Hk in Hfind.
    unfold match_entry.
    apply runs_seq. eapply runs_conseq; [apply (unpairp_spec rE rW rE2); nodup_tac |].
    intros w6 [Hp6 [HE6 F6]]. rewrite EE5, unp_pr in Hp6. injection Hp6 as HW6 HE26.
    apply runs_seq. eapply runs_conseq; [apply (unpairp_spec rE2 rD rN); nodup_tac |].
    intros w7 [Hp7 [HE27 F7]]. rewrite HE26, unp_pr in Hp7. injection Hp7 as HD7 HN7.
    apply runs_seq, runs_inc'. intros w8 HF8 F8.
    eapply runs_conseq; [apply clr_spec' |]. intros w9 [HTT9 F9].
    eapply runs_conseq; [apply cleanup_spec |]. intros w10 F10.
    split; [split |].
    + intros z Hz. unfold lookup_mods in Hz. notin Hz. fr; first [reflexivity | apply F5'; unfold lookup_mods; notin_tac].
    + right. split; [fr; rewrite HF8; fr; rewrite EF5; reflexivity |].
      split; [fr; exact HTT9 |]. exists e. split; [exact Hfind |].
      split; [fr; exact HW6 |]. split; [fr; exact HD7 | fr; exact HN7].
    + fr. rewrite HTT9. rewrite HTT. unfold tcode. simpl. lia.
  - (* state matches, symbol does not *)
    assert (Hk : ekey (v rQ) (v rH) e = false).
    { destruct (ekey (v rQ) (v rH) e) eqn:E; [| reflexivity]. apply ekey_true in E. lia. }
    simpl in Hfind. rewrite Hk in Hfind.
    apply runs_skip. eapply runs_conseq; [apply cleanup_spec |]. intros w10 F10.
    split; [split |].
    + intros z Hz. unfold lookup_mods in Hz. notin Hz. fr; first [reflexivity | apply F5'; unfold lookup_mods; notin_tac].
    + left. split; [fr; exact EF5 |]. exists suf. split; [fr; exact ETT5 | exact Hfind].
    + fr. rewrite ETT5. exact Hlt.
  - (* state does not match *)
    assert (Hk : ekey (v rQ) (v rH) e = false).
    { destruct (ekey (v rQ) (v rH) e) eqn:E; [| reflexivity]. apply ekey_true in E. lia. }
    simpl in Hfind. rewrite Hk in Hfind.
    apply runs_skip. eapply runs_conseq; [apply cleanup_spec |]. intros w10 F10.
    split; [split |].
    + intros z Hz. unfold lookup_mods in Hz. notin Hz. fr; first [reflexivity | apply F5'; unfold lookup_mods; notin_tac].
    + left. split; [fr; exact EF5 |]. exists suf. split; [fr; exact ETT5 | exact Hfind].
    + fr. rewrite ETT5. exact Hlt.
Qed.

(** What the lookup leaves: [rF] says whether an entry fired, and if so its
    write, move and next state. *)
Definition found_ok (M : ftm) (q s : nat) (w : store) : Prop :=
  match ftm_delta M q s with
  | Some t => w rF = 1 /\ w rW = tm_write t /\ w rD = dcode (tm_move t) /\ w rN = tm_next t
  | None => w rF = 0
  end.

Theorem lookup_spec : forall M v, v rT = tcode M ->
  runs lookup v (fun w => (forall z, ~ In z lookup_mods -> w z = v z) /\ found_ok M (v rQ) (v rH) w).
Proof.
  intros M v HT. unfold lookup.
  apply runs_seq. eapply runs_conseq; [apply clr_spec' |]. intros w1 [HF1 F1].
  apply runs_seq. eapply runs_conseq; [apply clr_spec' |]. intros w2 [HTT2 F2].
  apply runs_seq. eapply runs_conseq; [apply (cpy_spec' rT rTT a1); discriminate |].
  intros w3 [HT3 [HTT3 [Ha3 F3]]].
  apply (runs_while rTT lookup_body (lookup_inv M v) (fun w => w rTT)).
  - intros w [Fw [[HF [suf [HTT Hfind]]] | [HF [HTT _]]]] Hnz; [| contradiction].
    destruct suf as [| e suf]; [unfold tcode in HTT; simpl in HTT; contradiction |].
    apply (lookup_body_spec M v w e suf); assumption.
  - intros w [Fw Hcase] Hz. split; [exact Fw |]. unfold found_ok, ftm_delta.
    destruct Hcase as [[HF [suf [HTT Hfind]]] | [HF [HTT [e [Hfind [HW [HD HN]]]]]]].
    + rewrite Hz in HTT. symmetry in HTT. unfold tcode in HTT. apply lcode_zero in HTT.
      destruct suf; [| discriminate]. rewrite Hfind. exact HF.
    + rewrite Hfind. simpl. repeat split; assumption.
  - split.
    + intros z Hz. unfold lookup_mods in Hz. notin Hz. fr. reflexivity.
    + left. split; [fr; exact HF1 |]. exists M. split; [| reflexivity].
      rewrite HTT3. fr. rewrite HTT2, HT. reflexivity.
Qed.

(** * Moving the head *)

Definition enc_tape (t : Tape) (w : store) : Prop :=
  w rL = lcode (tape_left t) /\ w rH = tape_head t /\ w rR = lcode (tape_right t).

Definition moveL : stmt :=
  IfZ rL (consp rH rR a1 a2 a3) (Seq (consp rH rR a1 a2 a3) (unconsp rL rH a1)).

Definition moveR : stmt :=
  IfZ rR (consp rH rL a1 a2 a3) (Seq (consp rH rL a1 a2 a3) (unconsp rR rH a1)).

Definition move_mods : list nat := [rL; rH; rR; a1; a2; a3].

Lemma moveL_spec : forall t w, enc_tape t w ->
  runs moveL w (fun w' => enc_tape (move_tape L t) w' /\ forall z, ~ In z move_mods -> w' z = w z).
Proof.
  intros [l h r] w [HL [HH HR]]. simpl in HL, HH, HR. unfold moveL. apply runs_ifz; intro Hz.
  - eapply runs_conseq; [apply (consp_spec rH rR a1 a2 a3); nodup_tac |].
    intros w1 [HR1 [HH1 [_ [_ [_ F1]]]]].
    rewrite HL in Hz. apply lcode_zero in Hz. subst l.
    split; [split; [| split] |]; simpl.
    + fr. exact HL.
    + exact HH1.
    + rewrite HR1, HH, HR. reflexivity.
    + intros z Hz'. unfold move_mods in Hz'. notin Hz'. fr. reflexivity.
  - destruct l as [| x xs]; [simpl in HL; contradiction |].
    apply runs_seq. eapply runs_conseq; [apply (consp_spec rH rR a1 a2 a3); nodup_tac |].
    intros w1 [HR1 [HH1 [_ [_ [_ F1]]]]].
    eapply runs_conseq; [apply (unconsp_spec rL rH a1 w1 x (lcode xs)); [nodup_tac | fr; exact HL] |].
    intros w2 [HH2 [HL2 [_ F2]]].
    split; [split; [| split] |]; simpl.
    + exact HL2.
    + exact HH2.
    + fr. rewrite HR1, HH, HR. reflexivity.
    + intros z Hz'. unfold move_mods in Hz'. notin Hz'. fr. reflexivity.
Qed.

Lemma moveR_spec : forall t w, enc_tape t w ->
  runs moveR w (fun w' => enc_tape (move_tape R t) w' /\ forall z, ~ In z move_mods -> w' z = w z).
Proof.
  intros [l h r] w [HL [HH HR]]. simpl in HL, HH, HR. unfold moveR. apply runs_ifz; intro Hz.
  - eapply runs_conseq; [apply (consp_spec rH rL a1 a2 a3); nodup_tac |].
    intros w1 [HL1 [HH1 [_ [_ [_ F1]]]]].
    rewrite HR in Hz. apply lcode_zero in Hz. subst r.
    split; [split; [| split] |]; simpl.
    + rewrite HL1, HH, HL. reflexivity.
    + exact HH1.
    + fr. exact HR.
    + intros z Hz'. unfold move_mods in Hz'. notin Hz'. fr. reflexivity.
  - destruct r as [| x xs]; [simpl in HR; contradiction |].
    apply runs_seq. eapply runs_conseq; [apply (consp_spec rH rL a1 a2 a3); nodup_tac |].
    intros w1 [HL1 [HH1 [_ [_ [_ F1]]]]].
    eapply runs_conseq; [apply (unconsp_spec rR rH a1 w1 x (lcode xs)); [nodup_tac | fr; exact HR] |].
    intros w2 [HH2 [HR2 [_ F2]]].
    split; [split; [| split] |]; simpl.
    + fr. rewrite HL1, HH, HL. reflexivity.
    + exact HH2.
    + exact HR2.
    + intros z Hz'. unfold move_mods in Hz'. notin Hz'. fr. reflexivity.
Qed.

Definition dmove : stmt := IfZ rD moveL (Seq (Dec rD) (IfZ rD moveR Skip)).

Lemma dmove_spec : forall t d w, enc_tape t w -> w rD = dcode d ->
  runs dmove w (fun w' => enc_tape (move_tape d t) w' /\
                          forall z, ~ In z (rD :: move_mods) -> w' z = w z).
Proof.
  intros t d w He HD. unfold dmove. apply runs_ifz; intro Hz.
  - destruct d; simpl in HD; try lia.
    eapply runs_conseq; [apply moveL_spec; exact He |]. intros w' [He' F'].
    split; [exact He' |]. intros z Hz'. notin Hz'. apply F'. unfold move_mods. notin_tac.
  - apply runs_seq, runs_dec'. intros w1 HD1 F1. apply runs_ifz; intro Hz1.
    + rewrite HD1 in Hz1. destruct d; simpl in HD; try lia.
      assert (He1 : enc_tape t w1).
      { destruct He as [HL [HH HR]]. split; [| split]; fr; assumption. }
      eapply runs_conseq; [apply moveR_spec; exact He1 |]. intros w' [He' F'].
      split; [exact He' |]. intros z Hz'. notin Hz'. fr. reflexivity.
    + rewrite HD1 in Hz1. destruct d; simpl in HD; try lia.
      apply runs_skip. split.
      * destruct He as [HL [HH HR]]. split; [| split]; fr; assumption.
      * intros z Hz'. notin Hz'. fr. reflexivity.
Qed.

(** * Carrying out a found entry *)

Definition act : stmt :=
  Seq (clr rH) (Seq (mov rW rH) (Seq dmove (Seq (clr rD) (Seq (clr rQ) (Seq (mov rN rQ) (Dec rF)))))).

Definition act_mods : list nat := [rQ; rH; rW; rD; rN; rF; rL; rR; a1; a2; a3].

Definition enc (M : ftm) (c : TM_Config) (w : store) : Prop :=
  w rT = tcode M /\ w rQ = tm_state c /\ enc_tape (tm_tape c) w.

Lemma act_spec : forall M c tr w, enc M c w ->
  w rF = 1 -> w rW = tm_write tr -> w rD = dcode (tm_move tr) -> w rN = tm_next tr ->
  runs act w (fun w' => enc M {| tm_state := tm_next tr;
                                 tm_tape := move_tape (tm_move tr) (write_tape (tm_write tr) (tm_tape c)) |} w' /\
                        w' rF = 0 /\ forall z, ~ In z act_mods -> w' z = w z).
Proof.
  intros M c tr w [HT [HQ [HL [HH HR]]]] HF HW HD HN. unfold act.
  apply runs_seq. eapply runs_conseq; [apply clr_spec' |]. intros w1 [HH1 F1].
  apply runs_seq. eapply runs_conseq; [apply (mov_spec' rW rH); discriminate |].
  intros w2 [HW2 [HH2 F2]].
  apply runs_seq. eapply runs_conseq.
  { apply (dmove_spec (write_tape (tm_write tr) (tm_tape c)) (tm_move tr) w2).
    - split; [| split]; simpl.
      + fr. exact HL.
      + rewrite HH2, HH1. fr. rewrite HW. reflexivity.
      + fr. exact HR.
    - fr. exact HD. }
  intros w3 [He3 F3].
  apply runs_seq. eapply runs_conseq; [apply clr_spec' |]. intros w4 [HD4 F4].
  apply runs_seq. eapply runs_conseq; [apply clr_spec' |]. intros w5 [HQ5 F5].
  apply runs_seq. eapply runs_conseq; [apply (mov_spec' rN rQ); discriminate |].
  intros w6 [HN6 [HQ6 F6]].
  apply runs_dec'. intros w7 HF7 F7.
  destruct He3 as [HL3 [HH3 HR3]].
  split; [split; [| split; [| split; [| split]]] |]; simpl.
  - fr. exact HT.
  - fr. rewrite HQ6, HQ5. fr. rewrite HN. reflexivity.
  - fr. exact HL3.
  - fr. exact HH3.
  - fr. exact HR3.
  - split.
    + rewrite HF7. fr. rewrite HF. reflexivity.
    + intros z Hz. fr. reflexivity.
Qed.

(** * One pass, and the loop *)

Definition pass : stmt := Seq lookup (IfZ rF (Dec rGO) act).

Definition step_ok (M : ftm) (c : TM_Config) (w' : store) : Prop :=
  match tm_step (ftm_delta M) c with
  | None => w' rGO = 0 /\ enc M c w'
  | Some c' => w' rGO = 1 /\ enc M c' w'
  end.

Theorem pass_spec : forall M c w, enc M c w -> w rGO = 1 -> runs pass w (step_ok M c).
Proof.
  intros M c w He HGO. pose proof He as [HT [HQ [HL [HH HR]]]]. unfold pass.
  apply runs_seq. eapply runs_conseq; [apply lookup_spec; exact HT |]. intros w1 [F1 Hf].
  assert (He1 : enc M c w1).
  { split; [| split; [| split; [| split]]]; fr; assumption. }
  assert (HGO1 : w1 rGO = 1) by (fr; exact HGO).
  unfold found_ok in Hf. unfold step_ok, tm_step. rewrite <- HQ, <- HH.
  destruct (ftm_delta M (w rQ) (w rH)) as [tr |] eqn:Ed.
  - destruct Hf as [HF [HW [HD HN]]].
    apply runs_ifz; intro Hz; [rewrite HF in Hz; discriminate |].
    eapply runs_conseq; [apply (act_spec M c tr w1 He1 HF HW HD HN) |].
    intros w2 [He2 [_ F2]]. split; [fr; assumption | exact He2].
  - apply runs_ifz; intro Hz; [| contradiction].
    apply runs_dec'. intros w2 HGO2 F2. split.
    + rewrite HGO2, HGO1. reflexivity.
    + destruct He1 as [HT1 [HQ1 [HL1 [HH1 HR1]]]].
      split; [| split; [| split; [| split]]]; fr; assumption.
Qed.

Definition Uloop : stmt := While rGO pass.

Definition U : stmt := Seq (clr rGO) (Seq (Inc rGO) Uloop).

(** [d] halts from [c] after exactly [n] steps, at [c']. *)
Definition halts_in (d : TM_Delta) (c : TM_Config) (n : nat) (c' : TM_Config) : Prop :=
  Nat.iter n (tm_next_conf d) c = c' /\ tm_step d c' = None /\
  forall k, k < n -> tm_step d (Nat.iter k (tm_next_conf d) c) <> None.

Theorem Uloop_halts : forall M n c c', halts_in (ftm_delta M) c n c' ->
  forall w, enc M c w -> w rGO = 1 -> runs Uloop w (enc M c').
Proof.
  intros M n. induction n as [|n IH]; intros c c' [Hit [Hs Hb]] w He HGO.
  - simpl in Hit. subst c'.
    assert (Hp := pass_spec M c w He HGO). unfold step_ok in Hp. rewrite Hs in Hp.
    destruct Hp as [w1 [Hx1 [HGO1 He1]]].
    exists w1. split; [| exact He1].
    eapply E_While_loop; [rewrite HGO; discriminate | exact Hx1 | apply E_While_done; exact HGO1].
  - destruct (tm_step (ftm_delta M) c) as [c1 |] eqn:Ec.
    2: { exfalso. apply (Hb 0); [lia | exact Ec]. }
    assert (Hp := pass_spec M c w He HGO). unfold step_ok in Hp. rewrite Ec in Hp.
    destruct Hp as [w1 [Hx1 [HGO1 He1]]].
    assert (Hh : halts_in (ftm_delta M) c1 n c').
    { assert (Hn : tm_next_conf (ftm_delta M) c = c1) by (unfold tm_next_conf; rewrite Ec; reflexivity).
      split; [| split; [exact Hs |]].
      - rewrite <- Hit, Nat.iter_succ_r, Hn. reflexivity.
      - intros k Hk. specialize (Hb (S k) ltac:(lia)). rewrite Nat.iter_succ_r, Hn in Hb. exact Hb. }
    destruct (IH c1 c' Hh w1 He1 HGO1) as [w2 [Hx2 He2]].
    exists w2. split; [| exact He2].
    eapply E_While_loop; [rewrite HGO; discriminate | exact Hx1 | exact Hx2].
Qed.

Theorem Uloop_back : forall M w w', exec Uloop w w' ->
  forall c, enc M c w -> (w rGO = 1 \/ (w rGO = 0 /\ tm_step (ftm_delta M) c = None)) ->
  exists n c', halts_in (ftm_delta M) c n c' /\ enc M c' w'.
Proof.
  intros M w w' Hx. unfold Uloop in Hx. remember (While rGO pass) as s eqn:Es.
  induction Hx; inversion Es; subst; intros c He Hgo.
  - destruct Hgo as [Hgo | [Hgo Hs]]; [rewrite H in Hgo; discriminate |].
    exists 0, c. split; [| exact He]. split; [reflexivity |]. split; [exact Hs | intros; lia].
  - destruct Hgo as [Hgo | [Hgo _]]; [| contradiction].
    pose proof (runs_exec _ _ _ _ (pass_spec M c v He Hgo) Hx1) as Hp. unfold step_ok in Hp.
    destruct (tm_step (ftm_delta M) c) as [c1 |] eqn:Ec.
    + destruct Hp as [HGO1 He1].
      destruct (IHHx2 eq_refl c1 He1 (or_introl HGO1)) as [n [c' [[Hit [Hs Hb]] He']]].
      exists (S n), c'. split; [| exact He'].
      assert (Hn : tm_next_conf (ftm_delta M) c = c1) by (unfold tm_next_conf; rewrite Ec; reflexivity).
      split; [rewrite Nat.iter_succ_r, Hn; exact Hit |]. split; [exact Hs |].
      intros k Hk. destruct k as [| k]; [simpl; rewrite Ec; discriminate |].
      rewrite Nat.iter_succ_r, Hn. apply Hb. lia.
    + destruct Hp as [HGO1 He1].
      exact (IHHx2 eq_refl c He1 (or_intror (conj HGO1 Ec))).
Qed.

(** * Starting [U] on a table and an input *)

Definition uinit (M : ftm) (wl : list Symbol) : store := fun z =>
  if Nat.eqb z rT then tcode M
  else if Nat.eqb z rH then hd 0 wl
  else if Nat.eqb z rR then lcode (tl wl)
  else 0.

Lemma uinit_enc : forall M wl, enc M (tm_input wl) (uinit M wl).
Proof.
  intros M wl. destruct wl as [| a rest]; repeat split; reflexivity.
Qed.

Lemma U_start : forall M wl,
  runs (Seq (clr rGO) (Inc rGO)) (uinit M wl) (fun w => enc M (tm_input wl) w /\ w rGO = 1).
Proof.
  intros M wl. pose proof (uinit_enc M wl) as [HT [HQ [HL [HH HR]]]].
  apply runs_seq. eapply runs_conseq; [apply clr_spec' |]. intros w1 [HGO1 F1].
  apply runs_inc'. intros w2 HGO2 F2. split.
  - split; [| split; [| split; [| split]]]; fr; assumption.
  - rewrite HGO2, HGO1. reflexivity.
Qed.

(** The tape [U] holds, read off its registers. *)
Definition utape (w : store) : Tape :=
  {| tape_left := ldec (w rL); tape_head := w rH; tape_right := ldec (w rR) |}.

Lemma enc_utape : forall M c w, enc M c w -> utape w = tm_tape c.
Proof.
  intros M c w [_ [_ [HL [HH HR]]]]. unfold utape. rewrite HL, HH, HR, !ldec_lcode.
  destruct (tm_tape c); reflexivity.
Qed.

Lemma tm_computes_halts_in : forall d wl t,
  tm_computes d wl t <-> exists n c, halts_in d (tm_input wl) n c /\ tm_tape c = t.
Proof.
  intros d wl t. unfold tm_computes, tm_result, halts_in. split.
  - intros [n [c [H1 [H2 [H3 H4]]]]]. exists n, c. tauto.
  - intros [n [c [[H1 [H2 H4]] H3]]]. exists n, c. tauto.
Qed.

(** [U] finishes on a table and an input exactly when the table halts on
    that input, and then it holds the halting tape. *)
Theorem U_correct : forall M wl,
  (forall t, tm_computes (ftm_delta M) wl t ->
             exists w, exec U (uinit M wl) w /\ utape w = t) /\
  (forall w, exec U (uinit M wl) w -> tm_computes (ftm_delta M) wl (utape w)).
Proof.
  intros M wl. split.
  - intros t Ht. apply tm_computes_halts_in in Ht. destruct Ht as [n [c [Hh Ht]]].
    destruct (U_start M wl) as [w1 [Hx1 [He1 HGO1]]].
    destruct (Uloop_halts M n _ c Hh w1 He1 HGO1) as [w2 [Hx2 He2]].
    exists w2. split.
    + unfold U. inversion Hx1; subst. econstructor; [eassumption | econstructor; eassumption].
    + rewrite (enc_utape M c w2 He2). exact Ht.
  - intros w Hx. unfold U in Hx. inversion Hx as [| | | ? ? ? w0 ? Hc Hrest | | | |]; subst.
    inversion Hrest as [| | | ? ? ? w1 ? Hi Hl | | | |]; subst.
    destruct (U_start M wl) as [w1' [Hx1' [He1 HGO1]]].
    assert (w1' = w1).
    { apply (exec_deterministic (Seq (clr rGO) (Inc rGO)) (uinit M wl)); [exact Hx1' |].
      econstructor; eassumption. }
    subst w1'.
    destruct (Uloop_back M w1 w Hl (tm_input wl) He1 (or_introl HGO1)) as [n [c [Hh He]]].
    apply tm_computes_halts_in. exists n, c. split; [exact Hh |].
    symmetry. exact (enc_utape M c w He).
Qed.
