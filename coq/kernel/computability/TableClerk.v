(** TableClerk: one W program runs a tape clerk given by any tables.

    A tape clerk (Dialogue.v) is two finite Turing tables and a width [K].
    For any such clerk, [clerk_prog C] is one fixed W program, built from
    the two tables (written as numbers, [tcode]) and the width.  Given the
    input's number and the presses' list code, it keeps them, writes the
    counters of the opening store as a list, spells them on a tape exactly
    as [win] does, runs the opening table on that tape through the
    universal interpreter [U] of UInterp.v, and reads counter 0 back off
    the halting tape.  Then, press by press, it reads the counters [0 ..
    K-1] back off the last halting tape, puts the button in counter 1,
    spells the press tape, runs the press table through [U], and reads
    counter 0 again.  It ends with the list of the answers in order.

    Macros (each with a closed specification):
      half, bitp     halving, and testing one bit of a number.
      monus, ltp, maxp, dbl
                     cut-off subtraction, comparison, maximum, doubling.
      foldp, downp   a loop over the entries of a list code, and a loop
                     counting down.
      lead_at        a counter read off a tape held as head and right part
                     ([tread]).
      ocnts, pcnts   the counters the opening and a press start from, as a
                     list code.
      winp           the tape [win] spells for a list of counters, in the
                     form [U] starts on.
      urun           run a table, given as its code, through [U].

    Results (closed):
      table_clerk_gives_dialogue_program
                     a clerk given by any tables and any width that serves
                     the box gives one W program computing every finite
                     dialogue.
      tape_clerk_iff_dialogue_program
                     some tape clerk serves the box exactly when one W
                     program computes every finite dialogue. *)

(* It builds on Dialogue.v and the interpreter of UInterp.v.  The last
   theorem applies it to an effective Thiele machine. *)

From Coq Require Import List Arith.PeanoNat Lia.
Import ListNotations.
From Kernel Require Import AxCore AxThiele ProperSubsumption ShadowTuring TuringComplete
  WLang WLib WTuring UInterp Universal Converse Dialogue.
Import ProperSubsumption.

(** Light tactics for distinct registers. *)
Ltac nin := cbn [In]; let H := fresh in intro H;
  repeat match goal with H : _ \/ _ |- _ => destruct H end;
  first [congruence | contradiction].

Ltac nodup' := repeat (constructor; [nin |]); constructor.

Ltac sd := cbn [In]; let H := fresh in intro H;
  repeat match goal with H : _ \/ _ |- _ => destruct H end;
  first [ discriminate | contradiction
        | subst; match goal with Hu : ~ In _ _ |- _ => apply Hu; cbn [In]; tauto end ].

(** * Bits *)

Lemma testbit_2qr_S : forall q r n, r <= 1 -> Nat.testbit (2 * q + r) (S n) = Nat.testbit q n.
Proof.
  intros q r n Hr. destruct r as [| [| r]].
  - rewrite Nat.add_0_r. apply Nat.testbit_even_succ. lia'.
  - apply Nat.testbit_odd_succ. lia'.
  - lia'.
Qed.

Lemma testbit_2qr_0 : forall q r, r <= 1 -> Nat.testbit (2 * q + r) 0 = Nat.eqb r 1.
Proof.
  intros q r Hr. destruct r as [| [| r]].
  - rewrite Nat.add_0_r. apply Nat.testbit_even_0.
  - apply Nat.testbit_odd_0.
  - lia'.
Qed.

(** [q := a / 2], [r := a mod 2], [a := 0]. *)
Definition half (a q r : nat) : stmt :=
  Seq (clr q) (Seq (clr r) (While a (Seq (Dec a) (IfZ r (Inc r) (Seq (Dec r) (Inc q)))))).

Lemma half_spec : forall a q r v, NoDup [a; q; r] ->
  runs (half a q r) v (fun w => 2 * w q + w r = v a /\ w r <= 1 /\ w a = 0 /\
                                forall z, ~ In z [a; q; r] -> w z = v z).
Proof.
  intros a q r v Hnd. pose proof Hnd as Hnd'. nodup_neqs Hnd'. unfold half.
  apply runs_seq. eapply runs_conseq; [apply clr_spec' |]. intros w1 [Hq1 F1].
  apply runs_seq. eapply runs_conseq; [apply clr_spec' |]. intros w2 [Hr2 F2].
  apply (runs_while a _ (fun w => 2 * w q + w r + w a = v a /\ w r <= 1 /\
                                  forall z, ~ In z [a; q; r] -> w z = v z) (fun w => w a)).
  - intros w [Hs [Hr F]] Ha. apply runs_seq, runs_dec'. intros w3 Ha3 F3.
    apply runs_ifz; intro Hz.
    + apply runs_inc'. intros w4 Hr4 F4.
      assert (E4q : w4 q = w q) by (rewrite F4, F3 by congruence; reflexivity).
      assert (E4a : w4 a = pred (w a)) by (rewrite F4 by congruence; exact Ha3).
      rewrite F3 in Hz by congruence.
      split; [split; [| split] |].
      * rewrite E4q, E4a, Hr4, F3 by congruence. lia'.
      * rewrite Hr4, F3 by congruence. lia'.
      * intros z Hz'. notin Hz'. rewrite F4, F3 by congruence. apply F. nin.
      * rewrite E4a. lia'.
    + apply runs_seq, runs_dec'. intros w4 Hr4 F4. apply runs_inc'. intros w5 Hq5 F5.
      rewrite F3 in Hz by congruence.
      assert (E5q : w5 q = S (w q)) by (rewrite Hq5, F4, F3 by congruence; reflexivity).
      assert (E5r : w5 r = pred (w r)) by (rewrite F5, Hr4, F3 by congruence; reflexivity).
      assert (E5a : w5 a = pred (w a)) by (rewrite F5, F4 by congruence; exact Ha3).
      split; [split; [| split] |].
      * rewrite E5q, E5r, E5a. lia'.
      * rewrite E5r. lia'.
      * intros z Hz'. notin Hz'. rewrite F5, F4, F3 by congruence. apply F. nin.
      * rewrite E5a. lia'.
  - intros w [Hs [Hr F]] Ha. rewrite Ha in Hs. repeat split; [lia' | lia' | exact Ha | exact F].
  - split; [| split].
    + rewrite Hr2, (F2 q), Hq1, (F2 a), (F1 a) by nin. lia'.
    + rewrite Hr2. lia'.
    + intros z Hz. notin Hz. rewrite F2, F1 by nin. reflexivity.
Qed.

(** [o := 1] if bit [k] of [a] is set, else [o := 0]; [a] and [k] kept. *)
Definition bitp (a k o x c q r t : nat) : stmt :=
  Seq (clr x) (Seq (cpy a x t) (Seq (clr c) (Seq (cpy k c t)
  (Seq (While c (Seq (Dec c) (Seq (half x q r) (mov q x))))
  (Seq (half x q r) (Seq (clr o) (mov r o))))))).

Lemma bitp_spec : forall a k o x c q r t v, NoDup [a; k; o; x; c; q; r; t] ->
  runs (bitp a k o x c q r t) v
    (fun w => w o = (if Nat.testbit (v a) (v k) then 1 else 0) /\
              forall z, ~ In z [o; x; c; q; r; t] -> w z = v z).
Proof.
  intros a k o x c q r t v Hnd. pose proof Hnd as Hnd'. nodup_neqs Hnd'. unfold bitp.
  apply runs_seq. eapply runs_conseq; [apply clr_spec' |]. intros w1 [Hx1 F1].
  apply runs_seq. eapply runs_conseq; [apply (cpy_spec' a x t); congruence |].
  intros w2 [Ha2 [Hx2 [Ht2 F2]]].
  apply runs_seq. eapply runs_conseq; [apply clr_spec' |]. intros w3 [Hc3 F3].
  apply runs_seq. eapply runs_conseq; [apply (cpy_spec' k c t); congruence |].
  intros w4 [Hk4 [Hc4 [Ht4 F4]]].
  apply runs_seq. eapply runs_conseq.
  - apply (runs_while c _ (fun w => Nat.testbit (w x) (w c) = Nat.testbit (v a) (v k) /\
                                    forall z, ~ In z [o; x; c; q; r; t] -> w z = v z)
                          (fun w => w c)).
    + intros w [Hb F] Hc. apply runs_seq, runs_dec'. intros w5 Hc5 F5.
      apply runs_seq. eapply runs_conseq; [apply (half_spec x q r); nodup' |].
      intros w6 [Hh6 [Hr6 [Hx6 F6]]].
      eapply runs_conseq; [apply (mov_spec' q x); congruence |]. intros w7 [Hq7 [Hx7 F7]].
      assert (E7c : w7 c = pred (w c)) by (rewrite F7, F6 by nin; exact Hc5).
      assert (E7x : w7 x = w6 q) by (rewrite Hx7, Hx6; lia').
      split; [split |].
      * rewrite E7c, E7x. rewrite F5 in Hh6 by congruence.
        rewrite <- Hb, <- Hh6. destruct (w c) as [| m]; [lia' |].
        symmetry. apply testbit_2qr_S. exact Hr6.
      * intros z Hz. notin Hz. rewrite F7, F6, F5 by nin. apply F. nin.
      * rewrite E7c. lia'.
    + intros w Hw Hc. exact (conj Hc Hw).
    + assert (E4x : w4 x = v a) by (rewrite F4, F3 by nin; rewrite Hx2, Hx1, F1 by nin; lia').
      assert (E4c : w4 c = v k) by (rewrite Hc4, Hc3, F3, F2, F1 by nin; lia').
      split; [rewrite E4x, E4c; reflexivity |].
      intros z Hz. notin Hz. rewrite F4, F3, F2, F1 by nin. reflexivity.
  - intros w [Hc [Hb F]]. rewrite Hc in Hb.
    apply runs_seq. eapply runs_conseq; [apply (half_spec x q r); nodup' |].
    intros w6 [Hh6 [Hr6 [Hx6 F6]]].
    apply runs_seq. eapply runs_conseq; [apply clr_spec' |]. intros w7 [Ho7 F7].
    eapply runs_conseq; [apply (mov_spec' r o); congruence |]. intros w8 [Hr8 [Ho8 F8]].
    split.
    + rewrite Ho8, Ho7, (F7 r) by nin. rewrite <- Hb, <- Hh6, testbit_2qr_0 by exact Hr6.
      destruct (w6 r) as [| [| m]]; simpl; lia'.
    + intros z Hz. notin Hz. rewrite F8, F7, F6 by nin. apply F. nin.
Qed.

(** [d := x - y], cut off at 0; [x] and [y] kept. *)
Definition monus (x y d s t : nat) : stmt :=
  Seq (clr d) (Seq (cpy x d t) (Seq (clr s) (Seq (cpy y s t) (While s (Seq (Dec s) (Dec d)))))).

Lemma monus_spec : forall x y d s t v, NoDup [x; y; d; s; t] ->
  runs (monus x y d s t) v (fun w => w d = v x - v y /\ forall z, ~ In z [d; s; t] -> w z = v z).
Proof.
  intros x y d s t v Hnd. pose proof Hnd as Hnd'. nodup_neqs Hnd'. unfold monus.
  apply runs_seq. eapply runs_conseq; [apply clr_spec' |]. intros w1 [Kd1 F1].
  apply runs_seq. eapply runs_conseq; [apply (cpy_spec' x d t); congruence |].
  intros w2 [Hx2 [Kd2 [Ht2 F2]]].
  apply runs_seq. eapply runs_conseq; [apply clr_spec' |]. intros w3 [Hs3 F3].
  apply runs_seq. eapply runs_conseq; [apply (cpy_spec' y s t); congruence |].
  intros w4 [Hy4 [Hs4 [Ht4 F4]]].
  assert (E4d : w4 d = v x) by (rewrite F4, F3, Kd2, Kd1, F1 by nin; lia').
  assert (E4s : w4 s = v y) by (rewrite Hs4, Hs3, F3, F2, F1 by nin; lia').
  assert (F4' : forall z, ~ In z [d; s; t] -> w4 z = v z).
  { intros z Hz. notin Hz. rewrite F4, F3, F2, F1 by nin. reflexivity. }
  apply (runs_while s _ (fun w => w d = v x - (v y - w s) /\ w s <= v y /\
                                  forall z, ~ In z [d; s; t] -> w z = v z) (fun w => w s)).
  - intros w [Gd [Hs F]] Hnz. apply runs_seq, runs_dec'. intros w5 Hs5 F5.
    apply runs_dec'. intros w6 Kd6 F6.
    split; [split; [| split] |].
    + rewrite Kd6, F5, (F6 s), Hs5, Gd by congruence. lia'.
    + rewrite F6, Hs5 by congruence. lia'.
    + intros z Hz. notin Hz. rewrite F6, F5 by nin. apply F. nin.
    + rewrite F6, Hs5 by congruence. lia'.
  - intros w [Gd [Hs F]] Hz. rewrite Hz in Gd. split; [rewrite Gd; lia' | exact F].
  - split; [| split]; [rewrite E4d, E4s; lia' | lia' | exact F4'].
Qed.

(** [o := 1] if [i < e], else [o := 0]. *)
Definition ltp (i e o d s t : nat) : stmt :=
  Seq (monus e i d s t) (Seq (clr o) (IfZ d Skip (Inc o))).

Lemma ltp_spec : forall i e o d s t v, NoDup [i; e; o; d; s; t] ->
  runs (ltp i e o d s t) v
    (fun w => w o = (if Nat.ltb (v i) (v e) then 1 else 0) /\
              forall z, ~ In z [o; d; s; t] -> w z = v z).
Proof.
  intros i e o d s t v Hnd. pose proof Hnd as Hnd'. nodup_neqs Hnd'. unfold ltp.
  apply runs_seq. eapply runs_conseq; [apply (monus_spec e i d s t); nodup' |].
  intros w1 [Kd1 F1].
  apply runs_seq. eapply runs_conseq; [apply clr_spec' |]. intros w2 [Ho2 F2].
  apply runs_ifz; intro Hz.
  - apply runs_skip. rewrite F2 in Hz by nin. split.
    + rewrite Ho2. destruct (Nat.ltb_spec (v i) (v e)); lia'.
    + intros z Hz'. notin Hz'. rewrite F2, F1 by nin. reflexivity.
  - apply runs_inc'. intros w3 Ho3 F3. rewrite F2 in Hz by nin. split.
    + rewrite Ho3, Ho2. destruct (Nat.ltb_spec (v i) (v e)); lia'.
    + intros z Hz'. notin Hz'. rewrite F3, F2, F1 by nin. reflexivity.
Qed.

(** [m := max m e]. *)
Definition maxp (m e d s t : nat) : stmt := Seq (monus e m d s t) (mov d m).

Lemma maxp_spec : forall m e d s t v, NoDup [m; e; d; s; t] ->
  runs (maxp m e d s t) v
    (fun w => w m = Nat.max (v m) (v e) /\ forall z, ~ In z [m; d; s; t] -> w z = v z).
Proof.
  intros m e d s t v Hnd. pose proof Hnd as Hnd'. nodup_neqs Hnd'. unfold maxp.
  apply runs_seq. eapply runs_conseq; [apply (monus_spec e m d s t); nodup' |].
  intros w1 [Kd1 F1].
  eapply runs_conseq; [apply (mov_spec' d m); congruence |]. intros w2 [Kd2 [Hm2 F2]].
  split.
  - rewrite Hm2, Kd1, F1 by nin. lia'.
  - intros z Hz. notin Hz. rewrite F2, F1 by nin. reflexivity.
Qed.

(** [x := 2 * x]. *)
Definition dbl (x y : nat) : stmt :=
  Seq (clr y) (Seq (mov x y) (While y (Seq (Dec y) (Seq (Inc x) (Inc x))))).

Lemma dbl_spec : forall x y v, x <> y ->
  runs (dbl x y) v (fun w => w x = 2 * v x /\ forall z, ~ In z [x; y] -> w z = v z).
Proof.
  intros x y v Hxy. unfold dbl.
  apply runs_seq. eapply runs_conseq; [apply clr_spec' |]. intros w1 [Hy1 F1].
  apply runs_seq. eapply runs_conseq; [apply (mov_spec' x y); congruence |].
  intros w2 [Hx2 [Hy2 F2]].
  apply (runs_while y _ (fun w => w x + 2 * w y = 2 * v x /\
                                  forall z, ~ In z [x; y] -> w z = v z) (fun w => w y)).
  - intros w [Hs F] Hnz. apply runs_seq, runs_dec'. intros w3 Hy3 F3.
    apply runs_seq, runs_inc'. intros w4 Hx4 F4. apply runs_inc'. intros w5 Hx5 F5.
    split; [split |].
    + rewrite Hx5, (F5 y), Hx4, (F4 y), Hy3, (F3 x) by congruence. lia'.
    + intros z Hz. notin Hz. rewrite F5, F4, F3 by nin. apply F. nin.
    + rewrite F5, F4, Hy3 by congruence. lia'.
  - intros w [Hs F] Hz. split; [lia' | exact F].
  - split.
    + rewrite Hx2, Hy2, Hy1, (F1 x) by nin. lia'.
    + intros z Hz. notin Hz. rewrite F2, F1 by nin. reflexivity.
Qed.

(** * Two loop shapes *)

(** Run [body] once for each entry of the list in [L], the entry in [E]. *)
Definition foldp (L E Z : nat) (body : stmt) : stmt := While L (Seq (unconsp L E Z) body).

Lemma foldp_spec : forall L E Z body (Pr : list nat -> store -> Prop) l v,
  NoDup [L; E; Z] -> v L = lcode l -> Pr [] v ->
  (forall pre e rem w w1, pre ++ e :: rem = l -> Pr pre w -> w L = lcode (e :: rem) ->
     w1 L = lcode rem -> w1 E = e -> (forall z, ~ In z [L; E; Z] -> w1 z = w z) ->
     runs body w1 (fun w' => Pr (pre ++ [e]) w' /\ w' L = lcode rem)) ->
  runs (foldp L E Z body) v (fun w => Pr l w /\ w L = 0).
Proof.
  intros L E Z body Pr l v Hnd HL H0 Hb. unfold foldp.
  apply (runs_while L _ (fun w => exists pre rem, pre ++ rem = l /\ w L = lcode rem /\ Pr pre w)
                        (fun w => w L)).
  - intros w [pre [rem [He [HwL HP]]]] Hnz.
    destruct rem as [| e rem]; [simpl in HwL; contradiction |].
    apply runs_seq. eapply runs_conseq;
      [apply (unconsp_spec L E Z w e (lcode rem)); [exact Hnd | exact HwL] |].
    intros w1 [HE1 [HL1 [HZ1 F1]]].
    eapply runs_conseq; [apply (Hb pre e rem w w1 He HP HwL HL1 HE1 F1) |].
    intros w2 [HP2 HL2]. split.
    + exists (pre ++ [e]), rem. split; [rewrite <- app_assoc; exact He |]. split; assumption.
    + rewrite HL2, HwL. simpl. pose proof (pr_ge_r e (lcode rem)). lia.
  - intros w [pre [rem [He [HwL HP]]]] Hz. rewrite Hz in HwL. symmetry in HwL.
    apply lcode_zero in HwL. subst rem. rewrite app_nil_r in He. subst pre. split; assumption.
  - exists [], l. split; [reflexivity | split; assumption].
Qed.

(** Run [body] for [Z] = n-1, ..., 1, 0, starting from [Z] = n. *)
Definition downp (Z : nat) (body : stmt) : stmt := While Z (Seq (Dec Z) body).

Lemma downp_spec : forall Z body (Pr : nat -> store -> Prop) n v,
  v Z = n -> Pr n v ->
  (forall j w w1, j < n -> Pr (S j) w -> w Z = S j -> w1 Z = j ->
     (forall z, z <> Z -> w1 z = w z) -> runs body w1 (fun w' => Pr j w' /\ w' Z = j)) ->
  runs (downp Z body) v (fun w => Pr 0 w /\ w Z = 0).
Proof.
  intros Z body Pr n v HZ H0 Hb. unfold downp.
  apply (runs_while Z _ (fun w => w Z <= n /\ Pr (w Z) w) (fun w => w Z)).
  - intros w [Hle HP] Hnz. destruct (w Z) as [| j] eqn:Ej; [contradiction |].
    apply runs_seq, runs_dec'. intros w1 HZ1 F1. rewrite Ej in HZ1. simpl in HZ1.
    eapply runs_conseq; [apply (Hb j w w1 ltac:(lia) HP Ej HZ1 F1) |].
    intros w2 [HP2 HZ2]. rewrite HZ2. split; [split; [lia | exact HP2] | lia].
  - intros w [_ HP] Hz. rewrite Hz in HP. split; assumption.
  - rewrite HZ. split; [lia | exact H0].
Qed.

(** * Registers of the clerk's program

    [U] works in registers 0 to 19.  The program keeps its own data from
    register 20 up, where [U] never looks. *)

Local Notation gX := 20 (only parsing).
Local Notation gBL := 21 (only parsing).
Local Notation gACC := 22 (only parsing).
Local Notation gCS := 23 (only parsing).
Local Notation gTH := 24 (only parsing).
Local Notation gTR := 25 (only parsing).
Local Notation gBB := 26 (only parsing).
Local Notation gZ := 27 (only parsing).
Local Notation gV := 28 (only parsing).
Local Notation gY := 29 (only parsing).
Local Notation gT := 30 (only parsing).
Local Notation gZs := 31 (only parsing).
Local Notation gS := 32 (only parsing).
Local Notation gU := 33 (only parsing).
Local Notation gLL := 34 (only parsing).
Local Notation gKK := 35 (only parsing).
Local Notation gEE := 36 (only parsing).
Local Notation gOO := 37 (only parsing).
Local Notation gE1 := 38 (only parsing).
Local Notation gBX := 39 (only parsing).
Local Notation gBC := 40 (only parsing).
Local Notation gBQ := 41 (only parsing).
Local Notation gBR := 42 (only parsing).
Local Notation gM := 43 (only parsing).
Local Notation gRC := 44 (only parsing).
Local Notation gI := 45 (only parsing).
Local Notation gWL := 46 (only parsing).
Local Notation gL2 := 47 (only parsing).
Local Notation gE2 := 48 (only parsing).
Local Notation gD := 49 (only parsing).
Local Notation gY2 := 50 (only parsing).
Local Notation gO2 := 51 (only parsing).
Local Notation gCV := 52 (only parsing).
Local Notation gH := 53 (only parsing).

(** * Reading a counter off a tape *)

(** [gV := tread z t], for [gKK] = [z + 1] and the tape [t] held as its
    head in [gTH] and the code of its right part in [gTR]. *)
Definition lead_at : stmt :=
  Seq (clr gE1) (Seq (cpy gTH gE1 gT) (Seq (clr gLL) (Seq (cpy gTR gLL gT)
  (Seq (consp gE1 gLL gZs gS gU) (Seq (clr gV)
  (While gLL (Seq (unconsp gLL gEE gZs)
     (Seq (bitp gEE gKK gOO gBX gBC gBQ gBR gT) (IfZ gOO (clr gLL) (Inc gV)))))))))).

Lemma lead_at_spec : forall v z t, v gKK = S z -> v gTH = tape_head t ->
  v gTR = lcode (tape_right t) ->
  runs lead_at v (fun w => w gV = tread z t /\
    forall u, ~ In u [gV; gT; gZs; gS; gU; gLL; gEE; gOO; gE1; gBX; gBC; gBQ; gBR] -> w u = v u).
Proof.
  intros v z t HK HH HR. unfold lead_at.
  apply runs_seq. eapply runs_conseq; [apply clr_spec' |]. intros w1 [HE1 F1].
  apply runs_seq. eapply runs_conseq; [apply (cpy_spec' gTH gE1 gT); lia |].
  intros w2 [HH2 [HE2 [_ F2]]].
  apply runs_seq. eapply runs_conseq; [apply clr_spec' |]. intros w3 [HL3 F3].
  apply runs_seq. eapply runs_conseq; [apply (cpy_spec' gTR gLL gT); lia |].
  intros w4 [HR4 [HL4 [_ F4]]].
  apply runs_seq. eapply runs_conseq; [apply (consp_spec gE1 gLL gZs gS gU); nd_lia |].
  intros w5 [HL5 [_ [_ [_ [_ F5]]]]].
  apply runs_seq. eapply runs_conseq; [apply clr_spec' |]. intros w6 [HV6 F6].
  assert (E4E : w4 gE1 = tape_head t).
  { rewrite (F4 gE1), (F3 gE1), HE2, HE1, (F1 gTH) by sd. exact HH. }
  assert (E4L : w4 gLL = lcode (tape_right t)).
  { rewrite HL4, HL3, (F3 gTR), (F2 gTR), (F1 gTR) by sd. exact HR. }
  assert (E6L : w6 gLL = lcode (tape_head t :: tape_right t)).
  { rewrite (F6 gLL), HL5, E4E, E4L by sd. reflexivity. }
  assert (F6' : forall u, ~ In u [gV; gT; gZs; gS; gU; gLL; gEE; gOO; gE1; gBX; gBC; gBQ; gBR] ->
                  w6 u = v u).
  { intros u Hu. rewrite F6, F5, F4, F3, F2, F1 by sd. reflexivity. }
  apply (runs_while gLL _ (fun w => exists rem, w gLL = lcode rem /\ w gV + lead z rem = tread z t /\
            forall u, ~ In u [gV; gT; gZs; gS; gU; gLL; gEE; gOO; gE1; gBX; gBC; gBQ; gBR] ->
              w u = v u) (fun w => w gLL)).
  - intros w [rem [HL [HV F]]] Hnz. destruct rem as [| e rem]; [simpl in HL; contradiction |].
    apply runs_seq. eapply runs_conseq;
      [apply (unconsp_spec gLL gEE gZs w e (lcode rem)); [nd_lia | exact HL] |].
    intros w7 [HE7 [HL7 [_ F7]]].
    apply runs_seq. eapply runs_conseq; [apply (bitp_spec gEE gKK gOO gBX gBC gBQ gBR gT); nd_lia |].
    intros w8 [HO8 F8].
    assert (EK : w7 gKK = S z).
    { rewrite F7, F by sd. exact HK. }
    rewrite HE7, EK in HO8. cbn [lead] in HV.
    apply runs_ifz; intro Ho.
    + apply runs_conseq with (Q1 := fun w' => w' gLL = 0 /\ forall u, ~ In u [gLL] -> w' u = w8 u);
        [apply clr_spec' |]. intros w9 [HL9 F9].
      destruct (Nat.testbit e (S z)); [lia |].
      split.
      * exists []. split; [exact HL9 |]. split.
        -- rewrite F9, F8, F7 by sd. simpl. lia.
        -- intros u Hu. rewrite F9, F8, F7 by sd. apply F. exact Hu.
      * rewrite HL9, HL. simpl. lia.
    + apply runs_inc'. intros w9 HV9 F9.
      destruct (Nat.testbit e (S z)); [| lia].
      split.
      * exists rem. split; [rewrite F9, F8 by sd; exact HL7 |]. split.
        -- rewrite HV9, F8, F7 by sd. lia.
        -- intros u Hu. rewrite F9, F8, F7 by sd. apply F. exact Hu.
      * rewrite F9, F8, HL7, HL by sd. simpl.
        pose proof (pr_ge_r e (lcode rem)). lia.
  - intros w [rem [HL [HV F]]] Hz. rewrite Hz in HL. symmetry in HL. apply lcode_zero in HL.
    subst rem. simpl in HV. split; [lia | exact F].
  - exists (tape_head t :: tape_right t). split; [exact E6L |]. split; [| exact F6'].
    rewrite HV6. reflexivity.
Qed.

(** * Writing down the counters *)

Lemma seq_split : forall j K, j < K -> seq j (K - j) = j :: seq (S j) (K - S j).
Proof. intros j K H. replace (K - j) with (S (K - S j)) by lia. reflexivity. Qed.

Lemma seq_nil : forall K, seq K (K - K) = [].
Proof. intro K. rewrite Nat.sub_diag. reflexivity. Qed.

(** [gCS := ] the code of the list of the counters [0 .. K-1] of the store
    holding the input [x] (in [gX]) in counter 0 and nothing else. *)
Definition ocnts (K : nat) : stmt :=
  Seq (clr gCS) (Seq (setc gZ K) (downp gZ
    (Seq (clr gV) (Seq (IfZ gZ (cpy gX gV gT) Skip) (consp gV gCS gZs gS gU))))).

Lemma ocnts_spec : forall K x v, v gX = x ->
  runs (ocnts K) v (fun w => w gCS = lcode (map (ostore x) (seq 0 K)) /\
    forall u, ~ In u [gCS; gZ; gV; gT; gZs; gS; gU] -> w u = v u).
Proof.
  intros K x v HX. unfold ocnts.
  apply runs_seq. eapply runs_conseq; [apply clr_spec' |]. intros w1 [HC1 F1].
  apply runs_seq. eapply runs_conseq; [apply setc_spec |]. intros w2 [HZ2 F2].
  eapply runs_conseq.
  - apply (downp_spec gZ _ (fun j w => w gCS = lcode (map (ostore x) (seq j (K - j))) /\
             forall u, ~ In u [gCS; gZ; gV; gT; gZs; gS; gU] -> w u = v u) K w2 HZ2).
    + split.
      * rewrite seq_nil. rewrite F2, HC1 by lia. reflexivity.
      * intros u Hu. rewrite F2, F1 by sd. reflexivity.
    + intros j w w3 Hj [HC F] HZw HZ3 F3.
      apply runs_seq. eapply runs_conseq; [apply clr_spec' |]. intros w4 [HV4 F4].
      apply runs_seq.
      apply runs_conseq with (Q1 := fun w' => w' gV = ostore x j /\
                                forall u, ~ In u [gV; gT] -> w' u = w4 u).
      * apply runs_ifz; intro Hz.
        -- eapply runs_conseq; [apply (cpy_spec' gX gV gT); lia |]. intros w5 [HX5 [HV5 [_ F5]]].
           rewrite F4 in Hz by sd. rewrite HZ3 in Hz. replace j with 0 by lia.
           split; [| exact F5]. rewrite HV5, HV4, F4, F3, F by sd. rewrite HX. reflexivity.
        -- apply runs_skip. rewrite F4 in Hz by sd. rewrite HZ3 in Hz.
           split; [| reflexivity]. rewrite HV4. unfold ostore.
           destruct (Nat.eqb_spec j 0); [lia | reflexivity].
      * intros w5 [HV5 F5].
        eapply runs_conseq; [apply (consp_spec gV gCS gZs gS gU); nd_lia |].
        intros w6 [HC6 [_ [_ [_ [_ F6]]]]]. split; [split |].
        -- rewrite HC6, HV5, F5, F4, F3, HC by sd. rewrite (seq_split j K Hj). reflexivity.
        -- intros u Hu. rewrite F6, F5, F4, F3, F by sd. reflexivity.
        -- rewrite F6, F5, F4 by sd. exact HZ3.
  - intros w [[HC F] _]. split; [rewrite HC, Nat.sub_0_r; reflexivity | exact F].
Qed.

(** [gCS := ] the code of the list of the counters [0 .. K-1] a press
    starts from: counter 1 is the button (in [gBB]); every other counter is
    read off the tape held in [gTH] and [gTR]. *)
Definition pcnts (K : nat) : stmt :=
  Seq (clr gCS) (Seq (setc gZ K) (downp gZ
    (Seq (clr gY) (Seq (cpy gZ gY gT) (Seq (clr gKK) (Seq (cpy gZ gKK gT) (Seq (Inc gKK)
    (Seq (IfZ gY lead_at (Seq (Dec gY) (IfZ gY (Seq (clr gV) (cpy gBB gV gT)) lead_at)))
    (consp gV gCS gZs gS gU))))))))).

Lemma pcnts_spec : forall K b t v, v gTH = tape_head t -> v gTR = lcode (tape_right t) ->
  v gBB = b ->
  runs (pcnts K) v (fun w =>
    w gCS = lcode (map (fun z => if Nat.eqb z 1 then b else tread z t) (seq 0 K)) /\
    forall u, ~ In u [gCS; gZ; gY; gKK; gV; gT; gZs; gS; gU; gLL; gEE; gOO; gE1; gBX; gBC; gBQ; gBR] ->
      w u = v u).
Proof.
  intros K b t v HH HR HB. unfold pcnts.
  set (f := fun z => if Nat.eqb z 1 then b else tread z t).
  apply runs_seq. eapply runs_conseq; [apply clr_spec' |]. intros w1 [HC1 F1].
  apply runs_seq. eapply runs_conseq; [apply setc_spec |]. intros w2 [HZ2 F2].
  eapply runs_conseq.
  - apply (downp_spec gZ _ (fun j w => w gCS = lcode (map f (seq j (K - j))) /\
             forall u, ~ In u [gCS; gZ; gY; gKK; gV; gT; gZs; gS; gU; gLL; gEE; gOO; gE1; gBX; gBC;
                               gBQ; gBR] -> w u = v u) K w2 HZ2).
    + split.
      * rewrite seq_nil. rewrite F2, HC1 by lia. reflexivity.
      * intros u Hu. rewrite F2, F1 by sd. reflexivity.
    + intros j w w3 Hj [HC F] HZw HZ3 F3.
      apply runs_seq. eapply runs_conseq; [apply clr_spec' |]. intros w4 [HY4 F4].
      apply runs_seq. eapply runs_conseq; [apply (cpy_spec' gZ gY gT); lia |].
      intros w5 [HZ5 [HY5 [_ F5]]].
      apply runs_seq. eapply runs_conseq; [apply clr_spec' |]. intros w6 [HK6 F6].
      apply runs_seq. eapply runs_conseq; [apply (cpy_spec' gZ gKK gT); lia |].
      intros w7 [HZ7 [HK7 [_ F7]]].
      apply runs_seq, runs_inc'. intros w8 HK8 F8.
      assert (EZ : w4 gZ = j) by (rewrite F4; [exact HZ3 | sd]).
      assert (E8Y : w8 gY = j) by (rewrite F8, F7, F6, HY5, HY4, EZ by sd; lia).
      assert (E8K : w8 gKK = S j) by (rewrite HK8, HK7, HK6, F6, HZ5, EZ by sd; lia).
      assert (E8H : w8 gTH = tape_head t) by (rewrite F8, F7, F6, F5, F4, F3, F by sd; exact HH).
      assert (E8R : w8 gTR = lcode (tape_right t))
        by (rewrite F8, F7, F6, F5, F4, F3, F by sd; exact HR).
      assert (E8Z : w8 gZ = j) by (rewrite F8, HZ7, F6, HZ5 by sd; exact EZ).
      apply runs_seq.
      apply runs_conseq with (Q1 := fun w' => w' gV = f j /\
         forall u, ~ In u [gY; gV; gT; gZs; gS; gU; gLL; gEE; gOO; gE1; gBX; gBC; gBQ; gBR] ->
           w' u = w8 u).
      * apply runs_ifz; intro Hz.
        -- rewrite E8Y in Hz. rewrite Hz in *.
           eapply runs_conseq; [apply (lead_at_spec w8 0 t E8K E8H E8R) |].
           intros w9 [HV9 F9]. split; [exact HV9 |]. intros u Hu. apply F9. sd.
        -- apply runs_seq, runs_dec'. intros w9 HY9 F9. rewrite E8Y in HY9, Hz.
           apply runs_ifz; intro Hz1.
           ++ rewrite HY9 in Hz1. assert (Ej1 : j = 1) by lia. rewrite Ej1 in *.
              apply runs_seq. eapply runs_conseq; [apply clr_spec' |]. intros w10 [HV10 F10].
              eapply runs_conseq; [apply (cpy_spec' gBB gV gT); lia |].
              intros w11 [HB11 [HV11 [_ F11]]]. split.
              ** rewrite HV11, HV10, F10, F9, F8, F7, F6, F5, F4, F3, F by sd.
                 rewrite HB. reflexivity.
              ** intros u Hu. rewrite F11, F10, F9 by sd. reflexivity.
           ++ rewrite HY9 in Hz1.
              assert (E9K : w9 gKK = S j) by (rewrite F9 by sd; exact E8K).
              assert (E9H : w9 gTH = tape_head t) by (rewrite F9 by sd; exact E8H).
              assert (E9R : w9 gTR = lcode (tape_right t)) by (rewrite F9 by sd; exact E8R).
              eapply runs_conseq; [apply (lead_at_spec w9 j t E9K E9H E9R) |].
              intros w10 [HV10 F10]. split.
              ** rewrite HV10. unfold f. destruct (Nat.eqb_spec j 1); [lia | reflexivity].
              ** intros u Hu. rewrite F10, F9 by sd. reflexivity.
      * intros w9 [HV9 F9].
        eapply runs_conseq; [apply (consp_spec gV gCS gZs gS gU); nd_lia |].
        intros w10 [HC10 [_ [_ [_ [_ F10]]]]]. split; [split |].
        -- rewrite HC10, HV9, F9, F8, F7, F6, F5, F4, F3, HC by sd.
           rewrite (seq_split j K Hj). reflexivity.
        -- intros u Hu. rewrite F10, F9, F8, F7, F6, F5, F4, F3, F by sd. reflexivity.
        -- rewrite F10, F9 by sd. exact E8Z.
  - intros w [[HC F] _]. split; [rewrite HC, Nat.sub_0_r; reflexivity | exact F].
Qed.

(** * Writing counters onto a tape

    [win K c] spells the counters [c 0 .. c (K-1)] cell by cell; it
    depends on them only through their list. *)

Definition cellL (cs : list nat) (i : nat) : nat :=
  bnum (Nat.eqb i 0 :: map (fun e => Nat.ltb i e) cs).

Definition winL (cs : list nat) : list Symbol := map (cellL cs) (seq 0 (S (list_max cs))).

Lemma win_winL : forall K c, win K c = winL (map c (seq 0 K)).
Proof.
  intros K c. unfold win, winL, bnd, cellL, cellv, cbits. apply map_ext. intro i.
  rewrite map_map. reflexivity.
Qed.

Lemma horner_bnum : forall (g : nat -> bool) l acc,
  fold_left (fun a e => 2 * a + (if g e then 1 else 0)) (rev l) acc =
  2 ^ length l * acc + bnum (map g l).
Proof.
  intros g l. induction l as [| e l IH]; intro acc.
  - simpl. lia.
  - simpl rev. rewrite fold_left_app, IH. cbn [fold_left length map bnum Nat.pow].
    destruct (g e); lia.
Qed.

(** Put the cell [i] (in [gI]) of the counters onto the front of the list
    in [gWL]; [gRC] holds the counters' list reversed. *)
Definition cellp : stmt :=
  Seq (clr gCV) (Seq (clr gL2) (Seq (cpy gRC gL2 gT)
  (Seq (foldp gL2 gE2 gZs (Seq (dbl gCV gY2) (Seq (ltp gI gE2 gO2 gD gY2 gT) (mov gO2 gCV))))
  (Seq (dbl gCV gY2) (Seq (IfZ gI (Inc gCV) Skip) (consp gCV gWL gZs gS gU)))))).

Lemma cellp_spec : forall cs l v, v gRC = lcode (rev cs) -> v gWL = lcode l ->
  runs cellp v (fun w => w gWL = lcode (cellL cs (v gI) :: l) /\
    forall u, ~ In u [gCV; gL2; gT; gE2; gZs; gD; gY2; gO2; gS; gU; gWL] -> w u = v u).
Proof.
  intros cs l v HRC HWL. unfold cellp.
  set (i := v gI).
  set (step := fun a e => 2 * a + (if Nat.ltb i e then 1 else 0)).
  apply runs_seq. eapply runs_conseq; [apply clr_spec' |]. intros w1 [HV1 F1].
  apply runs_seq. eapply runs_conseq; [apply clr_spec' |]. intros w2 [HL2 F2].
  apply runs_seq. eapply runs_conseq; [apply (cpy_spec' gRC gL2 gT); lia |].
  intros w3 [HR3 [HL3 [_ F3]]].
  apply runs_seq. eapply runs_conseq.
  - apply (foldp_spec gL2 gE2 gZs _ (fun pre w => w gCV = fold_left step pre 0 /\
             forall u, ~ In u [gCV; gL2; gT; gE2; gZs; gD; gY2; gO2] -> w u = v u) (rev cs) w3).
    + nd_lia.
    + rewrite HL3, HL2, F2, F1 by sd. exact HRC.
    + split.
      * rewrite F3, F2, HV1 by sd. reflexivity.
      * intros u Hu. rewrite F3, F2, F1 by sd. reflexivity.
    + intros pre e rem w w4 _ [HV F] HL HL4 HE4 F4.
      apply runs_seq. eapply runs_conseq; [apply (dbl_spec gCV gY2); lia |]. intros w5 [HV5 F5].
      apply runs_seq. eapply runs_conseq; [apply (ltp_spec gI gE2 gO2 gD gY2 gT); nd_lia |].
      intros w6 [HO6 F6].
      eapply runs_conseq; [apply (mov_spec' gO2 gCV); lia |]. intros w7 [HO7 [HV7 F7]].
      split; [split |].
      * rewrite HV7, HO6, (F6 gCV), HV5, (F4 gCV), HV by sd.
        rewrite (F5 gI), (F4 gI), (F gI), (F5 gE2), HE4 by sd.
        rewrite fold_left_app. reflexivity.
      * intros u Hu. rewrite F7, F6, F5, F4, F by sd. reflexivity.
      * rewrite F7, F6, F5 by sd. exact HL4.
  - intros w [[HV F] _].
    apply runs_seq. eapply runs_conseq; [apply (dbl_spec gCV gY2); lia |]. intros w5 [HV5 F5].
    apply runs_seq.
    apply runs_conseq with (Q1 := fun w' => w' gCV = cellL cs i /\
                                   forall u, ~ In u [gCV] -> w' u = w5 u).
    + assert (Ec : cellL cs i = (if Nat.eqb i 0 then 1 else 0) + 2 * w gCV).
      { rewrite HV. unfold step. rewrite horner_bnum, Nat.mul_0_r, Nat.add_0_l. reflexivity. }
      assert (EI : w5 gI = i) by (rewrite F5, F by sd; reflexivity).
      apply runs_ifz; intro Hz.
      * apply runs_inc'. intros w6 HV6 F6. split.
        -- rewrite HV6, HV5, Ec. rewrite EI in Hz. rewrite Hz. simpl. lia.
        -- intros u Hu. apply F6. sd.
      * apply runs_skip. split; [| reflexivity].
        rewrite HV5, Ec. rewrite EI in Hz. destruct (Nat.eqb_spec i 0); [lia | lia].
    + intros w6 [HV6 F6].
      eapply runs_conseq; [apply (consp_spec gCV gWL gZs gS gU); nd_lia |].
      intros w7 [HW7 [_ [_ [_ [_ F7]]]]]. split.
      * rewrite HW7, HV6, F6, F5, F, HWL by sd. reflexivity.
      * intros u Hu. rewrite F7, F6, F5, F by sd. reflexivity.
Qed.

(** From the counters' list code in [gCS], the tape [win] spells, as [U]
    takes it: its first cell in register 3, the code of the rest in
    register 4. *)
Definition winp : stmt :=
  Seq (clr gM) (Seq (clr gL2) (Seq (cpy gCS gL2 gT)
  (Seq (foldp gL2 gE2 gZs (maxp gM gE2 gD gY2 gT))
  (Seq (clr gRC) (Seq (clr gL2) (Seq (cpy gCS gL2 gT) (Seq (revp gL2 gRC gH gZs gS gU)
  (Seq (clr gWL) (Seq (clr gI) (Seq (cpy gM gI gT) (Seq (Inc gI)
  (Seq (downp gI cellp)
  (Seq (clr 3) (Seq (clr 4) (Seq (unconsp gWL 3 gZs) (mov gWL 4)))))))))))))))).

Lemma winp_spec : forall cs v, v gCS = lcode cs ->
  runs winp v (fun w => w 3 = hd 0 (winL cs) /\ w 4 = lcode (tl (winL cs)) /\
    forall u, ~ In u [gM; gL2; gT; gE2; gZs; gD; gY2; gRC; gH; gS; gU; gWL; gI; gCV; gO2; 3; 4] ->
      w u = v u).
Proof.
  intros cs v HCS. unfold winp.
  apply runs_seq. eapply runs_conseq; [apply clr_spec' |]. intros w1 [HM1 F1].
  apply runs_seq. eapply runs_conseq; [apply clr_spec' |]. intros w2 [HL2 F2].
  apply runs_seq. eapply runs_conseq; [apply (cpy_spec' gCS gL2 gT); lia |].
  intros w3 [HC3 [HL3 [_ F3]]].
  apply runs_seq. eapply runs_conseq.
  { apply (foldp_spec gL2 gE2 gZs _ (fun pre w => w gM = list_max pre /\
             forall u, ~ In u [gM; gL2; gT; gE2; gZs; gD; gY2] -> w u = v u) cs w3).
    - nd_lia.
    - rewrite HL3, HL2, F2, F1 by sd. exact HCS.
    - split.
      + rewrite F3, F2, HM1 by sd. reflexivity.
      + intros u Hu. rewrite F3, F2, F1 by sd. reflexivity.
    - intros pre e rem w w4 _ [HM F] HL HL4 HE4 F4.
      eapply runs_conseq; [apply (maxp_spec gM gE2 gD gY2 gT); nd_lia |]. intros w5 [HM5 F5].
      split; [split |].
      + rewrite HM5, F4, HM, HE4, list_max_app by sd. simpl. lia.
      + intros u Hu. rewrite F5, F4, F by sd. reflexivity.
      + rewrite F5 by sd. exact HL4. }
  intros w4 [[HM4 F4] _].
  apply runs_seq. eapply runs_conseq; [apply clr_spec' |]. intros w5 [HR5 F5].
  apply runs_seq. eapply runs_conseq; [apply clr_spec' |]. intros w6 [HL6 F6].
  apply runs_seq. eapply runs_conseq; [apply (cpy_spec' gCS gL2 gT); lia |].
  intros w7 [HC7 [HL7 [_ F7]]].
  apply runs_seq. eapply runs_conseq;
    [apply (revp_spec gL2 gRC gH gZs gS gU w7 cs []); [nd_lia | | ] |].
  { rewrite HL7, HL6, F6, F5, F4 by sd. exact HCS. }
  { rewrite F7, F6, HR5 by sd. reflexivity. }
  intros w8 [HR8 F8]. rewrite app_nil_r in HR8.
  apply runs_seq. eapply runs_conseq; [apply clr_spec' |]. intros w9 [HW9 F9].
  apply runs_seq. eapply runs_conseq; [apply clr_spec' |]. intros w10 [HI10 F10].
  apply runs_seq. eapply runs_conseq; [apply (cpy_spec' gM gI gT); lia |].
  intros w11 [HM11 [HI11 [_ F11]]].
  apply runs_seq, runs_inc'. intros w12 HI12 F12.
  set (M := list_max cs).
  assert (E12I : w12 gI = S M).
  { rewrite HI12, HI11, HI10, F10, F9, F8, F7, F6, F5, HM4 by sd. reflexivity. }
  apply runs_seq. eapply runs_conseq.
  { apply (downp_spec gI cellp (fun j w => w gWL = lcode (map (cellL cs) (seq j (S M - j))) /\
             w gRC = lcode (rev cs) /\
             forall u, ~ In u [gM; gL2; gT; gE2; gZs; gD; gY2; gRC; gH; gS; gU; gWL; gI; gCV; gO2] ->
               w u = v u) (S M) w12 E12I).
    - split; [| split].
      + rewrite seq_nil, F12, F11, F10, HW9 by sd. reflexivity.
      + rewrite F12, F11, F10, F9, HR8 by sd. reflexivity.
      + intros u Hu. rewrite F12, F11, F10, F9, F8, F7, F6, F5, F4 by sd. reflexivity.
    - intros j w w13 Hj [HW [HR F]] HIw HI13 F13.
      eapply runs_conseq; [apply (cellp_spec cs (map (cellL cs) (seq (S j) (S M - S j))) w13) |].
      + rewrite F13 by sd. exact HR.
      + rewrite F13 by sd. exact HW.
      + intros w14 [HW14 F14]. split; [split; [| split] |].
        * rewrite HW14, HI13, (seq_split j (S M) Hj). reflexivity.
        * rewrite F14, F13 by sd. exact HR.
        * intros u Hu. rewrite F14, F13, F by sd. reflexivity.
        * rewrite F14 by sd. exact HI13. }
  intros w13 [[HW13 [_ F13]] _]. rewrite Nat.sub_0_r in HW13.
  apply runs_seq. eapply runs_conseq; [apply clr_spec' |]. intros w14 [H314 F14].
  apply runs_seq. eapply runs_conseq; [apply clr_spec' |]. intros w15 [H415 F15].
  apply runs_seq. eapply runs_conseq;
    [apply (unconsp_spec gWL 3 gZs w15 (cellL cs 0) (lcode (map (cellL cs) (seq 1 M)))); [nd_lia |] |].
  { rewrite F15, F14, HW13 by sd. reflexivity. }
  intros w16 [H316 [HW16 [_ F16]]].
  eapply runs_conseq; [apply (mov_spec' gWL 4); lia |]. intros w17 [_ [H417 F17]].
  split; [| split].
  - rewrite F17, H316 by sd. reflexivity.
  - rewrite H417, HW16, F16, H415 by sd. reflexivity.
  - intros u Hu. rewrite F17, F16, F15, F14, F13 by sd. reflexivity.
Qed.

(** * Running a table through [U] *)

(** [U] started on a table and an input the table halts on finishes, and
    holds the halting tape's head in register 3 and the code of its right
    part in register 4. *)
Lemma U_runs : forall M wl t, tm_computes (ftm_delta M) wl t ->
  runs U (uinit M wl) (fun w => w rH = tape_head t /\ w rR = lcode (tape_right t)).
Proof.
  intros M wl t Ht. apply tm_computes_halts_in in Ht. destruct Ht as [n [c [Hh Ht]]].
  destruct (U_start M wl) as [w1 [Hx1 [He1 HGO1]]].
  destruct (Uloop_halts M n _ c Hh w1 He1 HGO1) as [w2 [Hx2 He2]].
  exists w2. split.
  - unfold U. inversion Hx1; subst. econstructor; [eassumption | econstructor; eassumption].
  - destruct He2 as [_ [_ [_ [HH HR]]]]. rewrite <- Ht. split; assumption.
Qed.

(** [U]'s registers other than the table (0) and the tape it starts on
    (3 and 4). *)
Definition ulist : list nat := [1; 2; 5; 6; 7; 8; 9; 10; 11; 12; 13; 14; 15; 16; 17; 18; 19].

(** Run the table whose code is [code] on the tape held in registers 3 and
    4. *)
Definition urun (code : nat) : stmt := Seq (clrs ulist) (Seq (setc 0 code) U).

Lemma urun_spec : forall M wl t v, v 3 = hd 0 wl -> v 4 = lcode (tl wl) ->
  tm_computes (ftm_delta M) wl t ->
  runs (urun (tcode M)) v (fun w => w 3 = tape_head t /\ w 4 = lcode (tape_right t) /\
                                    forall z, 20 <= z -> w z = v z).
Proof.
  intros M wl t v H3 H4 Ht. unfold urun.
  apply runs_seq. eapply runs_conseq; [apply clrs_spec |]. intros w1 [Z1 F1].
  apply runs_seq. eapply runs_conseq; [apply setc_spec |]. intros w2 [H02 F2].
  destruct (U_runs M wl t Ht) as [w0 [Hx0 [H30 H40]]].
  assert (Hag : forall z, z < UK -> w2 z = uinit M wl z).
  { intros z Hz. unfold UK in Hz. unfold uinit.
    destruct (Nat.eqb_spec z 0) as [-> | N0]; [exact H02 |].
    rewrite F2 by exact N0.
    destruct (Nat.eqb_spec z 3) as [-> | N3]; [rewrite F1 by (unfold ulist; sd); exact H3 |].
    destruct (Nat.eqb_spec z 4) as [-> | N4]; [rewrite F1 by (unfold ulist; sd); exact H4 |].
    apply Z1. unfold ulist. cbn [In]. lia. }
  destruct (exec_agree U _ _ Hx0 UK U_regs w2 Hag) as [u' [Hxu [Au Bu]]].
  exists u'. split; [exact Hxu |]. split; [| split].
  - rewrite Au by (unfold UK; lia). exact H30.
  - rewrite Au by (unfold UK; lia). exact H40.
  - intros z Hz. rewrite Bu by (unfold UK; lia). rewrite F2 by lia. apply F1.
    unfold ulist. cbn [In]. lia.
Qed.

(** After a halt: keep the tape, and note its counter 0 at the head of the
    list in [gACC]. *)
Definition note : stmt :=
  Seq (clr gTH) (Seq (mov 3 gTH) (Seq (clr gTR) (Seq (mov 4 gTR)
  (Seq (setc gKK 1) (Seq lead_at (consp gV gACC gZs gS gU)))))).

Lemma note_spec : forall t acc v, v 3 = tape_head t -> v 4 = lcode (tape_right t) ->
  v gACC = lcode acc ->
  runs note v (fun w => w gTH = tape_head t /\ w gTR = lcode (tape_right t) /\
    w gACC = lcode (tread 0 t :: acc) /\
    forall u, ~ In u [gTH; gTR; gKK; gACC; 3; 4; gV; gT; gZs; gS; gU; gLL; gEE; gOO; gE1; gBX; gBC;
                      gBQ; gBR] -> w u = v u).
Proof.
  intros t acc v H3 H4 HA. unfold note.
  apply runs_seq. eapply runs_conseq; [apply clr_spec' |]. intros w1 [HH1 F1].
  apply runs_seq. eapply runs_conseq; [apply (mov_spec' 3 gTH); lia |]. intros w2 [_ [HH2 F2]].
  apply runs_seq. eapply runs_conseq; [apply clr_spec' |]. intros w3 [HR3 F3].
  apply runs_seq. eapply runs_conseq; [apply (mov_spec' 4 gTR); lia |]. intros w4 [_ [HR4 F4]].
  apply runs_seq. eapply runs_conseq; [apply setc_spec |]. intros w5 [HK5 F5].
  assert (E5H : w5 gTH = tape_head t).
  { rewrite F5, F4, F3, HH2, HH1, (F1 3) by sd. simpl. exact H3. }
  assert (E5R : w5 gTR = lcode (tape_right t)).
  { rewrite F5, HR4, HR3, (F3 4), (F2 4), (F1 4) by sd. simpl. exact H4. }
  apply runs_seq. eapply runs_conseq; [apply (lead_at_spec w5 0 t HK5 E5H E5R) |].
  intros w6 [HV6 F6].
  eapply runs_conseq; [apply (consp_spec gV gACC gZs gS gU); nd_lia |].
  intros w7 [HA7 [_ [_ [_ [_ F7]]]]]. split; [| split; [| split]].
  - rewrite F7, F6 by sd. exact E5H.
  - rewrite F7, F6 by sd. exact E5R.
  - rewrite HA7, HV6, F6, F5, F4, F3, F2, F1, HA by sd. reflexivity.
  - intros u Hu. rewrite F7, F6, F5, F4, F3, F2, F1 by sd. reflexivity.
Qed.

(** * The program for a clerk given by any tables *)

(** One press: take the next button, write the counters the press starts
    from, spell them on a tape, run the press table on it through [U],
    and note the answer. *)
Definition cbody (C : clerk) : stmt :=
  Seq (unconsp gBL gBB gZs) (Seq (pcnts (c_width C))
  (Seq winp (Seq (urun (tcode (c_press C))) note))).

(** Keep the input and the presses; spell the opening tape, run the
    opening table through [U] and note the answer; then press after press
    as above; give back the notes in order. *)
Definition clerk_prog (C : clerk) : stmt :=
  Seq (clr gX) (Seq (mov 0 gX) (Seq (clr gBL) (Seq (mov 1 gBL) (Seq (clr gACC)
  (Seq (ocnts (c_width C)) (Seq winp (Seq (urun (tcode (c_open C))) (Seq note
  (Seq (While gBL (cbody C)) (Seq (clr 0) (revp gACC 0 gH gZs gS gU))))))))))).

Lemma session_cons_inv : forall C t b bs ans, session C t (b :: bs) ans ->
  exists t' ans', tm_computes (ftm_delta (c_press C)) (press_tape (c_width C) b t) t' /\
    session C t' bs ans' /\ ans = tread 0 t' :: ans'.
Proof. intros C t b bs ans H. inversion H; subst. eauto. Qed.

(** From a clerk given by any two finite tables and any width that serves
    the box, the fixed W program [clerk_prog C], built from the clerk's
    tables and width, computes every finite dialogue. *)
Theorem table_clerk_gives_dialogue_program : forall (I B : Type) (cIn : I -> nat) (cB : B -> nat)
  (answer : I -> list B -> nat) (C : clerk),
  serves I B cIn cB answer C -> computes_dialogues I B cIn cB answer (clerk_prog C).
Proof.
  intros I B cIn cB answer C Hserve x bs v Hv0 Hv1.
  destruct (Hserve x bs) as [[t0 [ans0 [Ht0 Hs0]]] Hall].
  set (K := c_width C). unfold clerk_prog.
  apply runs_seq. eapply runs_conseq; [apply clr_spec' |]. intros w1 [HX1 F1].
  apply runs_seq. eapply runs_conseq; [apply (mov_spec' 0 gX); lia |]. intros w2 [_ [HX2 F2]].
  apply runs_seq. eapply runs_conseq; [apply clr_spec' |]. intros w3 [HL3 F3].
  apply runs_seq. eapply runs_conseq; [apply (mov_spec' 1 gBL); lia |]. intros w4 [_ [HL4 F4]].
  apply runs_seq. eapply runs_conseq; [apply clr_spec' |]. intros w5 [HA5 F5].
  assert (E5X : w5 gX = cIn x) by (rewrite F5, F4, F3, HX2, HX1, (F1 0) by sd; lia).
  assert (E5L : w5 gBL = lcode (map cB bs))
    by (rewrite F5, HL4, HL3, (F3 1), (F2 1), (F1 1) by sd; lia).
  apply runs_seq. eapply runs_conseq; [apply (ocnts_spec K (cIn x) w5 E5X) |]. intros w6 [HC6 F6].
  apply runs_seq. eapply runs_conseq; [apply (winp_spec _ w6 HC6) |]. intros w7 [H37 [H47 F7]].
  rewrite <- win_winL in H37, H47.
  apply runs_seq. eapply runs_conseq;
    [apply (urun_spec (c_open C) (open_tape K (cIn x)) t0 w7 H37 H47 Ht0) |].
  intros w8 [H38 [H48 F8]].
  apply runs_seq. eapply runs_conseq; [apply (note_spec t0 [] w8 H38 H48) |].
  { rewrite F8 by lia. rewrite F7, F6 by sd. exact HA5. }
  intros w9 [HH9 [HR9 [HA9 F9]]].
  apply runs_seq. eapply runs_conseq.
  - apply (runs_while gBL (cbody C) (fun w => exists rest rec t,
        w gBL = lcode (map cB rest) /\ w gACC = lcode (rev rec) /\
        w gTH = tape_head t /\ w gTR = lcode (tape_right t) /\
        (exists ans, session C t (map cB rest) ans) /\
        (forall ans, session C t (map cB rest) ans -> rec ++ ans = dialogue I B answer x bs))
      (fun w => w gBL) (fun w => w gACC = lcode (rev (dialogue I B answer x bs)))).
    + intros w [rest [rec [t [HL [HA [HH [HR [[ans Hs] Hall']]]]]]]] Hnz.
      destruct rest as [| b rest]; [simpl in HL; contradiction |].
      simpl in Hs. destruct (session_cons_inv _ _ _ _ _ Hs) as [t' [ans' [Ht' [Hs' ->]]]].
      unfold cbody.
      apply runs_seq. eapply runs_conseq;
        [apply (unconsp_spec gBL gBB gZs w (cB b) (lcode (map cB rest))); [nd_lia | exact HL] |].
      intros w1' [HB1 [HL1 [_ F1']]].
      apply runs_seq. eapply runs_conseq; [apply (pcnts_spec K (cB b) t w1') |].
      { rewrite F1' by sd. exact HH. }
      { rewrite F1' by sd. exact HR. }
      { exact HB1. }
      intros w2' [HC2 F2'].
      apply runs_seq. eapply runs_conseq; [apply (winp_spec _ w2' HC2) |].
      intros w3' [H33 [H43 F3']].
      rewrite <- win_winL in H33, H43.
      apply runs_seq. eapply runs_conseq;
        [apply (urun_spec (c_press C) (press_tape K (cB b) t) t' w3' H33 H43 Ht') |].
      intros w4' [H34 [H44 F4']].
      eapply runs_conseq; [apply (note_spec t' (rev rec) w4' H34 H44) |].
      { rewrite F4' by lia. rewrite F3', F2', F1' by sd. exact HA. }
      intros w5' [HH5 [HR5 [HA5' F5']]].
      assert (E5L' : w5' gBL = lcode (map cB rest)).
      { rewrite F5' by sd. rewrite F4' by lia. rewrite F3', F2' by sd. exact HL1. }
      split.
      * exists rest, (rec ++ [tread 0 t']), t'. split; [exact E5L' |]. split.
        { rewrite HA5', rev_app_distr. reflexivity. }
        split; [exact HH5 |]. split; [exact HR5 |]. split; [exists ans'; exact Hs' |].
        intros ans'' Hs''. rewrite <- app_assoc. simpl. apply Hall'. simpl.
        apply (sess_press C t (cB b) (map cB rest) t' ans'' Ht' Hs'').
      * rewrite E5L', HL. simpl. pose proof (pr_ge_r (cB b) (lcode (map cB rest))). lia.
    + intros w [rest [rec [t [HL [HA [_ [_ [_ Hall']]]]]]]] Hz. rewrite Hz in HL. symmetry in HL.
      apply lcode_zero, map_eq_nil in HL. subst rest.
      pose proof (Hall' [] (sess_done C t)) as Hd. rewrite app_nil_r in Hd. rewrite HA, Hd.
      reflexivity.
    + exists bs, [tread 0 t0], t0. split.
      { rewrite F9 by sd. rewrite F8 by lia. rewrite F7, F6 by sd. exact E5L. }
      split; [exact HA9 |]. split; [exact HH9 |]. split; [exact HR9 |].
      split; [exists ans0; exact Hs0 |].
      intros ans Hs. simpl. apply Hall; [exact Ht0 | exact Hs].
  - intros w6' HA6.
    apply runs_seq. eapply runs_conseq; [apply clr_spec' |]. intros w7' [H07 F7'].
    eapply runs_conseq;
      [apply (revp_spec gACC 0 gH gZs gS gU w7' (rev (dialogue I B answer x bs)) []);
       [nd_lia | rewrite F7' by sd; exact HA6 | exact H07] |].
    intros w8' [H08 _]. rewrite H08, rev_involutive, app_nil_r. reflexivity.
Qed.

(** * Exactly when, for every clerk *)

(** Some tape clerk, given by any two finite tables and any width, serves
    the box exactly when one W program computes every finite dialogue. *)
Theorem tape_clerk_iff_dialogue_program : forall (I B : Type) (cIn : I -> nat) (cB : B -> nat)
  (answer : I -> list B -> nat),
  (exists C, serves I B cIn cB answer C) <-> (exists D, computes_dialogues I B cIn cB answer D).
Proof.
  intros I B cIn cB answer. split.
  - intros [C HC]. exists (clerk_prog C).
    apply (table_clerk_gives_dialogue_program I B cIn cB answer C HC).
  - intros [D HD]. exists (wclerk (jopen D) (jpress D) (JK D)).
    apply (dialogue_program_gives_clerk I B cIn cB answer D HD).
Qed.

(** * An effective Thiele machine *)

(** For an effective Thiele machine, a clerk with any tables serves its
    box of running prices and readings, and every clerk that does, however
    its tables are written, gives one W program that computes every
    finite dialogue of the machine. *)
Theorem effective_machine_any_clerk : forall (Aty : Type) (Pre : BPre Aty) (Sys : AxSys Aty Pre)
  (Eff : effective Aty Pre Sys),
  ((exists C : clerk, serves (ax_state Aty Pre Sys) (ax_instr Aty Pre Sys) (cs Aty Pre Sys Eff) (ci Aty Pre Sys Eff)
               (answer_eff Aty Pre Sys Eff) C) /\
  (forall C, serves (ax_state Aty Pre Sys) (ax_instr Aty Pre Sys) (cs Aty Pre Sys Eff) (ci Aty Pre Sys Eff)
               (answer_eff Aty Pre Sys Eff) C ->
     computes_dialogues (ax_state Aty Pre Sys) (ax_instr Aty Pre Sys) (cs Aty Pre Sys Eff) (ci Aty Pre Sys Eff)
       (answer_eff Aty Pre Sys Eff) (clerk_prog C)))%type.
Proof.
  intros Aty Pre Sys Eff. split.
  - exists (wclerk (dopen Aty Pre Sys Eff) (dpress Aty Pre Sys Eff) (DK Aty Pre Sys Eff)).
    apply effective_dialogue_clerk.
  - intros C HC. apply (table_clerk_gives_dialogue_program _ _ _ _ _ C HC).
Qed.
