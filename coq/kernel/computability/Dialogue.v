(** Dialogue: a tape clerk that answers press by press.

    A box is pressed one button at a time and read after every press.  The
    inputs and the buttons are named by numbers, and the box's answer after
    a list of presses is a number ([answer x bs]: the input [x], the presses
    [bs] so far).  The finite dialogue of a list of presses is the list of
    answers after each of its prefixes, the empty prefix first
    ([dialogue x bs = map (answer x) (inits bs)]).

    A tape clerk is two finite Turing tables and a width [K]: an opening
    table, started on a tape holding the input in counter 0, and a press
    table.  Between presses the clerk keeps its tape.  A press writes the
    button's number into counter 1 of the counters [0 .. K-1] that the last
    halting tape spells, and runs the press table from there; the clerk's
    answer is counter 0 of the tape it halts on.  The clerk serves the box
    when, for every input and every list of presses, the opening and every
    press halt, and the answers read after the opening and after each press
    are the box's dialogue.

    Results (closed):
      wserves_serves       a clerk whose tables are compiled W programs
                           serves the box exactly when its programs do.
      effective_dialogue_clerk
                           for a Thiele machine whose step, price and
                           reading are computed by W programs, one clerk
                           keeps the state's number on its tape and reports
                           after every press the running total price and
                           the reading, paired, for every start and every
                           list of moves.
      effective_dialogue_run, effective_dialogue_each_press
                           one finite Turing table, given a start state and
                           a list of moves, halts with the list of those
                           pairs after every prefix of the list.
      clerk_gives_dialogue_program
                           from a clerk given by W programs, one W program
                           computes every finite dialogue.
      dialogue_program_gives_clerk
                           from one W program computing every finite
                           dialogue, a clerk that keeps the input and the
                           presses so far and reruns the program serves
                           the box.
      wclerk_iff_dialogue_program
                           a clerk given by W programs serves the box
                           exactly when one W program computes every finite
                           dialogue.  TableClerk.v proves the same for a
                           clerk given by any tables
                           (tape_clerk_iff_dialogue_program). *)

From Coq Require Import List Arith.PeanoNat Lia.
Import ListNotations.
From Kernel Require Import AxCore AxThiele ProperSubsumption ShadowTuring TuringComplete
  WLang WLib WTuring UInterp Universal Converse.
Import ProperSubsumption.

(** * Prefixes of a list *)

Fixpoint inits {B : Type} (l : list B) : list (list B) :=
  match l with [] => [[]] | b :: r => [] :: map (cons b) (inits r) end.

Lemma inits_app_one : forall (B : Type) (l : list B) b, inits (l ++ [b]) = inits l ++ [l ++ [b]].
Proof.
  intros B l b. induction l as [| a l IH]; [reflexivity |].
  simpl. rewrite IH, map_app. reflexivity.
Qed.

Lemma inits_length : forall (B : Type) (l : list B), length (inits l) = S (length l).
Proof. intros B l. induction l as [| a l IH]; simpl; [reflexivity | rewrite map_length, IH; reflexivity]. Qed.

Lemma nth_inits : forall (B : Type) (l : list B) k, k <= length l -> nth k (inits l) [] = firstn k l.
Proof.
  intros B l. induction l as [| a l IH]; intros k Hk.
  - destruct k; [reflexivity | simpl in Hk; lia].
  - destruct k as [| k]; [reflexivity |]. simpl in Hk |- *.
    rewrite (nth_indep _ [] [a]) by (rewrite map_length, inits_length; lia).
    rewrite (map_nth (cons a) (inits l) [] k), IH by lia. reflexivity.
Qed.

Lemma map_inits : forall (B : Type) (f : list B -> nat) l,
  map f (inits l) = f [] :: map f (tl (inits l)).
Proof. intros B f [| b l]; reflexivity. Qed.

Lemma map_inits_cons : forall (B : Type) (f : list B -> nat) b l,
  map f (map (cons b) (inits l)) = f [b] :: map (fun q => f (b :: q)) (tl (inits l)).
Proof. intros B f b [| c l]; simpl; [reflexivity | rewrite map_map; reflexivity]. Qed.

Lemma map_inits_snoc : forall (B : Type) (f : list B -> nat) l,
  exists L, map f (inits l) = L ++ [f l].
Proof.
  intros B f l. destruct l as [| b l] using rev_ind; [exists []; reflexivity |].
  rewrite inits_app_one, map_app. eexists. reflexivity.
Qed.

(** * Programs on stores that agree below their register bound *)

Lemma exec_agree : forall P v v', exec P v v' -> forall K, wvars K P -> forall u,
  (forall z, z < K -> u z = v z) ->
  exists u', exec P u u' /\ (forall z, z < K -> u' z = v' z) /\ (forall z, K <= z -> u' z = u z).
Proof.
  intros P v v' Hx. induction Hx as
    [v | x v | x v | a b v v1 v2 Ha IHa Hb IHb | x a b v v' Hz Ha IHa | x a b v v' Hz Hb IHb
    | x s v Hz | x s v v1 v2 Hz Hs IHs Hl IHl]; intros K Hw u Hu; simpl in Hw.
  - exists u. split; [constructor |]. split; [exact Hu | reflexivity].
  - exists (upd u x (S (u x))). split; [constructor |]. split.
    + intros z Hz. unfold upd. destruct (Nat.eqb_spec z x) as [-> | Hne]; [rewrite Hu by lia |
        apply Hu]; auto.
    + intros z Hz. apply upd_neq. lia.
  - exists (upd u x (pred (u x))). split; [constructor |]. split.
    + intros z Hz. unfold upd. destruct (Nat.eqb_spec z x) as [-> | Hne]; [rewrite Hu by lia |
        apply Hu]; auto.
    + intros z Hz. apply upd_neq. lia.
  - destruct Hw as [Hwa Hwb].
    destruct (IHa K Hwa u Hu) as [u1 [E1 [A1 B1]]].
    destruct (IHb K Hwb u1 A1) as [u2 [E2 [A2 B2]]].
    exists u2. split; [econstructor; eassumption |]. split; [exact A2 |].
    intros z Hz. rewrite B2, B1 by exact Hz. reflexivity.
  - destruct Hw as [Hwx [Hwa _]].
    destruct (IHa K Hwa u Hu) as [u1 [E1 [A1 B1]]].
    exists u1. split; [apply E_IfZ_zero; [rewrite Hu by exact Hwx; exact Hz | exact E1] |].
    split; assumption.
  - destruct Hw as [Hwx [_ Hwb]].
    destruct (IHb K Hwb u Hu) as [u1 [E1 [A1 B1]]].
    exists u1. split; [apply E_IfZ_pos; [rewrite Hu by exact Hwx; exact Hz | exact E1] |].
    split; assumption.
  - destruct Hw as [Hwx _]. exists u.
    split; [apply E_While_done; rewrite Hu by exact Hwx; exact Hz |]. split; [exact Hu | reflexivity].
  - destruct Hw as [Hwx Hws].
    destruct (IHs K Hws u Hu) as [u1 [E1 [A1 B1]]].
    destruct (IHl K (conj Hwx Hws) u1 A1) as [u2 [E2 [A2 B2]]].
    exists u2. split; [eapply E_While_loop; [rewrite Hu by exact Hwx; exact Hz | exact E1 | exact E2] |].
    split; [exact A2 |]. intros z Hk. rewrite B2, B1 by exact Hk. reflexivity.
Qed.

Lemma win_ext : forall K u v, (forall z, z < K -> u z = v z) -> win K u = win K v.
Proof.
  intros K u v H. unfold win.
  assert (Hb : bnd K u = bnd K v).
  { unfold bnd. f_equal. apply map_ext_in. intros z Hz. apply in_seq in Hz. apply H. lia. }
  rewrite Hb. apply map_ext. intro i. unfold cellv, cbits. do 2 f_equal.
  apply map_ext_in. intros z Hz. apply in_seq in Hz. rewrite H by lia. reflexivity.
Qed.

(** * Tape clerks *)

Record clerk : Type := { c_open : ftm; c_press : ftm; c_width : nat }.

(** The store holding the input in register 0 and nothing else. *)
Definition ostore (x : nat) : store := fun z => if Nat.eqb z 0 then x else 0.

(** The tape the opening table starts on. *)
Definition open_tape (K x : nat) : list Symbol := win K (ostore x).

(** The tape a press starts on: the counters the last halting tape spells,
    with the button's number in counter 1. *)
Definition press_tape (K b : nat) (t : Tape) : list Symbol :=
  win K (fun z => if Nat.eqb z 1 then b else tread z t).

(** [session C t bs ans]: from the halting tape [t], the presses [bs] each
    halt, and [ans] lists counter 0 of each halting tape. *)
Inductive session (C : clerk) : Tape -> list nat -> list nat -> Prop :=
| sess_done : forall t, session C t [] []
| sess_press : forall t b bs t' ans,
    tm_computes (ftm_delta (c_press C)) (press_tape (c_width C) b t) t' ->
    session C t' bs ans -> session C t (b :: bs) (tread 0 t' :: ans).

(** The same on stores, for a press program. *)
Inductive wsession (Pp : stmt) : store -> list nat -> list nat -> Prop :=
| ws_done : forall v, wsession Pp v [] []
| ws_press : forall v b bs v' ans, exec Pp (upd v 1 b) v' -> wsession Pp v' bs ans ->
    wsession Pp v (b :: bs) (v' 0 :: ans).

Lemma wsession_det : forall Pp v bs a1, wsession Pp v bs a1 ->
  forall a2, wsession Pp v bs a2 -> a1 = a2.
Proof.
  intros Pp v bs a1 H. induction H as [v | v b bs v' ans Hx Hs IH]; intros a2 H2;
    inversion H2; subst; [reflexivity |].
  match goal with Hx2 : exec Pp (upd v 1 b) ?w |- _ =>
    pose proof (exec_deterministic _ _ _ _ Hx Hx2) as <- end.
  f_equal. apply IH. assumption.
Qed.

Lemma wsession_agree : forall Pp K, 0 < K -> wvars K Pp ->
  forall v bs ans, wsession Pp v bs ans ->
  forall u, (forall z, z < K -> u z = v z) -> wsession Pp u bs ans.
Proof.
  intros Pp K HK HPp v bs ans H. induction H as [v | v b bs v' ans Hx Hs IH]; intros u Hu;
    [constructor |].
  assert (Hu1 : forall z, z < K -> upd u 1 b z = upd v 1 b z).
  { intros z Hz. unfold upd. destruct (Nat.eqb z 1); [reflexivity | apply Hu; exact Hz]. }
  destruct (exec_agree Pp _ _ Hx K HPp _ Hu1) as [u' [Hxu [Hu' _]]].
  rewrite <- (Hu' 0 HK). apply ws_press; [exact Hxu |]. apply IH. exact Hu'.
Qed.

(** A clerk compiled from an opening program and a press program. *)
Definition wclerk (Po Pp : stmt) (K : nat) : clerk :=
  {| c_open := wtm Po K; c_press := wtm Pp K; c_width := K |}.

Section Lift.

Variables (Po Pp : stmt) (K : nat).
Hypothesis HK : 0 < K.
Hypothesis HPo : wvars K Po.
Hypothesis HPp : wvars K Pp.

Lemma lift_session : forall v bs ans, wsession Pp v bs ans ->
  forall t, (forall z, z < K -> tread z t = v z) -> session (wclerk Po Pp K) t bs ans.
Proof.
  intros v bs ans H. induction H as [v | v b bs v' ans Hx Hs IH]; intros t Ht; [constructor |].
  set (u := fun z => if Nat.eqb z 1 then b else tread z t).
  assert (Hu : forall z, z < K -> u z = upd v 1 b z).
  { intros z Hz. unfold u, upd. destruct (Nat.eqb z 1); [reflexivity | apply Ht; exact Hz]. }
  destruct (exec_agree Pp _ _ Hx K HPp u Hu) as [u' [Hxu [Hu' _]]].
  destruct (proj1 (w_to_turing Pp K HK HPp u) u' Hxu) as [t' [Ht' Hr]].
  replace (v' 0) with (tread 0 t') by (rewrite (Hr 0 HK); apply Hu'; exact HK).
  apply (sess_press (wclerk Po Pp K) t b bs t' ans); [exact Ht' |].
  apply IH. intros z Hz. rewrite (Hr z Hz). apply Hu'. exact Hz.
Qed.

Lemma back_session : forall t bs ans, session (wclerk Po Pp K) t bs ans ->
  forall v, (forall z, z < K -> tread z t = v z) -> wsession Pp v bs ans.
Proof.
  intros t bs ans H. induction H as [t | t b bs t' ans Ht' Hs IH]; intros v Hv; [constructor |].
  set (u := fun z => if Nat.eqb z 1 then b else tread z t).
  assert (Hu : forall z, z < K -> upd v 1 b z = u z).
  { intros z Hz. unfold u, upd. destruct (Nat.eqb z 1); [reflexivity | symmetry; apply Hv; exact Hz]. }
  destruct (proj2 (w_to_turing Pp K HK HPp u) t' Ht') as [u' [Hxu Hr]].
  destruct (exec_agree Pp _ _ Hxu K HPp (upd v 1 b) Hu) as [v' [Hxv [Hv' _]]].
  replace (tread 0 t') with (v' 0) by (rewrite (Hr 0 HK); apply Hv'; exact HK).
  apply ws_press; [exact Hxv |]. apply IH. intros z Hz. rewrite (Hr z Hz). symmetry. apply Hv'. exact Hz.
Qed.

End Lift.

(** * Serving a box *)

Section Box.

Variables I B : Type.
Variable cIn : I -> nat.
Variable cB : B -> nat.
Variable answer : I -> list B -> nat.

Definition dialogue (x : I) (bs : list B) : list nat := map (answer x) (inits bs).

Definition serves (C : clerk) : Prop :=
  forall x bs,
    (exists t0 ans, tm_computes (ftm_delta (c_open C)) (open_tape (c_width C) (cIn x)) t0 /\
                    session C t0 (map cB bs) ans) /\
    (forall t0 ans, tm_computes (ftm_delta (c_open C)) (open_tape (c_width C) (cIn x)) t0 ->
                    session C t0 (map cB bs) ans -> tread 0 t0 :: ans = dialogue x bs).

Definition wserves (Po Pp : stmt) : Prop :=
  forall x bs,
    (exists v0 ans, exec Po (ostore (cIn x)) v0 /\ wsession Pp v0 (map cB bs) ans) /\
    (forall v0 ans, exec Po (ostore (cIn x)) v0 -> wsession Pp v0 (map cB bs) ans ->
                    v0 0 :: ans = dialogue x bs).

(** One program computes every finite dialogue: from the input's number in
    register 0 and the presses' list code in register 1, it halts with the
    dialogue's list code in register 0. *)
Definition computes_dialogues (D : stmt) : Prop :=
  forall x bs v, v 0 = cIn x -> v 1 = lcode (map cB bs) ->
    runs D v (fun v' => v' 0 = lcode (dialogue x bs)).

Theorem wserves_serves : forall Po Pp K, 0 < K -> wvars K Po -> wvars K Pp ->
  (wserves Po Pp <-> serves (wclerk Po Pp K)).
Proof.
  intros Po Pp K HK HPo HPp. split.
  - intros H x bs. destruct (H x bs) as [[v0 [ans [Hx0 Hs]]] Hall]. split.
    + destruct (proj1 (w_to_turing Po K HK HPo (ostore (cIn x))) v0 Hx0) as [t0 [Ht0 Hr0]].
      exists t0, ans. split; [exact Ht0 |].
      apply (lift_session Po Pp K HK HPp v0); [exact Hs | exact Hr0].
    + intros t0 ans' Ht0 Hs'.
      destruct (proj2 (w_to_turing Po K HK HPo (ostore (cIn x))) t0 Ht0) as [v0' [Hx0' Hr0']].
      rewrite (Hr0' 0 HK). apply Hall; [exact Hx0' |].
      apply (back_session Po Pp K HK HPp t0); [exact Hs' | exact Hr0'].
  - intros H x bs. destruct (H x bs) as [[t0 [ans [Ht0 Hs]]] Hall]. split.
    + destruct (proj2 (w_to_turing Po K HK HPo (ostore (cIn x))) t0 Ht0) as [v0 [Hx0 Hr0]].
      exists v0, ans. split; [exact Hx0 |].
      apply (back_session Po Pp K HK HPp t0); [exact Hs | exact Hr0].
    + intros v0 ans' Hx0 Hs'.
      destruct (proj1 (w_to_turing Po K HK HPo (ostore (cIn x))) v0 Hx0) as [t0' [Ht0' Hr0']].
      rewrite <- (Hr0' 0 HK). apply Hall; [exact Ht0' |].
      apply (lift_session Po Pp K HK HPp v0); [exact Hs' | exact Hr0'].
Qed.

(** Serving by an invariant on stores: the opening establishes it with the
    first answer, and each press keeps it with the next answer. *)
Lemma wserves_by_invariant : forall Po Pp (Inv : I -> list B -> store -> Prop),
  (forall x, runs Po (ostore (cIn x)) (fun v => Inv x [] v /\ v 0 = answer x [])) ->
  (forall x pre b v, Inv x pre v ->
     runs Pp (upd v 1 (cB b)) (fun v' => Inv x (pre ++ [b]) v' /\ v' 0 = answer x (pre ++ [b]))) ->
  wserves Po Pp.
Proof.
  intros Po Pp Inv Ho Hp.
  assert (Hrun : forall x bs pre v, Inv x pre v ->
            exists ans, wsession Pp v (map cB bs) ans /\
                        ans = map (fun q => answer x (pre ++ q)) (tl (inits bs))).
  { intros x bs. induction bs as [| b bs IH]; intros pre v Hv.
    - exists []. split; [constructor | reflexivity].
    - destruct (Hp x pre b v Hv) as [v' [Hx [Hv' H0]]].
      destruct (IH (pre ++ [b]) v' Hv') as [ans [Hs Ha]].
      exists (v' 0 :: ans). split; [simpl; econstructor; eassumption |].
      simpl tl. rewrite map_inits_cons, H0, Ha. f_equal.
      apply map_ext. intro q. rewrite <- app_assoc. reflexivity. }
  intros x bs. destruct (Ho x) as [v0 [Hx0 [Hv0 H00]]].
  destruct (Hrun x bs [] v0 Hv0) as [ans [Hs Ha]]. split.
  - exists v0, ans. split; assumption.
  - intros v0' ans' Hx0' Hs'. pose proof (exec_deterministic _ _ _ _ Hx0 Hx0') as <-.
    rewrite (wsession_det _ _ _ _ Hs' _ Hs), Ha, H00. unfold dialogue.
    rewrite (map_inits _ (answer x) bs). reflexivity.
Qed.

End Box.

(** * The clerk for a Thiele machine with effective rules *)

Section EffectiveClerk.

Variable A : Type.
Variable P : BPre A.
Variable X : AxSys A P.
Variable E : effective A P X.

Local Notation NN := (N A P X E) (only parsing).
Local Notation dS := (N A P X E) (only parsing).
Local Notation dC := (N A P X E + 1) (only parsing).
Local Notation dB := (N A P X E + 2) (only parsing).
Local Notation dT := (N A P X E + 3) (only parsing).
Local Notation dA := (N A P X E + 4) (only parsing).
Local Notation dP := (N A P X E + 5) (only parsing).
Local Notation dU := (N A P X E + 6) (only parsing).

(** The clerk's width. *)
Definition DK : nat := N A P X E + 7.

(** What the box shows after the moves [ms] from [s]: the running total
    price paired with the reading. *)
Definition answer_eff (s : ax_state A P X) (ms : list (ax_instr A P X)) : nat :=
  pr (ax_total ms) (ca A P X E (ax_rec A P X (ax_run ms s))).

(** Report: the reading of the kept state, paired with the bill. *)
Definition report : stmt :=
  Seq (clr 0) (Seq (cpy dS 0 dT) (Seq (pread A P X E) (Seq (clr dA) (Seq (mov 0 dA)
  (Seq (clr dP) (Seq (cpy dC dP dT) (pairp dP dA 0 dU dT))))))).

(** Opening: keep the start's number and an empty bill, then report. *)
Definition dopen : stmt := Seq (clr dS) (Seq (mov 0 dS) (Seq (clr dC) report)).

(** A press: add the move's price to the bill, step the kept state, report. *)
Definition dpress : stmt :=
  Seq (clr dB) (Seq (mov 1 dB)
  (Seq (clr 0) (Seq (cpy dB 0 dT) (Seq (pcost A P X E) (Seq (mov 0 dC)
  (Seq (clr 0) (Seq (cpy dS 0 dT) (Seq (clr 1) (Seq (mov dB 1) (Seq (pstep A P X E)
  (Seq (clr dS) (Seq (mov 0 dS) report)))))))))))).

Lemma report_spec : forall st c v, v dS = cs A P X E st -> v dC = c ->
  runs report v (fun v' => v' dS = cs A P X E st /\ v' dC = c /\
                           v' 0 = pr c (ca A P X E (ax_rec A P X st))).
Proof.
  intros st c v HS HC. pose proof (N3 A P X E) as H3. unfold report.
  apply runs_seq. eapply runs_conseq; [apply clr_spec' |]. intros w1 [H01 F1].
  apply runs_seq. eapply runs_conseq; [apply (cpy_spec' dS 0 dT); lia |].
  intros w2 [HS2 [H02 [_ F2]]].
  apply runs_seq. eapply runs_conseq.
  { apply (runs_frame (pread A P X E) w2 (fun v' => v' 0 = ca A P X E (ax_rec A P X st)) NN
             (wvars_N A P X E (pread A P X E) ltac:(simpl; auto))).
    apply (pread_ok A P X E st). rewrite H02, H01, Nat.add_0_l. frl. exact HS. }
  intros w3 [H03 F3].
  apply runs_seq. eapply runs_conseq; [apply clr_spec' |]. intros w4 [HA4 F4].
  apply runs_seq. eapply runs_conseq; [apply (mov_spec' 0 dA); lia |]. intros w5 [_ [HA5 F5]].
  apply runs_seq. eapply runs_conseq; [apply clr_spec' |]. intros w6 [HP6 F6].
  apply runs_seq. eapply runs_conseq; [apply (cpy_spec' dC dP dT); lia |].
  intros w7 [HC7 [HP7 [_ F7]]].
  eapply runs_conseq; [apply pairp_spec; nd_lia |]. intros w8 [H08 [_ [_ [_ [_ F8]]]]].
  split; [| split].
  - frl. exact HS.
  - frl. exact HC.
  - rewrite H08, HP7, HP6, Nat.add_0_l. frl. rewrite HA5, HA4, Nat.add_0_l. frl. rewrite H03, HC. reflexivity.
Qed.

Definition dinv (s : ax_state A P X) (pre : list (ax_instr A P X)) (v : store) : Prop :=
  v dS = cs A P X E (ax_run pre s) /\ v dC = ax_total pre.

Lemma dopen_spec : forall s,
  runs dopen (ostore (cs A P X E s)) (fun v => dinv s [] v /\ v 0 = answer_eff s []).
Proof.
  intros s. pose proof (N3 A P X E) as H3. unfold dopen.
  apply runs_seq. eapply runs_conseq; [apply clr_spec' |]. intros w1 [HS1 F1].
  apply runs_seq. eapply runs_conseq; [apply (mov_spec' 0 dS); lia |]. intros w2 [_ [HS2 F2]].
  apply runs_seq. eapply runs_conseq; [apply clr_spec' |]. intros w3 [HC3 F3].
  eapply runs_conseq; [apply (report_spec s 0) |].
  - frl. rewrite HS2, HS1, Nat.add_0_l. frl. reflexivity.
  - exact HC3.
  - intros w4 [HS4 [HC4 H04]]. split; [split |]; [exact HS4 | exact HC4 | exact H04].
Qed.

Lemma dpress_spec : forall s pre i v, dinv s pre v ->
  runs dpress (upd v 1 (ci A P X E i))
    (fun v' => dinv s (pre ++ [i]) v' /\ v' 0 = answer_eff s (pre ++ [i])).
Proof.
  intros s pre i v [HS HC]. pose proof (N3 A P X E) as H3. unfold dpress.
  apply runs_seq. eapply runs_conseq; [apply clr_spec' |]. intros w1 [HB1 F1].
  apply runs_seq. eapply runs_conseq; [apply (mov_spec' 1 dB); lia |]. intros w2 [_ [HB2 F2]].
  apply runs_seq. eapply runs_conseq; [apply clr_spec' |]. intros w3 [H03 F3].
  apply runs_seq. eapply runs_conseq; [apply (cpy_spec' dB 0 dT); lia |].
  intros w4 [HB4 [H04 [_ F4]]].
  apply runs_seq. eapply runs_conseq.
  { apply (runs_frame (pcost A P X E) w4 (fun v' => v' 0 = ax_cost A P X i) NN
             (wvars_N A P X E (pcost A P X E) ltac:(simpl; auto))).
    apply (pcost_ok A P X E i). rewrite H04, H03, Nat.add_0_l. frl.
    rewrite HB2, HB1, Nat.add_0_l. frl. apply upd_eq. }
  intros w5 [H05 F5].
  apply runs_seq. eapply runs_conseq; [apply (mov_spec' 0 dC); lia |]. intros w6 [_ [HC6 F6]].
  apply runs_seq. eapply runs_conseq; [apply clr_spec' |]. intros w7 [H07 F7].
  apply runs_seq. eapply runs_conseq; [apply (cpy_spec' dS 0 dT); lia |].
  intros w8 [HS8 [H08 [_ F8]]].
  apply runs_seq. eapply runs_conseq; [apply clr_spec' |]. intros w9 [H19 F9].
  apply runs_seq. eapply runs_conseq; [apply (mov_spec' dB 1); lia |]. intros w10 [_ [H110 F10]].
  apply runs_seq. eapply runs_conseq.
  { apply (runs_frame (pstep A P X E) w10
             (fun v' => v' 0 = cs A P X E (ax_step A P X (ax_run pre s) i)) NN
             (wvars_N A P X E (pstep A P X E) ltac:(simpl; auto))).
    apply (pstep_ok A P X E (ax_run pre s) i).
    - frl. rewrite H08, H07, Nat.add_0_l. frl. rewrite upd_neq by lia. exact HS.
    - rewrite H110, H19, Nat.add_0_l. frl. rewrite HB2, HB1, Nat.add_0_l. frl. apply upd_eq. }
  intros w11 [H011 F11].
  apply runs_seq. eapply runs_conseq; [apply clr_spec' |]. intros w12 [HS12 F12].
  apply runs_seq. eapply runs_conseq; [apply (mov_spec' 0 dS); lia |]. intros w13 [_ [HS13 F13]].
  eapply runs_conseq; [apply (report_spec (ax_run (pre ++ [i]) s) (ax_total (pre ++ [i]))) |].
  - rewrite HS13, HS12, Nat.add_0_l. frl. rewrite H011, Converse.ax_run_app. reflexivity.
  - frl. rewrite HC6. frl. rewrite H05, ax_total_app. rewrite upd_neq by lia. rewrite HC. simpl. lia.
  - intros w14 [HS14 [HC14 H014]]. split; [split |]; [exact HS14 | exact HC14 | exact H014].
Qed.

Lemma dclerk_regs : wvars DK dopen /\ wvars DK dpress.
Proof.
  pose proof (N3 A P X E) as H3.
  pose proof (wvars_mono (pstep A P X E) NN DK ltac:(unfold DK; lia)
                (wvars_N A P X E (pstep A P X E) ltac:(simpl; auto))).
  pose proof (wvars_mono (pcost A P X E) NN DK ltac:(unfold DK; lia)
                (wvars_N A P X E (pcost A P X E) ltac:(simpl; auto))).
  pose proof (wvars_mono (pread A P X E) NN DK ltac:(unfold DK; lia)
                (wvars_N A P X E (pread A P X E) ltac:(simpl; auto))).
  unfold dopen, dpress, report, pairp, pair_loop, DK in *.
  split; repeat match goal with
  | |- _ /\ _ => split
  | |- wvars _ (Seq _ _) => cbn [wvars]
  | |- wvars _ (While _ _) => cbn [wvars]
  | |- wvars _ (Inc _) => cbn [wvars]
  | |- wvars _ (Dec _) => cbn [wvars]
  | |- wvars _ (clr _) => apply wvars_clr
  | |- wvars _ (mov _ _) => apply wvars_mov
  | |- wvars _ (cpy _ _ _) => apply wvars_cpy
  | |- _ < _ => lia
  end; try assumption.
Qed.

(** Press by press: for every start [s] and every list [ms] of moves, the
    opening and every press halt, and the counter read after the opening
    and after each press is the running total price paired with the
    reading, for every prefix of [ms] in turn. *)
Theorem effective_dialogue_clerk :
  serves (ax_state A P X) (ax_instr A P X) (cs A P X E) (ci A P X E) answer_eff
         (wclerk dopen dpress DK).
Proof.
  destruct dclerk_regs as [Ho Hp].
  apply (wserves_serves _ _ _ _ _ dopen dpress DK ltac:(unfold DK; lia) Ho Hp).
  apply (wserves_by_invariant _ _ _ _ _ dopen dpress dinv).
  - exact dopen_spec.
  - exact dpress_spec.
Qed.

End EffectiveClerk.

(** * More list macros *)

Ltac ni := cbn [In] in *; intuition lia.

(** Clear each register in a list. *)
Fixpoint clrs (l : list nat) : stmt :=
  match l with [] => Skip | r :: l' => Seq (clr r) (clrs l') end.

Lemma clrs_spec : forall l v,
  runs (clrs l) v (fun v' => (forall z, In z l -> v' z = 0) /\ (forall z, ~ In z l -> v' z = v z)).
Proof.
  induction l as [| r l IH]; intro v; simpl.
  - apply runs_skip. split; [intros z [] | reflexivity].
  - apply runs_seq. eapply runs_conseq; [apply clr_spec |]. intros w1 [H1 F1].
    eapply runs_conseq; [apply IH |]. intros w2 [Z2 F2]. split.
    + intros z [Hz | Hz]; [subst z |].
      * destruct (in_dec Nat.eq_dec r l) as [Hin | Hnin]; [apply Z2; exact Hin |].
        rewrite F2 by exact Hnin. exact H1.
      * apply Z2. exact Hz.
    + intros z Hz. rewrite F2 by tauto. apply F1. intro E. apply Hz. left. auto.
Qed.

Lemma wvars_clrs : forall M l, (forall r, In r l -> r < M) -> wvars M (clrs l).
Proof.
  intros M l. induction l as [| r l IH]; intro H; simpl; [exact Logic.I |].
  split; [apply wvars_clr; apply H; left; reflexivity | apply IH; intros; apply H; right; assumption].
Qed.

(** Move the list in [src] onto the list in [dst], reversed. *)
Definition revp (src dst h z s t : nat) : stmt :=
  While src (Seq (unconsp src h z) (consp h dst z s t)).

Lemma revp_spec : forall src dst h z s t v a b, NoDup [src; dst; h; z; s; t] ->
  v src = lcode a -> v dst = lcode b ->
  runs (revp src dst h z s t) v
    (fun v' => v' dst = lcode (rev a ++ b) /\ forall u, ~ In u [src; dst; h; z; s; t] -> v' u = v u).
Proof.
  intros src dst h z s t v a b Hnd Ha Hb. pose proof Hnd as Hnd'. nodup_neqs Hnd'.
  unfold revp.
  apply (runs_while src _ (fun w => exists a1 b1, w src = lcode a1 /\ w dst = lcode b1 /\
            rev a1 ++ b1 = rev a ++ b /\ forall u, ~ In u [src; dst; h; z; s; t] -> w u = v u)
           (fun w => w src)).
  - intros w [a1 [b1 [Hs [Hdst [He F]]]]] Hnz.
    destruct a1 as [| c a1]; [simpl in Hs; contradiction |].
    apply runs_seq. eapply runs_conseq;
      [apply (unconsp_spec src h z w c (lcode a1)); [nodup_tac | exact Hs] |].
    intros w1 [Hh1 [Hs1 [Hz1 F1]]].
    eapply runs_conseq; [apply (consp_spec h dst z s t w1); nodup_tac |].
    intros w2 [Hdd2 [_ [_ [_ [_ F2]]]]].
    split.
    + exists a1, (c :: b1). split; [| split; [| split]].
      * rewrite F2 by notin_tac. exact Hs1.
      * rewrite Hdd2, Hh1. rewrite F1 by notin_tac. rewrite Hdst. reflexivity.
      * rewrite <- He. simpl. rewrite <- app_assoc. reflexivity.
      * intros u Hu. rewrite F2 by (intro; apply Hu; simpl in *; tauto).
        rewrite F1 by (intro; apply Hu; simpl in *; tauto). apply F. exact Hu.
    + rewrite F2 by notin_tac. rewrite Hs1, Hs. simpl. pose proof (pr_ge_r c (lcode a1)). lia.
  - intros w [a1 [b1 [Hs [Hdst [He F]]]]] Hz. rewrite Hz in Hs. symmetry in Hs.
    apply lcode_zero in Hs. subst a1. simpl in He. split; [rewrite Hdst, He; reflexivity | exact F].
  - exists a, b. split; [exact Ha |]. split; [exact Hb |]. split; [reflexivity | reflexivity].
Qed.

Lemma wsession_cons_inv : forall Pp v b bs ans, wsession Pp v (b :: bs) ans ->
  exists v' ans', exec Pp (upd v 1 b) v' /\ wsession Pp v' bs ans' /\ ans = v' 0 :: ans'.
Proof. intros Pp v b bs ans H. inversion H; subst. eauto. Qed.

Lemma wsession_nil_inv : forall Pp v ans, wsession Pp v [] ans -> ans = [].
Proof. intros Pp v ans H. inversion H; reflexivity. Qed.

(** * From a clerk to one program for every dialogue *)

Section Forward.

Variables I B : Type.
Variable cIn : I -> nat.
Variable cB : B -> nat.
Variable answer : I -> list B -> nat.
Variables (Po Pp : stmt) (K : nat).
Hypothesis HK : 1 < K.
Hypothesis HPo : wvars K Po.
Hypothesis HPp : wvars K Pp.

Local Notation fL := K (only parsing).
Local Notation fA := (K + 1) (only parsing).
Local Notation fB := (K + 2) (only parsing).
Local Notation fZ := (K + 3) (only parsing).
Local Notation fH := (K + 4) (only parsing).
Local Notation fS := (K + 5) (only parsing).
Local Notation fT := (K + 6) (only parsing).

(** Note counter 0 at the head of the list in [fA]. *)
Definition dl_record : stmt := Seq (clr fH) (Seq (cpy 0 fH fT) (consp fH fA fZ fS fT)).

(** One press: take the next button, put it in counter 1, run the press. *)
Definition dl_body : stmt :=
  Seq (unconsp fL fB fZ) (Seq (clr 1) (Seq (mov fB 1) (Seq Pp dl_record))).

(** Keep the list of buttons, clear the clerk's counters but the input, open
    and note, press and note for each button, and give back the notes in
    order. *)
Definition dl_prog : stmt :=
  Seq (clr fL) (Seq (mov 1 fL) (Seq (clrs (seq 1 (K - 1))) (Seq (clr fA) (Seq Po (Seq dl_record
  (Seq (While fL dl_body) (Seq (clr 0) (revp fA 0 fB fZ fS fT)))))))).

Lemma dl_record_spec : forall v acc, v fA = lcode acc ->
  runs dl_record v (fun v' => v' fA = lcode (v 0 :: acc) /\
                              forall z, ~ In z [fH; fA; fZ; fS; fT] -> v' z = v z).
Proof.
  intros v acc HA. unfold dl_record.
  apply runs_seq. eapply runs_conseq; [apply clr_spec' |]. intros w1 [HH1 F1].
  apply runs_seq. eapply runs_conseq; [apply (cpy_spec' 0 fH fT); lia |].
  intros w2 [H02 [HH2 [_ F2]]].
  eapply runs_conseq; [apply (consp_spec fH fA fZ fS fT w2); nd_lia |].
  intros w3 [HA3 [_ [_ [_ [_ F3]]]]]. split.
  - rewrite HA3, HH2, HH1, Nat.add_0_l. frl. rewrite HA. reflexivity.
  - intros z Hz. rewrite F3 by exact Hz. rewrite F2 by ni. apply F1. ni.
Qed.

Lemma dl_prog_regs : wvars (K + 7) dl_prog.
Proof.
  pose proof (wvars_mono Po K (K + 7) ltac:(lia) HPo).
  pose proof (wvars_mono Pp K (K + 7) ltac:(lia) HPp).
  assert (wvars (K + 7) (clrs (seq 1 (K - 1)))) by (apply wvars_clrs; intros r Hr; apply in_seq in Hr; lia).
  unfold dl_prog, dl_body, dl_record, revp, consp, unconsp, pairp, pair_loop, unpairp, unpair_body,
    cpy, mov, clr.
  cbn [wvars]. repeat split; try assumption; lia.
Qed.

Hypothesis Hserve : wserves I B cIn cB answer Po Pp.

Theorem dl_prog_spec : computes_dialogues I B cIn cB answer dl_prog.
Proof.
  intros x bs v Hv0 Hv1.
  destruct (Hserve x bs) as [[v0 [ans0 [Hx0 Hs0]]] Hall].
  unfold dl_prog.
  apply runs_seq. eapply runs_conseq; [apply clr_spec' |]. intros w1 [HL1 F1].
  apply runs_seq. eapply runs_conseq; [apply (mov_spec' 1 fL); lia |]. intros w2 [H12 [HL2 F2]].
  apply runs_seq. eapply runs_conseq; [apply clrs_spec |]. intros w3 [Z3 F3].
  apply runs_seq. eapply runs_conseq; [apply clr_spec' |]. intros w4 [HA4 F4].
  assert (Hag : forall z, z < K -> w4 z = ostore (cIn x) z).
  { intros z Hz. unfold ostore. destruct (Nat.eqb_spec z 0) as [-> | Hne].
    - rewrite F4 by ni. rewrite F3 by (rewrite in_seq; lia). rewrite F2 by ni. rewrite F1 by ni.
      exact Hv0.
    - rewrite F4 by ni. apply Z3. apply in_seq. lia. }
  destruct (exec_agree Po _ _ Hx0 K HPo w4 Hag) as [u0 [Hxu0 [Au0 Bu0]]].
  apply runs_seq. exists u0. split; [exact Hxu0 |].
  apply runs_seq. eapply runs_conseq; [apply (dl_record_spec u0 []) |].
  { rewrite Bu0 by lia. exact HA4. }
  intros w5 [HA5 F5].
  assert (Hag5 : forall z, z < K -> w5 z = v0 z).
  { intros z Hz. rewrite F5 by ni. apply Au0. exact Hz. }
  apply runs_seq. eapply runs_conseq.
  - apply (runs_while fL dl_body
      (fun w => exists rest rec, w fL = lcode (map cB rest) /\ w fA = lcode (rev rec) /\
                  (exists ans, wsession Pp w (map cB rest) ans) /\
                  (forall ans, wsession Pp w (map cB rest) ans -> rec ++ ans = dialogue I B answer x bs))
      (fun w => w fL)
      (fun w => w fA = lcode (rev (dialogue I B answer x bs)))).
    + intros w [rest [rec [HL [HA [[ans Hs] Hall']]]]] Hnz.
      destruct rest as [| b rest]; [exfalso; apply Hnz; exact HL |].
      simpl in Hs. destruct (wsession_cons_inv _ _ _ _ _ Hs) as [v' [ans' [Hxp [Hs' ->]]]].
      unfold dl_body.
      apply runs_seq. eapply runs_conseq;
        [apply (unconsp_spec fL fB fZ w (cB b) (lcode (map cB rest))); [nd_lia | exact HL] |].
      intros w1' [HBb [HLb [HZb F1']]].
      apply runs_seq. eapply runs_conseq; [apply clr_spec' |]. intros w2' [H1b2 F2'].
      apply runs_seq. eapply runs_conseq; [apply (mov_spec' fB 1); lia |].
      intros w3' [HBb3 [H1b3 F3']].
      assert (Hag3 : forall z, z < K -> w3' z = upd w 1 (cB b) z).
      { intros z Hz. unfold upd. destruct (Nat.eqb_spec z 1) as [-> | Hne].
        - rewrite H1b3, H1b2, Nat.add_0_l. frl. exact HBb.
        - rewrite F3' by ni. rewrite F2' by ni. rewrite F1' by ni. reflexivity. }
      destruct (exec_agree Pp _ _ Hxp K HPp w3' Hag3) as [u' [Hxu [Au Bu]]].
      apply runs_seq. exists u'. split; [exact Hxu |].
      eapply runs_conseq; [apply (dl_record_spec u' (rev rec)) |].
      { rewrite Bu by lia. frl. exact HA. }
      intros w4' [HA4' F4'].
      assert (Hag4 : forall z, z < K -> w4' z = v' z).
      { intros z Hz. rewrite F4' by ni. apply Au. exact Hz. }
      split.
      * exists rest, (rec ++ [v' 0]). split; [| split; [| split]].
        -- rewrite F4' by ni. rewrite Bu by lia. frl. exact HLb.
        -- rewrite HA4', (Au 0 ltac:(lia)), rev_app_distr. reflexivity.
        -- exists ans'. apply (wsession_agree Pp K ltac:(lia) HPp v' _ _ Hs' w4' Hag4).
        -- intros ans'' Hs''. rewrite <- app_assoc. simpl. apply Hall'. simpl.
           apply (ws_press Pp w (cB b) (map cB rest) v' ans'' Hxp).
           apply (wsession_agree Pp K ltac:(lia) HPp w4' _ _ Hs'' v').
           intros z Hz. symmetry. apply Hag4. exact Hz.
      * rewrite F4' by ni. rewrite Bu by lia. frl. rewrite HLb, HL. simpl.
        pose proof (pr_ge_r (cB b) (lcode (map cB rest))). lia.
    + intros w [rest [rec [HL [HA [_ Hall']]]]] Hz. rewrite Hz in HL. symmetry in HL.
      apply lcode_zero, map_eq_nil in HL. subst rest.
      pose proof (Hall' [] (ws_done Pp w)) as Hd. rewrite app_nil_r in Hd. rewrite HA, Hd. reflexivity.
    + exists bs, [v0 0]. split; [| split; [| split]].
      * rewrite F5 by ni. rewrite Bu0 by lia. rewrite F4 by ni. rewrite F3 by (rewrite in_seq; lia).
        rewrite HL2, HL1, Nat.add_0_l. rewrite F1 by ni. exact Hv1.
      * rewrite HA5, (Au0 0 ltac:(lia)). reflexivity.
      * exists ans0. apply (wsession_agree Pp K ltac:(lia) HPp v0 _ _ Hs0 w5 Hag5).
      * intros ans Hs. simpl. apply Hall; [exact Hx0 |].
        apply (wsession_agree Pp K ltac:(lia) HPp w5 _ _ Hs v0).
        intros z Hz. symmetry. apply Hag5. exact Hz.
  - intros w6 HA6.
    apply runs_seq. eapply runs_conseq; [apply clr_spec' |]. intros w7 [H07 F7].
    eapply runs_conseq;
      [apply (revp_spec fA 0 fB fZ fS fT w7 (rev (dialogue I B answer x bs)) []);
       [nd_lia | frl; exact HA6 | exact H07] |].
    intros w8 [H08 _]. rewrite H08, rev_involutive, app_nil_r. reflexivity.
Qed.

End Forward.

(** * From one program for every dialogue to a clerk *)

Section Journal.

Variables I B : Type.
Variable cIn : I -> nat.
Variable cB : B -> nat.
Variable answer : I -> list B -> nat.
Variable D : stmt.

(** Registers at and above [JM] belong to the clerk; [D] leaves them alone. *)
Definition JM : nat := S (S (maxvar D)).

Local Notation jX := JM (only parsing).
Local Notation jH := (JM + 1) (only parsing).
Local Notation jC := (JM + 2) (only parsing).
Local Notation jh := (JM + 3) (only parsing).
Local Notation jz := (JM + 4) (only parsing).
Local Notation js := (JM + 5) (only parsing).
Local Notation jt := (JM + 6) (only parsing).

Definition JK : nat := JM + 7.

Lemma JM_gt : 1 < JM.
Proof. unfold JM. lia. Qed.

Lemma wvars_D : wvars JM D.
Proof. apply (wvars_mono D (S (maxvar D))); [unfold JM; lia | apply wvars_maxvar]. Qed.

(** The last entry of the list in counter 0. *)
Definition lastp : stmt :=
  Seq (clr jC) (Seq (mov 0 jC) (While jC (Seq (unconsp jC jh jz) (Seq (clr 0) (mov jh 0))))).

Lemma lastp_spec : forall v L a, v 0 = lcode (L ++ [a]) ->
  runs lastp v (fun v' => v' 0 = a /\ forall z, ~ In z [0; jC; jh; jz] -> v' z = v z).
Proof.
  intros v L a H0. pose proof JM_gt as H2. unfold lastp.
  apply runs_seq. eapply runs_conseq; [apply clr_spec' |]. intros w1 [HC1 F1].
  apply runs_seq. eapply runs_conseq; [apply (mov_spec' 0 jC); lia |]. intros w2 [H02 [HC2 F2]].
  apply (runs_while jC _ (fun w => exists suf, w jC = lcode suf /\ last (w 0 :: suf) 0 = a /\
                                     forall z, ~ In z [0; jC; jh; jz] -> w z = v z)
                         (fun w => w jC)).
  - intros w [suf [HC [Hl F]]] Hnz. destruct suf as [| c suf]; [simpl in HC; contradiction |].
    apply runs_seq. eapply runs_conseq;
      [apply (unconsp_spec jC jh jz w c (lcode suf)); [nd_lia | exact HC] |].
    intros w3 [Hh3 [HC3 [Hz3 F3]]].
    apply runs_seq. eapply runs_conseq; [apply clr_spec' |]. intros w4 [H04 F4].
    eapply runs_conseq; [apply (mov_spec' jh 0); lia |]. intros w5 [_ [H05 F5]].
    split.
    + exists suf. split; [frl; exact HC3 |]. split.
      * rewrite H05, H04, Nat.add_0_l. frl. rewrite Hh3. exact Hl.
      * intros z Hz. rewrite F5 by ni. rewrite F4 by ni. rewrite F3 by ni. apply F. exact Hz.
    + frl. rewrite HC3, HC. simpl. pose proof (pr_ge_r c (lcode suf)). lia.
  - intros w [suf [HC [Hl F]]] Hz. rewrite Hz in HC. symmetry in HC. apply lcode_zero in HC.
    subst suf. simpl in Hl. split; assumption.
  - exists (L ++ [a]). split; [rewrite HC2, HC1, Nat.add_0_l; frl; exact H0 |]. split.
    + rewrite H02, app_comm_cons. apply last_last.
    + intros z Hz. rewrite F2 by ni. apply F1. ni.
Qed.

(** Rerun [D] on the input and the presses so far; keep the last answer. *)
Definition jcall : stmt :=
  Seq (clr 0) (Seq (cpy jX 0 jt) (Seq (clr 1) (Seq (clr jC) (Seq (cpy jH jC jt)
  (Seq (revp jC 1 jh jz js jt) (Seq D lastp)))))).

(** Opening: save the input, start an empty list of presses. *)
Definition jopen : stmt := Seq (clr jX) (Seq (mov 0 jX) (Seq (clr jH) jcall)).

(** A press: add the button to the saved presses. *)
Definition jpress : stmt := Seq (clr jh) (Seq (mov 1 jh) (Seq (consp jh jH jz js jt) jcall)).

Lemma jclerk_regs : wvars JK jopen /\ wvars JK jpress.
Proof.
  pose proof JM_gt as H2.
  pose proof (wvars_mono D JM JK ltac:(unfold JK; lia) wvars_D).
  unfold jopen, jpress, jcall, lastp, revp, consp, unconsp, pairp, pair_loop, unpairp, unpair_body,
    cpy, mov, clr, JK.
  cbn [wvars]. repeat split; try assumption; lia.
Qed.

Hypothesis HD : computes_dialogues I B cIn cB answer D.

Definition jinv (x : I) (pre : list B) (v : store) : Prop :=
  v jX = cIn x /\ v jH = lcode (rev (map cB pre)).

Lemma jcall_spec : forall x pre v, jinv x pre v ->
  runs jcall v (fun v' => jinv x pre v' /\ v' 0 = answer x pre).
Proof.
  intros x pre v [HX HH]. pose proof JM_gt as H2. unfold jcall.
  apply runs_seq. eapply runs_conseq; [apply clr_spec' |]. intros w1 [H01 F1].
  apply runs_seq. eapply runs_conseq; [apply (cpy_spec' jX 0 jt); lia |].
  intros w2 [HX2 [H02 [_ F2]]].
  apply runs_seq. eapply runs_conseq; [apply clr_spec' |]. intros w3 [H13 F3].
  apply runs_seq. eapply runs_conseq; [apply clr_spec' |]. intros w4 [HC4 F4].
  apply runs_seq. eapply runs_conseq; [apply (cpy_spec' jH jC jt); lia |].
  intros w5 [HH5 [HC5 [_ F5]]].
  apply runs_seq. eapply runs_conseq;
    [apply (revp_spec jC 1 jh jz js jt w5 (rev (map cB pre)) []); [nd_lia | | ] |].
  { rewrite HC5, HC4, Nat.add_0_l. frl. exact HH. }
  { frl. exact H13. }
  intros w6 [H16 F6].
  apply runs_seq. eapply runs_conseq.
  { apply (runs_frame D w6 (fun v' => v' 0 = lcode (dialogue I B answer x pre)) JM wvars_D). apply (HD x pre w6).
    - rewrite F6 by ni. frl. rewrite H02, H01, Nat.add_0_l. frl. exact HX.
    - rewrite H16, rev_involutive, app_nil_r. reflexivity. }
  intros w7 [H07 F7].
  destruct (map_inits_snoc B (answer x) pre) as [L HL].
  eapply runs_conseq; [apply (lastp_spec w7 L (answer x pre)) |].
  { rewrite H07. unfold dialogue. rewrite HL. reflexivity. }
  intros w8 [H08 F8]. split; [split |].
  - rewrite F8 by ni. rewrite F7 by lia. rewrite F6 by ni. frl. exact HX.
  - rewrite F8 by ni. rewrite F7 by lia. rewrite F6 by ni. frl. exact HH.
  - exact H08.
Qed.

Lemma jopen_spec : forall x,
  runs jopen (ostore (cIn x)) (fun v => jinv x [] v /\ v 0 = answer x []).
Proof.
  intros x. pose proof JM_gt as H2. unfold jopen.
  apply runs_seq. eapply runs_conseq; [apply clr_spec' |]. intros w1 [HX1 F1].
  apply runs_seq. eapply runs_conseq; [apply (mov_spec' 0 jX); lia |]. intros w2 [_ [HX2 F2]].
  apply runs_seq. eapply runs_conseq; [apply clr_spec' |]. intros w3 [HH3 F3].
  apply jcall_spec. split.
  - frl. rewrite HX2, HX1, Nat.add_0_l. frl. reflexivity.
  - exact HH3.
Qed.

Lemma jpress_spec : forall x pre b v, jinv x pre v ->
  runs jpress (upd v 1 (cB b)) (fun v' => jinv x (pre ++ [b]) v' /\ v' 0 = answer x (pre ++ [b])).
Proof.
  intros x pre b v [HX HH]. pose proof JM_gt as H2. unfold jpress.
  apply runs_seq. eapply runs_conseq; [apply clr_spec' |]. intros w1 [Hh1 F1].
  apply runs_seq. eapply runs_conseq; [apply (mov_spec' 1 jh); lia |]. intros w2 [_ [Hh2 F2]].
  apply runs_seq. eapply runs_conseq; [apply (consp_spec jh jH jz js jt w2); nd_lia |].
  intros w3 [HH3 [_ [_ [_ [_ F3]]]]].
  apply jcall_spec. split.
  - frl. rewrite upd_neq by lia. exact HX.
  - rewrite HH3, Hh2, Hh1, Nat.add_0_l. frl. rewrite upd_eq, upd_neq by lia. rewrite HH.
    rewrite map_app, rev_app_distr. reflexivity.
Qed.

(** The converse half: from one program computing every finite dialogue,
    the clerk that keeps the input and the presses so far, and reruns the
    program after each press, serves the box. *)
Theorem dialogue_program_gives_clerk : serves I B cIn cB answer (wclerk jopen jpress JK).
Proof.
  destruct jclerk_regs as [Ho Hp].
  apply (wserves_serves _ _ _ _ _ jopen jpress JK ltac:(unfold JK; lia) Ho Hp).
  apply (wserves_by_invariant _ _ _ _ _ jopen jpress jinv).
  - exact jopen_spec.
  - exact jpress_spec.
Qed.

End Journal.

(** * Exactly when *)

(** The other half: from a clerk compiled from W programs, one W program
    computes every finite dialogue. *)
Theorem clerk_gives_dialogue_program : forall (I B : Type) (cIn : I -> nat) (cB : B -> nat)
  (answer : I -> list B -> nat) Po Pp K, 1 < K -> wvars K Po -> wvars K Pp ->
  serves I B cIn cB answer (wclerk Po Pp K) ->
  computes_dialogues I B cIn cB answer (dl_prog Po Pp K).
Proof.
  intros I B cIn cB answer Po Pp K HK HPo HPp Hs.
  apply (dl_prog_spec I B cIn cB answer Po Pp K HK HPo HPp).
  apply (proj2 (wserves_serves I B cIn cB answer Po Pp K ltac:(lia) HPo HPp)). exact Hs.
Qed.

(** A tape clerk compiled from W programs serves the box exactly when one
    W program computes every finite dialogue.  (For a clerk given by any
    tables, see [tape_clerk_iff_dialogue_program] in TableClerk.v.) *)
Theorem wclerk_iff_dialogue_program : forall (I B : Type) (cIn : I -> nat) (cB : B -> nat)
  (answer : I -> list B -> nat),
  (exists Po Pp K, 1 < K /\ wvars K Po /\ wvars K Pp /\ serves I B cIn cB answer (wclerk Po Pp K)) <->
  (exists D, computes_dialogues I B cIn cB answer D).
Proof.
  intros I B cIn cB answer. split.
  - intros [Po [Pp [K [HK [HPo [HPp Hs]]]]]].
    exists (dl_prog Po Pp K). apply clerk_gives_dialogue_program; assumption.
  - intros [D HD]. exists (jopen D), (jpress D), (JK D).
    destruct (jclerk_regs D) as [Ho Hp].
    split; [unfold JK; pose proof (JM_gt D); lia |]. split; [exact Ho |]. split; [exact Hp |].
    apply dialogue_program_gives_clerk. exact HD.
Qed.

(** * One table for the whole transcript of an effective Thiele machine *)

Section EffectiveTable.

Variable A : Type.
Variable P : BPre A.
Variable X : AxSys A P.
Variable E : effective A P X.

Definition eff_prog : stmt := dl_prog (dopen A P X E) (dpress A P X E) (DK A P X E).

Definition eff_tm : ftm := wtm eff_prog (DK A P X E + 7).

Lemma eff_prog_spec : computes_dialogues (ax_state A P X) (ax_instr A P X) (cs A P X E) (ci A P X E)
  (answer_eff A P X E) eff_prog.
Proof.
  destruct (dclerk_regs A P X E) as [Ho Hp].
  assert (HK : 1 < DK A P X E) by (pose proof (N3 A P X E); unfold DK; lia).
  apply (clerk_gives_dialogue_program _ _ _ _ _ (dopen A P X E) (dpress A P X E) (DK A P X E) HK Ho Hp).
  apply effective_dialogue_clerk.
Qed.

(** Given the start state's number and the list code of the moves, the
    finite table [eff_tm] halts, and every tape it halts with holds in
    counter 0 the list code of the running total price paired with the
    reading after each prefix of the moves, the empty prefix first. *)
Theorem effective_dialogue_run : forall s ms,
  (exists t, tm_computes (ftm_delta eff_tm) (win (DK A P X E + 7) (sim_init A P X E s ms)) t) /\
  (forall t, tm_computes (ftm_delta eff_tm) (win (DK A P X E + 7) (sim_init A P X E s ms)) t ->
     tread 0 t = lcode (map (answer_eff A P X E s) (inits ms))).
Proof.
  intros s ms. destruct (dclerk_regs A P X E) as [Ho Hp].
  assert (HK : 1 < DK A P X E) by (pose proof (N3 A P X E); unfold DK; lia).
  pose proof (dl_prog_regs _ _ _ HK Ho Hp) as Hr.
  destruct (w_to_turing eff_prog (DK A P X E + 7) ltac:(lia) Hr (sim_init A P X E s ms)) as [Hc1 Hc2].
  destruct (eff_prog_spec s ms (sim_init A P X E s ms) eq_refl eq_refl) as [v [Hx Hv]].
  split.
  - destruct (Hc1 v Hx) as [t [Ht _]]. exists t. exact Ht.
  - intros t Ht. destruct (Hc2 t Ht) as [v' [Hx' Hr']].
    pose proof (exec_deterministic _ _ _ _ Hx Hx') as <-.
    rewrite (Hr' 0 ltac:(lia)). exact Hv.
Qed.

(** Entry [k] of that list, for every [k] up to the number of moves, is
    the total price and the reading after the first [k] moves. *)
Theorem effective_dialogue_each_press : forall s ms t,
  tm_computes (ftm_delta eff_tm) (win (DK A P X E + 7) (sim_init A P X E s ms)) t ->
  forall k, k <= length ms ->
    nth k (ldec (tread 0 t)) 0 =
    pr (ax_total (firstn k ms)) (ca A P X E (ax_rec A P X (ax_run (firstn k ms) s))).
Proof.
  intros s ms t Ht k Hk. rewrite (proj2 (effective_dialogue_run s ms) t Ht), ldec_lcode.
  rewrite (nth_indep _ 0 (answer_eff A P X E s [])) by (rewrite map_length, inits_length; lia).
  rewrite map_nth, nth_inits by exact Hk. reflexivity.
Qed.

End EffectiveTable.
