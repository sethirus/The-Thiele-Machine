(** WLib: reasoning about W programs, a library of verified W macros, and
    the number coding the universal machine works with.

    [runs P v Q] says: run from store [v], [P] finishes, and its finishing
    store satisfies [Q].  Because W is deterministic, a [runs] fact pins
    down every finishing store ([runs_exec]).  The rules below compose
    [runs] facts statement by statement; [runs_while] proves a loop finishes
    from an invariant and a measure that falls on each pass.

    Macros (each with a closed specification):
      clr x          set x to 0.
      mov x y        add x into y and set x to 0.
      cpy x y t      add x into y, keep x, using t as scratch (left 0).
      pairp a b z s t   z := pair (a, b); a, b, s, t left 0.
      unpairp z a b  (a, b) := unpair z; z left 0.
      consp h l z s t   l := the code of h :: l; h, z, s, t left 0.
      unconsp l h z  for a nonempty list code l: h := head, l := tail.
      absdiff x y n a b t   n := |x - y|; x, y kept.

    Coding.  [pr a b] is Cantor's pairing [b + tri (a + b)]; [unp] counts
    through the pairs in Cantor order and inverts it ([unp_pr]).  Lists of
    numbers are coded by [lcode]: 0 for the empty list, [1 + pr h (lcode t)]
    for [h :: t]; [ldec] decodes ([ldec_lcode]). *)

(* SCOPE NOTE: standalone proof scope.  Proof rules, macros and number
   coding for the language W of WLang.v, with no machine and no price; it
   connects to the foundation chain through WTuring.v and Universal.v. *)

From Coq Require Import List Arith.PeanoNat Arith.Wf_nat Lia.
Import ListNotations.
From Kernel Require Import WLang.

(** * Running to a postcondition *)

Definition runs (P : stmt) (v : store) (Q : store -> Prop) : Prop :=
  exists v', exec P v v' /\ Q v'.

Lemma runs_exec : forall P v Q v', runs P v Q -> exec P v v' -> Q v'.
Proof.
  intros P v Q v' [w [Hw HQ]] H. rewrite (exec_deterministic _ _ _ _ H Hw). exact HQ.
Qed.

Lemma runs_conseq : forall P v (Q1 Q2 : store -> Prop),
  runs P v Q1 -> (forall v', Q1 v' -> Q2 v') -> runs P v Q2.
Proof. intros P v Q1 Q2 [w [Hw HQ]] H. exists w. auto. Qed.

Lemma runs_skip : forall v (Q : store -> Prop), Q v -> runs Skip v Q.
Proof. intros. exists v. split; [constructor | assumption]. Qed.

Lemma runs_inc : forall x v (Q : store -> Prop), Q (upd v x (S (v x))) -> runs (Inc x) v Q.
Proof. intros. eexists. split; [constructor | eassumption]. Qed.

Lemma runs_dec : forall x v (Q : store -> Prop), Q (upd v x (pred (v x))) -> runs (Dec x) v Q.
Proof. intros. eexists. split; [constructor | eassumption]. Qed.

Lemma runs_inc' : forall x v (Q : store -> Prop),
  (forall v', v' x = S (v x) -> (forall z, z <> x -> v' z = v z) -> Q v') -> runs (Inc x) v Q.
Proof. intros x v Q H. apply runs_inc. apply H; [apply upd_eq | intros; apply upd_neq; auto]. Qed.

Lemma runs_dec' : forall x v (Q : store -> Prop),
  (forall v', v' x = pred (v x) -> (forall z, z <> x -> v' z = v z) -> Q v') -> runs (Dec x) v Q.
Proof. intros x v Q H. apply runs_dec. apply H; [apply upd_eq | intros; apply upd_neq; auto]. Qed.

Lemma runs_seq : forall a b v Q, runs a v (fun v1 => runs b v1 Q) -> runs (Seq a b) v Q.
Proof.
  intros a b v Q [v1 [H1 [v2 [H2 HQ]]]]. exists v2. split; [econstructor; eassumption | exact HQ].
Qed.

Lemma runs_ifz : forall x a b v Q,
  (v x = 0 -> runs a v Q) -> (v x <> 0 -> runs b v Q) -> runs (IfZ x a b) v Q.
Proof.
  intros x a b v Q Ha Hb. destruct (Nat.eq_dec (v x) 0) as [Hz | Hz].
  - destruct (Ha Hz) as [w [Hw HQ]]. exists w. split; [apply E_IfZ_zero |]; assumption.
  - destruct (Hb Hz) as [w [Hw HQ]]. exists w. split; [apply E_IfZ_pos |]; assumption.
Qed.

Lemma runs_while : forall x s (I : store -> Prop) (m : store -> nat) (Q : store -> Prop),
  (forall v, I v -> v x <> 0 -> runs s v (fun v' => I v' /\ m v' < m v)) ->
  (forall v, I v -> v x = 0 -> Q v) ->
  forall v, I v -> runs (While x s) v Q.
Proof.
  intros x s I m Q Hbody Hexit v.
  induction v as [v IH] using (well_founded_induction (well_founded_ltof _ m)).
  intro Hv. destruct (Nat.eq_dec (v x) 0) as [Hz | Hz].
  - exists v. split; [apply E_While_done; exact Hz | exact (Hexit v Hv Hz)].
  - destruct (Hbody v Hv Hz) as [v1 [H1 [Hv1 Hm]]].
    destruct (IH v1 Hm Hv1) as [v2 [H2 HQ]].
    exists v2. split; [eapply E_While_loop; eassumption | exact HQ].
Qed.

Lemma notin_cons : forall (u a : nat) l, ~ In u (a :: l) -> u <> a /\ ~ In u l.
Proof. intros u a l H. split; [intro E; apply H; left; auto | intro; apply H; right; auto]. Qed.

Ltac notin H := repeat (apply notin_cons in H; let Hn := fresh "Hn" in destruct H as [Hn H]).

Ltac nodup_neqs H :=
  repeat (apply NoDup_cons_iff in H; let Hd := fresh "Hd" in destruct H as [Hd H]; notin Hd).

(** Unfolding [upd] against concrete or distinct registers. *)
Ltac clear_var_neqs :=
  repeat match goal with
  | H : ?x <> ?y |- _ => is_var x; is_var y; clear H
  | H : ~ (_ \/ _) |- _ => clear H
  end.

Ltac lia' := (clear_var_neqs; lia).

Ltac upd_auto :=
  unfold upd in *;
  repeat match goal with
  | |- context [Nat.eqb ?a ?b] => destruct (Nat.eqb_spec a b)
  end; try congruence; try (clear_var_neqs; lia).

(** * Basic macros *)

Definition clr (x : nat) : stmt := While x (Dec x).

Lemma clr_spec : forall x v,
  runs (clr x) v (fun v' => v' x = 0 /\ forall z, z <> x -> v' z = v z).
Proof.
  intros x v. unfold clr.
  apply (runs_while x (Dec x) (fun w => forall z, z <> x -> w z = v z) (fun w => w x)).
  - intros w Hw Hx. apply runs_dec. split.
    + intros z Hz. specialize (Hw z Hz). upd_auto.
    + upd_auto.
  - intros w Hw Hx. split; assumption.
  - intros z Hz. reflexivity.
Qed.

Definition mov (x y : nat) : stmt := While x (Seq (Dec x) (Inc y)).

Lemma mov_spec : forall x y v, x <> y ->
  runs (mov x y) v (fun v' => v' x = 0 /\ v' y = v y + v x /\
                              forall z, z <> x -> z <> y -> v' z = v z).
Proof.
  intros x y v Hxy. unfold mov.
  apply (runs_while x _ (fun w => w y + w x = v y + v x /\
                                  forall z, z <> x -> z <> y -> w z = v z) (fun w => w x)).
  - intros w [Hs Hw] Hx. apply runs_seq, runs_dec, runs_inc. split; [split |].
    + upd_auto.
    + intros z Hz1 Hz2. specialize (Hw z Hz1 Hz2). upd_auto.
    + upd_auto.
  - intros w [Hs Hw] Hx. repeat split; [assumption | lia | assumption].
  - split; [reflexivity | intros; reflexivity].
Qed.

Definition cpy (x y t : nat) : stmt :=
  Seq (clr t) (Seq (While x (Seq (Dec x) (Seq (Inc y) (Inc t)))) (mov t x)).

Lemma cpy_spec : forall x y t v, x <> y -> x <> t -> y <> t ->
  runs (cpy x y t) v (fun v' => v' x = v x /\ v' y = v y + v x /\ v' t = 0 /\
                                forall z, z <> y -> z <> t -> v' z = v z).
Proof.
  intros x y t v Hxy Hxt Hyt. unfold cpy.
  apply runs_seq. eapply runs_conseq; [apply clr_spec |]. intros v1 [Ht1 F1].
  apply runs_seq.
  eapply runs_conseq.
  - apply (runs_while x _ (fun w => w y + w x = v y + v x /\ w t + w x = v x /\
                                    forall z, z <> x -> z <> y -> z <> t -> w z = v z)
                      (fun w => w x)).
    + intros w [Hs [Ht Hw]] Hx. apply runs_seq, runs_dec, runs_seq, runs_inc, runs_inc.
      split; [repeat split |].
      * upd_auto.
      * upd_auto.
      * intros z Hz1 Hz2 Hz3. specialize (Hw z Hz1 Hz2 Hz3). upd_auto.
      * upd_auto.
    + intros w Hw Hx. exact (conj Hx Hw).
    + repeat split.
      * rewrite (F1 y Hyt), (F1 x Hxt). reflexivity.
      * rewrite Ht1, (F1 x Hxt). reflexivity.
      * intros z Hz1 Hz2 Hz3. apply F1. exact Hz3.
  - intros v2 [Hx2 [Hs2 [Ht2 F2]]].
    eapply runs_conseq; [apply mov_spec; auto |]. intros v3 [Ht3 [Hx3 F3]].
    repeat split.
    + lia.
    + rewrite (F3 y Hyt (not_eq_sym Hxy)). lia.
    + exact Ht3.
    + intros z Hz1 Hz2. destruct (Nat.eq_dec z x) as [-> | Hzx]; [lia |].
      rewrite (F3 z Hz2 Hzx). apply F2; assumption.
Qed.

(** * Cantor pairing *)

Fixpoint tri (n : nat) : nat := match n with 0 => 0 | S k => tri k + S k end.

Definition pr (a b : nat) : nat := b + tri (a + b).

Definition nxt (p : nat * nat) : nat * nat :=
  match fst p with
  | 0 => (S (snd p), 0)
  | S a => (a, S (snd p))
  end.

Definition unp (z : nat) : nat * nat := Nat.iter z nxt (0, 0).

Lemma unp_succ : forall z, unp (S z) = nxt (unp z).
Proof. reflexivity. Qed.

Lemma unp_tri : forall n b, b <= n -> unp (tri n + b) = (n - b, b).
Proof.
  induction n as [|n IHn]; intros b Hb.
  - assert (b = 0) by lia. subst. reflexivity.
  - induction b as [|b IHb].
    + simpl. replace (tri n + S n + 0) with (S (tri n + n)) by lia.
      rewrite unp_succ, (IHn n (Nat.le_refl n)). rewrite Nat.sub_diag. reflexivity.
    + replace (tri (S n) + S b) with (S (tri (S n) + b)) by lia.
      rewrite unp_succ, IHb by lia. unfold nxt. cbn [fst snd].
      destruct (S n - b) as [|k] eqn:E; [lia |]. f_equal. lia.
Qed.

Theorem unp_pr : forall a b, unp (pr a b) = (a, b).
Proof.
  intros a b. unfold pr. rewrite Nat.add_comm, unp_tri by lia. f_equal. lia.
Qed.

Lemma pr_ge_r : forall a b, b <= pr a b.
Proof. intros. unfold pr. lia. Qed.

Lemma pr_ge_l : forall a b, a <= pr a b.
Proof.
  intros. unfold pr. assert (forall n, n <= tri n) by (induction n; simpl; lia).
  specialize (H (a + b)). lia.
Qed.

(** * Lists of numbers *)

Fixpoint lcode (l : list nat) : nat :=
  match l with [] => 0 | h :: t => S (pr h (lcode t)) end.

Fixpoint ldec_fuel (f z : nat) : list nat :=
  match f with
  | 0 => []
  | S f' => match z with
            | 0 => []
            | S z' => fst (unp z') :: ldec_fuel f' (snd (unp z'))
            end
  end.

Definition ldec (z : nat) : list nat := ldec_fuel z z.

Lemma ldec_fuel_lcode : forall l f, lcode l <= f -> ldec_fuel f (lcode l) = l.
Proof.
  induction l as [|h t IH]; intros f Hf.
  - destruct f; reflexivity.
  - destruct f as [|f]; simpl in Hf; [lia |]. simpl. rewrite unp_pr. simpl.
    f_equal. apply IH. pose proof (pr_ge_r h (lcode t)). lia.
Qed.

Theorem ldec_lcode : forall l, ldec (lcode l) = l.
Proof. intro l. apply ldec_fuel_lcode. lia. Qed.

(** * Pairing and unpairing in W *)

Definition pair_loop (s z t : nat) : stmt := While s (Seq (cpy s z t) (Dec s)).

Definition pairp (a b z s t : nat) : stmt :=
  Seq (clr z) (Seq (clr s) (Seq (mov a s) (Seq (cpy b s t) (Seq (mov b z) (pair_loop s z t))))).

Lemma pairp_spec : forall a b z s t v,
  NoDup [a; b; z; s; t] ->
  runs (pairp a b z s t) v
    (fun v' => v' z = pr (v a) (v b) /\ v' a = 0 /\ v' b = 0 /\ v' s = 0 /\ v' t = 0 /\
               forall w, ~ In w [a; b; z; s; t] -> v' w = v w).
Proof.
  intros a b z s t v Hnd.
  assert (a <> b /\ a <> z /\ a <> s /\ a <> t /\ b <> z /\ b <> s /\ b <> t /\
          z <> s /\ z <> t /\ s <> t) as (Hab & Haz & Has & Hat & Hbz & Hbs & Hbt & Hzs & Hzt & Hst).
  { inversion Hnd as [|? ? H1 H2]; subst. inversion H2 as [|? ? H3 H4]; subst.
    inversion H4 as [|? ? H5 H6]; subst. inversion H6 as [|? ? H7 H8]; subst.
    simpl in *. intuition. }
  unfold pairp.
  apply runs_seq. eapply runs_conseq; [apply clr_spec |]. intros v1 [Hz1 F1].
  apply runs_seq. eapply runs_conseq; [apply clr_spec |]. intros v2 [Hs2 F2].
  apply runs_seq. eapply runs_conseq; [apply (mov_spec a s); auto |]. intros v3 [Ha3 [Hs3 F3]].
  apply runs_seq. eapply runs_conseq; [apply (cpy_spec b s t); auto |]. intros v4 [Hb4 [Hs4 [Ht4 F4]]].
  apply runs_seq. eapply runs_conseq; [apply (mov_spec b z); auto |]. intros v5 [Hb5 [Hz5 F5]].
  (* the values going into the loop *)
  assert (Ev4a : v4 a = 0) by (rewrite F4 by auto; exact Ha3).
  assert (Ev3b : v3 b = v b) by (rewrite F3, F2, F1 by auto; reflexivity).
  assert (Ev3s : v3 s = v a) by (rewrite Hs3, Hs2, F2, F1 by auto; lia').
  assert (Ev4z : v4 z = 0) by (rewrite F4, F3, F2 by auto; exact Hz1).
  assert (E5s : v5 s = v a + v b) by (rewrite F5 by auto; rewrite Hs4, Ev3s, Ev3b; lia').
  assert (E5z : v5 z = v b) by (rewrite Hz5, Ev4z, Hb4, Ev3b; lia').
  assert (E5t : v5 t = 0) by (rewrite F5 by auto; exact Ht4).
  assert (E5a : v5 a = 0) by (rewrite F5 by auto; exact Ev4a).
  assert (F5' : forall w, ~ In w [a; b; z; s; t] -> v5 w = v w).
  { intros w Hw. notin Hw.
    rewrite F5, F4, F3, F2, F1 by congruence. reflexivity. }
  unfold pair_loop.
  apply (runs_while s _ (fun w => w z + tri (w s) = pr (v a) (v b) /\ w a = 0 /\ w b = 0 /\
                                  w t = 0 /\ forall u, ~ In u [a; b; z; s; t] -> w u = v u)
                      (fun w => w s)).
  - intros w [Hp [Hwa [Hwb [Hwt Fw]]]] Hws.
    apply runs_seq. eapply runs_conseq; [apply (cpy_spec s z t); auto |].
    intros w1 [Hs1 [Hz1' [Ht1 F1']]]. apply runs_dec.
    split; [repeat split |].
    + upd_auto; rewrite Hz1', Hs1; destruct (w s) as [|k]; [lia' |]; simpl in Hp |- *.
      replace (k - 0) with k by lia'. lia'.
    + upd_auto; rewrite F1' by auto; exact Hwa.
    + upd_auto; rewrite F1' by auto; exact Hwb.
    + upd_auto.
    + intros u Hu. notin Hu. upd_auto; rewrite F1' by congruence; apply Fw; simpl; intuition congruence.
    + upd_auto; rewrite Hs1; lia'.
  - intros w [Hp [Hwa [Hwb [Hwt Fw]]]] Hws. rewrite Hws in Hp. simpl in Hp.
    repeat split; try assumption. lia'.
  - repeat split; try assumption. rewrite E5s, E5z. unfold pr. lia'.
Qed.

Definition unpair_body (a b : nat) : stmt :=
  IfZ a (Seq (mov b a) (Inc a)) (Seq (Dec a) (Inc b)).

Definition unpairp (z a b : nat) : stmt :=
  Seq (clr a) (Seq (clr b) (While z (Seq (Dec z) (unpair_body a b)))).

Lemma unpairp_spec : forall z a b v, NoDup [z; a; b] ->
  runs (unpairp z a b) v
    (fun v' => (v' a, v' b) = unp (v z) /\ v' z = 0 /\
               forall w, ~ In w [z; a; b] -> v' w = v w).
Proof.
  intros z a b v Hnd.
  assert (z <> a /\ z <> b /\ a <> b) as (Hza & Hzb & Hab).
  { inversion Hnd as [|? ? H1 H2]; subst. inversion H2; subst. simpl in *. intuition. }
  unfold unpairp.
  apply runs_seq. eapply runs_conseq; [apply clr_spec |]. intros v1 [Ha1 F1].
  apply runs_seq. eapply runs_conseq; [apply clr_spec |]. intros v2 [Hb2 F2].
  apply (runs_while z _ (fun w => Nat.iter (w z) nxt (w a, w b) = unp (v z) /\
                                  forall u, ~ In u [z; a; b] -> w u = v u)
                      (fun w => w z)).
  - intros w [Hp Fw] Hwz. destruct (w z) as [|k] eqn:Ek; [lia |]. clear Hwz.
    rewrite Nat.iter_succ_r in Hp.
    apply runs_seq, runs_dec'. intros w1 Hz1 F1w. rewrite Ek in Hz1. simpl in Hz1.
    unfold unpair_body. apply runs_ifz.
    + intro Ha0. rewrite (F1w a) in Ha0 by auto.
      replace (nxt (w a, w b)) with (S (w b), 0) in Hp
        by (unfold nxt; cbn [fst snd]; rewrite Ha0; reflexivity).
      apply runs_seq. eapply runs_conseq; [apply (mov_spec b a); auto |].
      intros w2 [Hb2' [Ha2 F2w]]. apply runs_inc'. intros w3 Ha3 F3w.
      assert (E3z : w3 z = k) by (rewrite F3w, F2w, Hz1 by auto; reflexivity).
      assert (E3a : w3 a = S (w b)) by (rewrite Ha3, Ha2, (F1w a), (F1w b) by auto; lia).
      assert (E3b : w3 b = 0) by (rewrite F3w by auto; exact Hb2').
      split; [split |].
      * rewrite E3z, E3a, E3b. exact Hp.
      * intros u Hu. notin Hu. rewrite F3w, F2w, F1w by congruence. apply Fw. simpl; intuition congruence.
      * rewrite E3z. lia.
    + intro Ha0. rewrite (F1w a) in Ha0 by auto.
      destruct (w a) as [|j] eqn:Ej; [lia |].
      replace (nxt (S j, w b)) with (j, S (w b)) in Hp by reflexivity.
      apply runs_seq, runs_dec'. intros w2 Ha2 F2w. apply runs_inc'. intros w3 Hb3 F3w.
      assert (E3z : w3 z = k) by (rewrite F3w, F2w, Hz1 by auto; reflexivity).
      assert (E3a : w3 a = j) by (rewrite F3w, Ha2, F1w, Ej by auto; reflexivity).
      assert (E3b : w3 b = S (w b)) by (rewrite Hb3, F2w, F1w by auto; reflexivity).
      split; [split |].
      * rewrite E3z, E3a, E3b. exact Hp.
      * intros u Hu. notin Hu. rewrite F3w, F2w, F1w by congruence. apply Fw. simpl; intuition congruence.
      * rewrite E3z. lia.
  - intros w [Hp Fw] Hwz. rewrite Hwz in Hp. simpl in Hp. repeat split; auto.
  - split.
    + rewrite Hb2, (F2 a) by auto. rewrite Ha1. rewrite (F2 z), (F1 z) by auto. reflexivity.
    + intros u Hu. notin Hu. rewrite F2, F1 by congruence. reflexivity.
Qed.

(** * List cells in W *)

(** [l := code of (h :: l)]. *)
Definition consp (h l z s t : nat) : stmt := Seq (pairp h l z s t) (Seq (Inc z) (mov z l)).

Lemma consp_spec : forall h l z s t v, NoDup [h; l; z; s; t] ->
  runs (consp h l z s t) v
    (fun v' => v' l = S (pr (v h) (v l)) /\ v' h = 0 /\ v' z = 0 /\ v' s = 0 /\ v' t = 0 /\
               forall w, ~ In w [h; l; z; s; t] -> v' w = v w).
Proof.
  intros h l z s t v Hnd. pose proof Hnd as Hnd'. nodup_neqs Hnd'.
  unfold consp. apply runs_seq. eapply runs_conseq; [apply pairp_spec; exact Hnd |].
  intros v1 [Hz1 [Hh1 [Hl1 [Hs1 [Ht1 F1]]]]].
  apply runs_seq, runs_inc. eapply runs_conseq; [apply (mov_spec z l); auto |].
  intros v2 [Hz2 [Hl2 F2]]. repeat split.
  - rewrite Hl2. upd_auto; rewrite Hl1, Hz1; lia'.
  - rewrite F2 by congruence. upd_auto.
  - exact Hz2.
  - rewrite F2 by congruence. upd_auto.
  - rewrite F2 by congruence. upd_auto.
  - intros w Hw. notin Hw. rewrite F2 by congruence. upd_auto; apply F1; simpl; intuition congruence.
Qed.

(** For a nonempty list code in [l]: [h := head], [l := tail]. *)
Definition unconsp (l h z : nat) : stmt := Seq (Dec l) (Seq (unpairp l h z) (mov z l)).

Lemma unconsp_spec : forall l h z v hd tl, NoDup [l; h; z] -> v l = S (pr hd tl) ->
  runs (unconsp l h z) v
    (fun v' => v' h = hd /\ v' l = tl /\ v' z = 0 /\
               forall w, ~ In w [l; h; z] -> v' w = v w).
Proof.
  intros l h z v hd tl Hnd Hv.
  assert (l <> h /\ l <> z /\ h <> z) as (Hlh & Hlz & Hhz).
  { inversion Hnd as [|? ? H1 H2]; subst. inversion H2; subst. simpl in *. intuition. }
  unfold unconsp. apply runs_seq, runs_dec, runs_seq.
  eapply runs_conseq; [apply unpairp_spec; exact Hnd |]. intros v1 [Hp [Hl1 F1]].
  rewrite upd_eq, Hv in Hp. simpl in Hp. rewrite unp_pr in Hp. injection Hp as Hh1 Hz1.
  eapply runs_conseq; [apply (mov_spec z l); auto |]. intros v2 [Hz2 [Hl2 F2]].
  repeat split.
  - rewrite F2 by auto. exact Hh1.
  - rewrite Hl2, Hl1, Hz1. reflexivity.
  - exact Hz2.
  - intros w Hw. notin Hw. rewrite F2, F1 by (simpl; intuition congruence). upd_auto.
Qed.

(** * Absolute difference *)

Definition absdiff (x y n a b t : nat) : stmt :=
  Seq (clr a) (Seq (clr b) (Seq (cpy x a t) (Seq (cpy y b t) (Seq (clr n)
    (Seq (While a (Seq (Dec a) (IfZ b (Inc n) (Dec b)))) (mov b n)))))).

Lemma absdiff_spec : forall x y n a b t v, NoDup [x; y; n; a; b; t] ->
  runs (absdiff x y n a b t) v
    (fun v' => v' n = (v x - v y) + (v y - v x) /\ v' a = 0 /\ v' b = 0 /\ v' t = 0 /\
               forall w, ~ In w [n; a; b; t] -> v' w = v w).
Proof.
  intros x y n a b t v Hnd.
  assert (x <> y /\ x <> n /\ x <> a /\ x <> b /\ x <> t /\ y <> n /\ y <> a /\ y <> b /\
          y <> t /\ n <> a /\ n <> b /\ n <> t /\ a <> b /\ a <> t /\ b <> t)
    as (Hxy & Hxn & Hxa & Hxb & Hxt & Hyn & Hya & Hyb & Hyt & Hna & Hnb & Hnt & Hab & Hat & Hbt).
  { inversion Hnd as [|? ? H1 H2]; subst. inversion H2 as [|? ? H3 H4]; subst.
    inversion H4 as [|? ? H5 H6]; subst. inversion H6 as [|? ? H7 H8]; subst.
    inversion H8 as [|? ? H9 H10]; subst. simpl in *. intuition. }
  unfold absdiff.
  apply runs_seq. eapply runs_conseq; [apply clr_spec |]. intros v1 [Ha1 F1].
  apply runs_seq. eapply runs_conseq; [apply clr_spec |]. intros v2 [Hb2 F2].
  apply runs_seq. eapply runs_conseq; [apply (cpy_spec x a t); auto |]. intros v3 [Hx3 [Ha3 [Ht3 F3]]].
  apply runs_seq. eapply runs_conseq; [apply (cpy_spec y b t); auto |]. intros v4 [Hy4 [Hb4 [Ht4 F4]]].
  apply runs_seq. eapply runs_conseq; [apply clr_spec |]. intros v5 [Hn5 F5].
  assert (Ex : v x = v3 x) by (rewrite Hx3, F2, F1 by auto; reflexivity).
  assert (Ey : v y = v4 y) by (rewrite Hy4, F3, F2, F1 by auto; reflexivity).
  assert (E5a : v5 a = v x) by (rewrite F5, F4 by auto; rewrite Ha3, F2, Ha1 by auto; lia').
  assert (E5b : v5 b = v y) by (rewrite F5 by auto; rewrite Hb4, F3 by auto; rewrite Hb2; lia').
  assert (E5t : v5 t = 0) by (rewrite F5 by auto; exact Ht4).
  assert (F5' : forall w, ~ In w [n; a; b; t] -> v5 w = v w).
  { intros w Hw. notin Hw. rewrite F5, F4, F3, F2, F1 by congruence. reflexivity. }
  apply runs_seq. eapply runs_conseq.
  - apply (runs_while a _ (fun w => w n + (w a - w b) = v x - v y /\
                                    w b - w a = v y - v x /\ w t = 0 /\
                                    forall u, ~ In u [n; a; b; t] -> w u = v u)
                      (fun w => w a)).
    + intros w [Hn [Hb [Ht Fw]]] Hwa. apply runs_seq, runs_dec. apply runs_ifz.
      * intro Hwb. rewrite upd_neq in Hwb by auto. apply runs_inc. split; [repeat split |].
        -- upd_auto; rewrite Hwb in *; lia'.
        -- upd_auto; rewrite Hwb in *; lia'.
        -- upd_auto.
        -- intros u Hu. notin Hu. upd_auto; apply Fw; simpl; intuition congruence.
        -- upd_auto.
      * intro Hwb. rewrite upd_neq in Hwb by auto. apply runs_dec. split; [repeat split |].
        -- upd_auto.
        -- upd_auto.
        -- upd_auto.
        -- intros u Hu. notin Hu. upd_auto; apply Fw; simpl; intuition congruence.
        -- upd_auto.
    + intros w Hw Hwa. exact (conj Hwa Hw).
    + repeat split; try assumption.
      * rewrite Hn5, E5a, E5b. lia'.
      * rewrite E5a, E5b. reflexivity.
  - intros w [Hwa [Hn [Hb [Ht Fw]]]]. rewrite Hwa in Hn, Hb.
    eapply runs_conseq; [apply (mov_spec b n); auto |]. intros w1 [Hb1 [Hn1 F1']].
    repeat split.
    + rewrite Hn1. lia'.
    + rewrite F1' by auto. exact Hwa.
    + exact Hb1.
    + rewrite F1' by auto. exact Ht.
    + intros u Hu. notin Hu. rewrite F1' by congruence. apply Fw. simpl; intuition congruence.
Qed.
