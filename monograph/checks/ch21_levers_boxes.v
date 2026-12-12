(* SCOPE NOTE: standalone proof scope. A short check written beside the book: it states its own
   machine, prices and conditions as hypotheses and uses only the Coq standard library, so it
   does not import the foundation chain. *)
(* Two levers: boxes that reach the counts, for every horizon T. Standalone: Coq standard library only.

   Same objects as monograph/checks/ch21_levers.v: tabletop values 0, 1, 2; the first lever F wipes 1 to 0,
   the second lever G wipes 2 to 0, each keeps the other readings; starts z, a, b read 0, 1, 2;
   reach t x: x is reached from a start by at most t pulls (the same inductive definition).

   1. T_plus_3_box: for every T, a box with exactly T + 3 states whose levers keep apart every two states
      reached in fewer than T pulls (the box of Theorem spec:levers(a)). With levers_need_T_plus_3 in
      ch21_levers.v, T + 3 is exact for every T. Its levers do not commute (T >= 1).
   1b. two_T_plus_2_box: for every T >= 1, a box with exactly 2T + 2 states whose levers commute on every
      state and keep apart every two states reached in fewer than T pulls (the box of Theorem spec:levers(b)).
      With commuting_levers_need_2T_plus_2_general, 2T + 2 is exact for every T.
   2. forever_T_plus_3_box: for every T, levers one-to-one on every state, and exactly T + 3 states reached
      within T pulls (the box of Proposition spec:levers-forever(b)). Its levers do not commute.
   3. forever_commuting_2T_plus_3_box: two endless arms; levers one-to-one on every state and commuting on
      every state, and exactly 2T + 3 states reached within T pulls (the box of
      Proposition spec:levers-forever(a)). *)
From Coq Require Import List Arith Lia.
Import ListNotations.

Section Reach.
  Variable St : Type.
  Variables F G : St -> St.
  Variables z a b : St.
  Inductive reach : nat -> St -> Prop :=
  | r_z : reach 0 z | r_a : reach 0 a | r_b : reach 0 b
  | r_stay : forall t x, reach t x -> reach (S t) x
  | r_F : forall t x, reach t x -> reach (S t) (F x)
  | r_G : forall t x, reach t x -> reach (S t) (G x).

  Lemma reach_mono : forall t u x, t <= u -> reach t x -> reach u x.
  Proof. intros t u x L. induction L; auto using r_stay. Qed.

  Fixpoint itM (M : St -> St) (k : nat) (x : St) := match k with 0 => x | S j => M (itM M j x) end.

  Lemma reach_itF : forall k t x, reach t x -> reach (t + k) (itM F k x).
  Proof. induction k; intros t x R; simpl; [rewrite Nat.add_0_r; exact R | rewrite Nat.add_succ_r; apply r_F; auto]. Qed.
  Lemma reach_itG : forall k t x, reach t x -> reach (t + k) (itM G k x).
  Proof. induction k; intros t x R; simpl; [rewrite Nat.add_0_r; exact R | rewrite Nat.add_succ_r; apply r_G; auto]. Qed.
End Reach.

Lemma nodup_map_on : forall (A B : Type) (g : A -> B) (l : list A), NoDup l ->
    (forall x y, In x l -> In y l -> g x = g y -> x = y) -> NoDup (map g l).
Proof.
  induction l as [|c l IH]; intros H Inj; simpl; [constructor|].
  inversion H; subst. constructor.
  - intro Hin. apply in_map_iff in Hin as [y [E Hy]].
    assert (c = y) by (apply Inj; [left; reflexivity | right; exact Hy | symmetry; exact E]).
    subst. contradiction.
  - apply IH; auto. intros x y Hx Hy E. apply Inj; [right | right |]; auto.
Qed.

Lemma nodup_app : forall (A : Type) (l1 l2 : list A), NoDup l1 -> NoDup l2 ->
    (forall x, In x l1 -> In x l2 -> False) -> NoDup (l1 ++ l2).
Proof.
  induction l1 as [|c l1 IH]; intros l2 H1 H2 D; simpl; [exact H2|].
  inversion H1; subst. constructor.
  - intro Hin. apply in_app_or in Hin as [Hin | Hin]; [contradiction | apply (D c); [left|]; auto].
  - apply IH; auto. intros x Hx Hy. apply (D x); [right|]; auto.
Qed.

(* the readings on nat: 0 reads 1, 1 reads 2, every other number reads 0 *)
Definition rdn (x : nat) := match x with 0 => 1 | 1 => 2 | _ => 0 end.
Lemma rdn_big : forall x, 2 <= x -> rdn x = 0.
Proof. intros [|[|x]] H; [lia | lia | reflexivity]. Qed.

(* ===== 1. T + 3 states, keeping states apart through horizon T ===== *)
Section TPlus3.
  Variable T : nat.

  (* 0 = a, 1 = b, 2 .. T + 2 = c_1 .. c_(T+1), z = c_1. Both levers walk the line and stop at its end;
     F sends a onto c_1 and holds b; G sends b onto c_1 and holds a. *)
  Definition fn (x : nat) := match x with 0 => 2 | 1 => 1 | _ => Nat.min (S x) (T + 2) end.
  Definition gn (x : nat) := match x with 0 => 0 | 1 => 2 | _ => Nat.min (S x) (T + 2) end.

  Lemma fn_lt : forall x, x < T + 3 -> fn x < T + 3.
  Proof. intros [|[|x]] H; cbn [fn gn]; lia. Qed.
  Lemma gn_lt : forall x, x < T + 3 -> gn x < T + 3.
  Proof. intros [|[|x]] H; cbn [fn gn]; lia. Qed.

  Definition St := {x : nat | x < T + 3}.
  Lemma sig_eq : forall s s' : St, proj1_sig s = proj1_sig s' -> s = s'.
  Proof. intros [x p] [y q]; simpl; intros E; subst y; f_equal; apply Peano_dec.le_unique. Qed.

  Definition F (s : St) : St := exist _ (fn (proj1_sig s)) (fn_lt _ (proj2_sig s)).
  Definition G (s : St) : St := exist _ (gn (proj1_sig s)) (gn_lt _ (proj2_sig s)).
  Definition rd (s : St) := rdn (proj1_sig s).
  Lemma lt0 : 0 < T + 3. Proof. lia. Qed.
  Lemma lt1 : 1 < T + 3. Proof. lia. Qed.
  Lemma lt2 : 2 < T + 3. Proof. lia. Qed.
  Definition a : St := exist _ 0 lt0.
  Definition b : St := exist _ 1 lt1.
  Definition z : St := exist _ 2 lt2.

  Definition mk (x : nat) : St := match lt_dec x (T + 3) with left p => exist _ x p | right _ => z end.
  Lemma mk_proj : forall x, x < T + 3 -> proj1_sig (mk x) = x.
  Proof. intros x H. unfold mk. destruct (lt_dec x (T + 3)); [reflexivity | lia]. Qed.
  Definition all : list St := map mk (seq 0 (T + 3)).

  Lemma F_read : forall s, rd (F s) = if Nat.eqb (rd s) 1 then 0 else rd s.
  Proof. intros [[|[|x]] p]; unfold rd, F; cbn [proj1_sig fn]; [reflexivity | reflexivity | rewrite rdn_big; [reflexivity | lia]]. Qed.
  Lemma G_read : forall s, rd (G s) = if Nat.eqb (rd s) 2 then 0 else rd s.
  Proof. intros [[|[|x]] p]; unfold rd, G; cbn [proj1_sig gn]; [reflexivity | reflexivity | rewrite rdn_big; [reflexivity | lia]]. Qed.

  Lemma reach_low : forall t s, reach St F G z a b t s -> proj1_sig s <= t + 2.
  Proof.
    intros t s R. induction R; cbn [proj1_sig z a b F G] in *; try lia.
    - destruct x as [[|[|x]] p]; cbn [proj1_sig fn] in *; lia.
    - destruct x as [[|[|x]] p]; cbn [proj1_sig gn] in *; lia.
  Qed.

  Lemma fn_inj_low : forall x y, x <= T + 1 -> y <= T + 1 -> fn x = fn y -> x = y.
  Proof. intros [|[|x]] [|[|y]] Hx Hy E; cbn [fn gn] in E; lia. Qed.
  Lemma gn_inj_low : forall x y, x <= T + 1 -> y <= T + 1 -> gn x = gn y -> x = y.
  Proof. intros [|[|x]] [|[|y]] Hx Hy E; cbn [fn gn] in E; lia. Qed.

  Theorem T_plus_3_box :
    (forall s, rd (F s) = if Nat.eqb (rd s) 1 then 0 else rd s) /\
    (forall s, rd (G s) = if Nat.eqb (rd s) 2 then 0 else rd s) /\
    rd z = 0 /\ rd a = 1 /\ rd b = 2 /\
    (forall t u x y, t < T -> u < T -> reach St F G z a b t x -> reach St F G z a b u y -> F x = F y -> x = y) /\
    (forall t u x y, t < T -> u < T -> reach St F G z a b t x -> reach St F G z a b u y -> G x = G y -> x = y) /\
    NoDup all /\ (forall s, In s all) /\ length all = T + 3.
  Proof.
    split; [exact F_read|]. split; [exact G_read|].
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [|split; [|split; [|split]]].
    - intros t u x y Ht Hu Rx Ry E. apply sig_eq.
      apply (f_equal (@proj1_sig _ _)) in E. simpl in E.
      apply reach_low in Rx. apply reach_low in Ry. apply fn_inj_low; auto; lia.
    - intros t u x y Ht Hu Rx Ry E. apply sig_eq.
      apply (f_equal (@proj1_sig _ _)) in E. simpl in E.
      apply reach_low in Rx. apply reach_low in Ry. apply gn_inj_low; auto; lia.
    - apply nodup_map_on; [apply seq_NoDup|]. intros x y Hx Hy E.
      apply in_seq in Hx. apply in_seq in Hy.
      rewrite <- (mk_proj x), <- (mk_proj y) by lia. rewrite E. reflexivity.
    - intros [x p]. apply in_map_iff. exists x. split; [apply sig_eq; apply mk_proj; exact p | apply in_seq; lia].
    - unfold all. rewrite map_length, seq_length. reflexivity.
  Qed.

  Lemma T_plus_3_box_does_not_commute : 1 <= T -> F (G a) <> G (F a).
  Proof. intros HT E. apply (f_equal (@proj1_sig _ _)) in E. cbn [proj1_sig F G a fn gn] in E. lia. Qed.
End TPlus3.

(* ===== 1b. 2T + 2 states, commuting everywhere, keeping states apart through horizon T ===== *)
Section TwoTPlus2.
  Variable T : nat.
  Hypothesis T_pos : 1 <= T.

  (* the spec's box: 0 = a, 1 = b, 2 .. T + 1 = c_1 .. c_T, T + 2 .. 2T + 1 = d_1 .. d_T, z = d_1.
     F: a -> c_1, c_k -> c_(k+1), c_T held, b and every d_k held.
     G: b -> d_1, d_k -> d_(k+1), d_T -> c_T, a and every c_k held. *)
  Definition fb (x : nat) := match x with 0 => 2 | 1 => 1 | _ => if x <=? T then S x else x end.
  Definition gb (x : nat) := match x with 0 => 0 | 1 => T + 2 | _ =>
    if x <=? T + 1 then x else if x <=? 2 * T then S x else T + 1 end.

  Lemma fb_c : forall x, 2 <= x <= T -> fb x = S x.
  Proof. intros [|[|x]] H; [lia | lia |]. cbn [fb]. destruct (Nat.leb_spec (S (S x)) T); lia. Qed.
  Lemma fb_hold : forall x, T + 1 <= x -> fb x = x.
  Proof. intros [|[|x]] H; [lia | reflexivity |]. cbn [fb]. destruct (Nat.leb_spec (S (S x)) T); lia. Qed.
  Lemma gb_c : forall x, 2 <= x <= T + 1 -> gb x = x.
  Proof. intros [|[|x]] H; [lia | lia |]. cbn [gb]. destruct (Nat.leb_spec (S (S x)) (T + 1)); lia. Qed.
  Lemma gb_d : forall x, T + 2 <= x <= 2 * T -> gb x = S x.
  Proof.
    intros [|[|x]] H; [lia | lia |]. cbn [gb].
    destruct (Nat.leb_spec (S (S x)) (T + 1)); [lia|]. destruct (Nat.leb_spec (S (S x)) (2 * T)); lia.
  Qed.
  Lemma gb_dT : gb (2 * T + 1) = T + 1.
  Proof.
    destruct (2 * T + 1) as [|[|x]] eqn:E; [lia | lia |]. cbn [gb].
    destruct (Nat.leb_spec (S (S x)) (T + 1)); [lia|]. destruct (Nat.leb_spec (S (S x)) (2 * T)); lia.
  Qed.

  Lemma fb_lt : forall x, x < 2 * T + 2 -> fb x < 2 * T + 2.
  Proof.
    intros x H. destruct (Nat.le_gt_cases x 1) as [L|L]; [destruct x as [|[|x]]; cbn [fb]; lia|].
    destruct (Nat.le_gt_cases x T); [rewrite fb_c by lia | rewrite fb_hold by lia]; lia.
  Qed.
  Lemma gb_lt : forall x, x < 2 * T + 2 -> gb x < 2 * T + 2.
  Proof.
    intros x H. destruct (Nat.le_gt_cases x 1) as [L|L]; [destruct x as [|[|x]]; cbn [gb]; lia|].
    destruct (Nat.le_gt_cases x (T + 1)); [rewrite gb_c by lia; lia|].
    destruct (Nat.le_gt_cases x (2 * T)); [rewrite gb_d by lia; lia|].
    replace x with (2 * T + 1) by lia. rewrite gb_dT. lia.
  Qed.

  (* commuting, on every number *)
  Lemma fb_gb : forall x, x < 2 * T + 2 -> fb (gb x) = gb (fb x).
  Proof.
    intros x H. destruct (Nat.le_gt_cases x 1) as [L|L].
    - destruct x as [|[|x]]; [| |lia].
      + change (gb 0) with 0. change (fb 0) with 2. rewrite gb_c by lia. reflexivity.
      + change (gb 1) with (T + 2). change (fb 1) with 1. rewrite fb_hold by lia. reflexivity.
    - destruct (Nat.le_gt_cases x T); [rewrite gb_c, fb_c, gb_c by lia; reflexivity|].
      destruct (Nat.le_gt_cases x (T + 1)); [rewrite gb_c, fb_hold, gb_c by lia; reflexivity|].
      destruct (Nat.le_gt_cases x (2 * T)); [rewrite gb_d, fb_hold, fb_hold, gb_d by lia; reflexivity|].
      replace x with (2 * T + 1) by lia. rewrite gb_dT, fb_hold, fb_hold, gb_dT by lia. reflexivity.
  Qed.

  Definition St2 := {x : nat | x < 2 * T + 2}.
  Lemma sig_eq2 : forall s s' : St2, proj1_sig s = proj1_sig s' -> s = s'.
  Proof. intros [x p] [y q]; simpl; intros E; subst y; f_equal; apply Peano_dec.le_unique. Qed.
  Definition F2 (s : St2) : St2 := exist _ (fb (proj1_sig s)) (fb_lt _ (proj2_sig s)).
  Definition G2 (s : St2) : St2 := exist _ (gb (proj1_sig s)) (gb_lt _ (proj2_sig s)).
  Definition rd2 (s : St2) := rdn (proj1_sig s).
  Lemma l0 : 0 < 2 * T + 2. Proof. lia. Qed.
  Lemma l1 : 1 < 2 * T + 2. Proof. lia. Qed.
  Lemma lz : T + 2 < 2 * T + 2. Proof. lia. Qed.
  Definition a2 : St2 := exist _ 0 l0.
  Definition b2 : St2 := exist _ 1 l1.
  Definition z2 : St2 := exist _ (T + 2) lz.
  Definition mk2 (x : nat) : St2 := match lt_dec x (2 * T + 2) with left p => exist _ x p | right _ => a2 end.
  Lemma mk2_proj : forall x, x < 2 * T + 2 -> proj1_sig (mk2 x) = x.
  Proof. intros x H. unfold mk2. destruct (lt_dec x (2 * T + 2)); [reflexivity | lia]. Qed.
  Definition all2 : list St2 := map mk2 (seq 0 (2 * T + 2)).

  Lemma fb_read : forall x, rdn (fb x) = if Nat.eqb (rdn x) 1 then 0 else rdn x.
  Proof.
    intros x. destruct (Nat.le_gt_cases x 1) as [L|L]; [destruct x as [|[|x]]; [reflexivity | reflexivity | lia]|].
    rewrite (rdn_big x) by lia. destruct (Nat.le_gt_cases x T); [rewrite fb_c | rewrite fb_hold]; try lia;
      rewrite rdn_big by lia; reflexivity.
  Qed.
  Lemma gb_read : forall x, x < 2 * T + 2 -> rdn (gb x) = if Nat.eqb (rdn x) 2 then 0 else rdn x.
  Proof.
    intros x H. destruct (Nat.le_gt_cases x 1) as [L|L];
      [destruct x as [|[|x]]; [reflexivity | cbn [gb]; rewrite rdn_big by lia; reflexivity | lia]|].
    rewrite (rdn_big x) by lia.
    destruct (Nat.le_gt_cases x (T + 1)); [rewrite gb_c by lia; rewrite rdn_big by lia; reflexivity|].
    destruct (Nat.le_gt_cases x (2 * T)); [rewrite gb_d by lia; rewrite rdn_big by lia; reflexivity|].
    replace x with (2 * T + 1) by lia. rewrite gb_dT. rewrite rdn_big by lia. reflexivity.
  Qed.

  (* where a state reached in t pulls can be *)
  Definition shape (t x : nat) := x <= 1 \/ (2 <= x <= T + 1 /\ x <= t + 1) \/ (T + 2 <= x <= 2 * T + 1 /\ x <= T + 2 + t).

  Lemma reach_shape : forall t s, reach St2 F2 G2 z2 a2 b2 t s -> shape t (proj1_sig s).
  Proof.
    intros t s R. unfold shape. induction R; cbn [proj1_sig z2 a2 b2] in *; try lia.
    - destruct x as [x p]; cbn [proj1_sig F2] in *.
      destruct (Nat.le_gt_cases x 1) as [L|L]; [destruct x as [|[|x]]; cbn [fb]; lia|].
      destruct (Nat.le_gt_cases x T); [rewrite fb_c by lia | rewrite fb_hold by lia]; lia.
    - destruct x as [x p]; cbn [proj1_sig G2] in *.
      destruct (Nat.le_gt_cases x 1) as [L|L]; [destruct x as [|[|x]]; cbn [gb]; lia|].
      destruct (Nat.le_gt_cases x (T + 1)); [rewrite gb_c by lia; lia|].
      destruct (Nat.le_gt_cases x (2 * T)); [rewrite gb_d by lia; lia|].
      replace x with (2 * T + 1) in * by lia. rewrite gb_dT. lia.
  Qed.

  Lemma fb_inj_low : forall x y, shape (T - 1) x -> shape (T - 1) y -> fb x = fb y -> x = y.
  Proof.
    assert (V : forall x, shape (T - 1) x -> fb x = x + 1 /\ 2 <= x <= T \/ fb x = x /\ (x = 1 \/ T + 2 <= x) \/ x = 0 /\ fb x = 2).
    { intros x Hx. unfold shape in Hx. destruct (Nat.le_gt_cases x 1) as [L|L].
      - destruct x as [|[|x]]; cbn [fb]; lia.
      - destruct (Nat.le_gt_cases x T); [rewrite fb_c by lia | rewrite fb_hold by lia]; lia. }
    intros x y Hx Hy E. destruct (V x Hx) as [[A B]|[[A B]|[A B]]], (V y Hy) as [[C D]|[[C D]|[C D]]]; lia.
  Qed.
  Lemma gb_inj_low : forall x y, shape (T - 1) x -> shape (T - 1) y -> gb x = gb y -> x = y.
  Proof.
    assert (V : forall x, shape (T - 1) x ->
      (x = 0 /\ gb x = 0) \/ (x = 1 /\ gb x = T + 2) \/ (2 <= x <= T /\ gb x = x) \/
      (T + 2 <= x <= 2 * T /\ gb x = S x) \/ (x = 2 * T + 1 /\ gb x = T + 1)).
    { intros x Hx. unfold shape in Hx. destruct (Nat.le_gt_cases x 1) as [L|L].
      - destruct x as [|[|x]]; cbn [gb]; lia.
      - destruct (Nat.le_gt_cases x (T + 1)); [rewrite gb_c by lia; lia|].
        destruct (Nat.le_gt_cases x (2 * T)); [rewrite gb_d by lia; lia|].
        replace x with (2 * T + 1) by lia. rewrite gb_dT. lia. }
    intros x y Hx Hy E.
    destruct (V x Hx) as [[A B]|[[A B]|[[A B]|[[A B]|[A B]]]]], (V y Hy) as [[C D]|[[C D]|[[C D]|[[C D]|[C D]]]]]; lia.
  Qed.

  Lemma shape_mono : forall t u x, t <= u -> shape t x -> shape u x.
  Proof. unfold shape; intros; lia. Qed.

  Theorem two_T_plus_2_box :
    (forall s, rd2 (F2 s) = if Nat.eqb (rd2 s) 1 then 0 else rd2 s) /\
    (forall s, rd2 (G2 s) = if Nat.eqb (rd2 s) 2 then 0 else rd2 s) /\
    rd2 z2 = 0 /\ rd2 a2 = 1 /\ rd2 b2 = 2 /\
    (forall s, F2 (G2 s) = G2 (F2 s)) /\
    (forall t u x y, t < T -> u < T -> reach St2 F2 G2 z2 a2 b2 t x -> reach St2 F2 G2 z2 a2 b2 u y -> F2 x = F2 y -> x = y) /\
    (forall t u x y, t < T -> u < T -> reach St2 F2 G2 z2 a2 b2 t x -> reach St2 F2 G2 z2 a2 b2 u y -> G2 x = G2 y -> x = y) /\
    NoDup all2 /\ (forall s, In s all2) /\ length all2 = 2 * T + 2.
  Proof.
    split; [intros s; apply fb_read|]. split; [intros [x p]; apply gb_read; exact p|].
    split; [unfold rd2, z2; cbn [proj1_sig]; apply rdn_big; lia|]. split; [reflexivity|]. split; [reflexivity|].
    split; [intros [x p]; apply sig_eq2; cbn [proj1_sig F2 G2]; apply fb_gb; exact p|].
    split; [|split; [|split; [|split]]].
    - intros t u x y Ht Hu Rx Ry E. apply sig_eq2. apply (f_equal (@proj1_sig _ _)) in E. cbn [proj1_sig F2] in E.
      apply reach_shape in Rx. apply reach_shape in Ry.
      apply fb_inj_low; [apply (shape_mono t) | apply (shape_mono u) |]; auto; lia.
    - intros t u x y Ht Hu Rx Ry E. apply sig_eq2. apply (f_equal (@proj1_sig _ _)) in E. cbn [proj1_sig G2] in E.
      apply reach_shape in Rx. apply reach_shape in Ry.
      apply gb_inj_low; [apply (shape_mono t) | apply (shape_mono u) |]; auto; lia.
    - apply nodup_map_on; [apply seq_NoDup|]. intros x y Hx Hy E.
      apply in_seq in Hx. apply in_seq in Hy.
      rewrite <- (mk2_proj x), <- (mk2_proj y) by lia. rewrite E. reflexivity.
    - intros [x p]. apply in_map_iff. exists x. split; [apply sig_eq2; apply mk2_proj; exact p | apply in_seq; lia].
    - unfold all2. rewrite map_length, seq_length. reflexivity.
  Qed.
End TwoTPlus2.

(* ===== 2. one-to-one forever, without commuting: T + 3 states reached within T pulls ===== *)
(* 0 = a, 1 = b, 2 + n = L_n, z = L_0; F sends a onto L_0 and holds b; G sends b onto L_0 and holds a;
   both send L_n to L_(n+1). *)
Definition fi (x : nat) := match x with 0 => 2 | 1 => 1 | S (S n) => S (S (S n)) end.
Definition gi (x : nat) := match x with 0 => 0 | 1 => 2 | S (S n) => S (S (S n)) end.

Lemma fi_read : forall x, rdn (fi x) = if Nat.eqb (rdn x) 1 then 0 else rdn x.
Proof. intros [|[|x]]; reflexivity. Qed.
Lemma gi_read : forall x, rdn (gi x) = if Nat.eqb (rdn x) 2 then 0 else rdn x.
Proof. intros [|[|x]]; reflexivity. Qed.
Lemma fi_inj : forall x y, fi x = fi y -> x = y.
Proof. intros [|[|x]] [|[|y]] E; simpl in E; lia. Qed.
Lemma gi_inj : forall x y, gi x = gi y -> x = y.
Proof. intros [|[|x]] [|[|y]] E; simpl in E; lia. Qed.

Lemma fi_line : forall k, itM nat fi k 2 = k + 2.
Proof. induction k; simpl; [reflexivity | rewrite IHk; replace (k + 2) with (S (S k)) by lia; reflexivity]. Qed.

Lemma forever_reach_iff : forall T x, reach nat fi gi 2 0 1 T x <-> x <= T + 2.
Proof.
  intros T x. split.
  - intro R. induction R; try lia; destruct x as [|[|x]]; simpl; lia.
  - intro H. destruct x as [|[|x]].
    + apply (reach_mono nat fi gi 2 0 1 0); [lia | apply r_a].
    + apply (reach_mono nat fi gi 2 0 1 0); [lia | apply r_b].
    + replace (S (S x)) with (itM nat fi x 2) by (rewrite fi_line; lia).
      apply (reach_mono nat fi gi 2 0 1 (0 + x)); [lia | apply reach_itF, r_z].
Qed.

Theorem forever_T_plus_3_box : forall T,
    (forall x y, fi x = fi y -> x = y) /\ (forall x y, gi x = gi y -> x = y) /\
    (forall x, rdn (fi x) = if Nat.eqb (rdn x) 1 then 0 else rdn x) /\
    (forall x, rdn (gi x) = if Nat.eqb (rdn x) 2 then 0 else rdn x) /\
    rdn 2 = 0 /\ rdn 0 = 1 /\ rdn 1 = 2 /\
    NoDup (seq 0 (T + 3)) /\ length (seq 0 (T + 3)) = T + 3 /\
    (forall x, reach nat fi gi 2 0 1 T x <-> In x (seq 0 (T + 3))) /\
    fi (gi 0) <> gi (fi 0).
Proof.
  intro T. split; [exact fi_inj|]. split; [exact gi_inj|]. split; [exact fi_read|]. split; [exact gi_read|].
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  split; [apply seq_NoDup|]. split; [apply seq_length|]. split.
  - intro x. rewrite forever_reach_iff, in_seq. lia.
  - simpl. discriminate.
Qed.

(* ===== 3. one-to-one forever and commuting: two endless arms, 2T + 3 states reached within T pulls ===== *)
Inductive arm := A (n : nat) | B (n : nat).
Definition Fa (s : arm) := match s with A n => A (S n) | B n => B n end.
Definition Ga (s : arm) := match s with A n => A n | B n => B (S n) end.
Definition rda (s : arm) := match s with A 0 => 1 | B 0 => 2 | _ => 0 end.

Lemma Fa_read : forall s, rda (Fa s) = if Nat.eqb (rda s) 1 then 0 else rda s.
Proof. intros [[|n]|[|n]]; reflexivity. Qed.
Lemma Ga_read : forall s, rda (Ga s) = if Nat.eqb (rda s) 2 then 0 else rda s.
Proof. intros [[|n]|[|n]]; reflexivity. Qed.
Lemma Fa_inj : forall x y, Fa x = Fa y -> x = y.
Proof. intros [m|m] [n|n] E; simpl in E; inversion E; reflexivity. Qed.
Lemma Ga_inj : forall x y, Ga x = Ga y -> x = y.
Proof. intros [m|m] [n|n] E; simpl in E; inversion E; reflexivity. Qed.
Lemma arms_commute : forall s, Fa (Ga s) = Ga (Fa s).
Proof. intros [n|n]; reflexivity. Qed.

Definition arms (T : nat) := map A (seq 0 (T + 1)) ++ map B (seq 0 (T + 2)).

Lemma Fa_line : forall k, itM arm Fa k (A 0) = A k.
Proof. induction k; simpl; [reflexivity | rewrite IHk; reflexivity]. Qed.
Lemma Ga_line : forall k, itM arm Ga k (B 1) = B (S k).
Proof. induction k; simpl; [reflexivity | rewrite IHk; reflexivity]. Qed.

Lemma arms_reach_iff : forall T s, reach arm Fa Ga (B 1) (A 0) (B 0) T s <->
    match s with A i => i <= T | B j => j <= T + 1 end.
Proof.
  intros T s. split.
  - intro R. induction R; try lia; destruct x as [i|j]; simpl in *; lia.
  - destruct s as [i|j]; intro H.
    + replace (A i) with (itM arm Fa i (A 0)) by apply Fa_line. apply (reach_mono arm Fa Ga (B 1) (A 0) (B 0) (0 + i)); [lia | apply reach_itF, r_a].
    + destruct j as [|j].
      * apply (reach_mono arm Fa Ga (B 1) (A 0) (B 0) 0); [lia | apply r_b].
      * replace (B (S j)) with (itM arm Ga j (B 1)) by apply Ga_line. apply (reach_mono arm Fa Ga (B 1) (A 0) (B 0) (0 + j)); [lia | apply reach_itG, r_z].
Qed.

Theorem forever_commuting_2T_plus_3_box : forall T,
    (forall x y, Fa x = Fa y -> x = y) /\ (forall x y, Ga x = Ga y -> x = y) /\
    (forall s, Fa (Ga s) = Ga (Fa s)) /\
    (forall s, rda (Fa s) = if Nat.eqb (rda s) 1 then 0 else rda s) /\
    (forall s, rda (Ga s) = if Nat.eqb (rda s) 2 then 0 else rda s) /\
    rda (B 1) = 0 /\ rda (A 0) = 1 /\ rda (B 0) = 2 /\
    NoDup (arms T) /\ length (arms T) = 2 * T + 3 /\
    (forall s, reach arm Fa Ga (B 1) (A 0) (B 0) T s <-> In s (arms T)).
Proof.
  intro T. split; [exact Fa_inj|]. split; [exact Ga_inj|]. split; [exact arms_commute|].
  split; [exact Fa_read|]. split; [exact Ga_read|].
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [|split].
  - unfold arms. apply nodup_app.
    + apply nodup_map_on; [apply seq_NoDup | intros i j _ _ E; inversion E; reflexivity].
    + apply nodup_map_on; [apply seq_NoDup | intros i j _ _ E; inversion E; reflexivity].
    + intros s H1 H2. apply in_map_iff in H1 as [i [E1 _]]. apply in_map_iff in H2 as [j [E2 _]].
      subst s. discriminate.
  - unfold arms. rewrite app_length, !map_length, !seq_length. lia.
  - intro s. rewrite arms_reach_iff. unfold arms. rewrite in_app_iff, !in_map_iff. split.
    + destruct s as [i|j]; intro H; [left | right]; eexists; split; try reflexivity; apply in_seq; lia.
    + intros [[i [E H]]|[j [E H]]]; subst s; apply in_seq in H; lia.
Qed.

Print Assumptions T_plus_3_box.
Print Assumptions T_plus_3_box_does_not_commute.
Print Assumptions two_T_plus_2_box.
Print Assumptions forever_T_plus_3_box.
Print Assumptions forever_commuting_2T_plus_3_box.
