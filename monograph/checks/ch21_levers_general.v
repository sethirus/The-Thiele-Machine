(* SCOPE NOTE: standalone proof scope. A short check written beside the book: it states its own
   machine, prices and conditions as hypotheses and uses only the Coq standard library, so it
   does not import the foundation chain. *)
(* Two levers, without the simple-case condition. Standalone: Coq standard library only.

   Tabletop values 0, 1, 2. The first lever F wipes 1 to 0, the second lever G wipes 2 to 0, and each
   keeps the other readings. Starts z, a, b read 0, 1, 2. reach t x: x is reached from a start by at
   most t pulls. The promise through horizon T: each lever keeps apart every two states reached in
   fewer than T pulls.

   Results, for every T >= 1:
   With a two-cycle above 1 and F fixing b, swap_horizon gives the 3T + 2 lower bound.
   SwapBox.swap_box gives the matching closed finite table, including the reach promise.
   1. idle_lever_moves_a / idle_lever_moves_b. If the second lever moves the start above 1 (G a <> a),
      or the first lever moves the start above 2 (F b <> b), then T pulls reach at least 2T + 3
      different states. No commuting is used.
   2. commuting_levers_reach_2T_plus_2. If F (G x) = G (F x) at every state reached in fewer than T
      pulls, then T pulls reach at least 2T + 2 different states. Nothing is assumed about G a or F b.
   1b. levers_reach_T_plus_3. With the first lever's promise alone, T pulls reach at least T + 3 different
      states (the count of ch21_levers.v, levers_need_T_plus_3, made about the reached states).
   2b. small_box_holds_starts. A box with at most 2T + 2 states has G a = a and F b = b, commuting or not:
      only the simple case can reach 2T + 2.
   3. commuting_forever_reach_2T_plus_3. If both levers are one-to-one on every state and commute
      on every state, then T pulls reach at least 2T + 3 different states. Nothing is assumed about
      G a or F b. *)
From Coq Require Import List Arith Lia.
Import ListNotations.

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

(* ---------- one lever M that wipes the value v to 0 ---------- *)
Section OneLever.
  Variable St : Type.
  Variable M : St -> St.
  Variable rd : St -> nat.
  Variable v : nat.
  Hypothesis v_pos : v <> 0.
  Hypothesis M_read : forall x, rd (M x) = if Nat.eqb (rd x) v then 0 else rd x.
  Variable reach : nat -> St -> Prop.
  Hypothesis reach_stay : forall t x, reach t x -> reach (S t) x.
  Hypothesis reach_M : forall t x, reach t x -> reach (S t) (M x).
  Variable H : nat.
  Hypothesis promise : forall t u x y, t < H -> u < H -> reach t x -> reach u y -> M x = M y -> x = y.

  Fixpoint itM (k : nat) (x : St) := match k with 0 => x | S j => M (itM j x) end.

  Lemma reach_mono : forall t u x, t <= u -> reach t x -> reach u x.
  Proof. intros t u x L. induction L; auto. Qed.

  Lemma reach_itM : forall k t x, reach t x -> reach (t + k) (itM k x).
  Proof. induction k; intros t x R; simpl; [rewrite Nat.add_0_r; exact R | rewrite Nat.add_succ_r; apply reach_M; auto]. Qed.

  Lemma itM_add : forall m n x, itM m (itM n x) = itM (m + n) x.
  Proof. induction m; intros; simpl; [reflexivity | rewrite IHm; reflexivity]. Qed.

  (* from a state reading v or 0, every later state on the lever's own path reads 0 *)
  Lemma rd_itM : forall k x, 0 < k -> rd x = v \/ rd x = 0 -> rd (itM k x) = 0.
  Proof.
    induction k as [|k IH]; intros x Hk Hx; [lia|]. simpl. rewrite M_read.
    destruct k as [|k].
    - simpl. destruct Hx as [E|E]; rewrite E.
      + rewrite Nat.eqb_refl. reflexivity.
      + destruct (Nat.eqb 0 v) eqn:Q; [apply Nat.eqb_eq in Q; congruence | reflexivity].
    - rewrite (IH x) by (auto; lia).
      destruct (Nat.eqb 0 v) eqn:Q; [apply Nat.eqb_eq in Q; congruence | reflexivity].
  Qed.

  (* walking back *)
  Lemma walk : forall i j x y t u, reach t x -> reach u y -> t + i <= H -> u + j <= H -> i <= j ->
      itM i x = itM j y -> x = itM (j - i) y.
  Proof.
    induction i as [|i IH]; intros j x y t u Rx Ry Hti Huj Hij E.
    - simpl in E. rewrite Nat.sub_0_r. exact E.
    - destruct j as [|j]; [lia|]. simpl in E.
      apply (promise (t + i) (u + j)) in E; try lia; try (apply reach_itM; assumption).
      replace (S j - S i) with (j - i) by lia. apply (IH j x y t u); auto; lia.
  Qed.

  (* two paths of the lever, the first from a state reading v: they agree only at equal steps from
     one and the same state *)
  Lemma sep_le : forall i j x y t u, reach t x -> reach u y -> t + i <= H -> u + j <= H -> i <= j ->
      rd x = v -> rd y = v \/ rd y = 0 -> itM i x = itM j y -> i = j /\ x = y.
  Proof.
    intros i j x y t u Rx Ry Hti Huj Hij Vx Vy E.
    apply (walk i j x y t u) in E; auto.
    destruct (Nat.eq_dec i j) as [Q|Q].
    - subst j. rewrite Nat.sub_diag in E. simpl in E. auto.
    - exfalso. assert (R : rd (itM (j - i) y) = 0) by (apply rd_itM; [lia | exact Vy]).
      rewrite <- E, Vx in R. exact (v_pos R).
  Qed.

  Lemma chain_nodup : forall x t n, reach t x -> rd x = v -> t + n <= H ->
      NoDup (map (fun k => itM k x) (seq 1 n)).
  Proof.
    intros x t n Rx Vx Hn. apply nodup_map_on; [apply seq_NoDup|]. intros i j Hi Hj E.
    apply in_seq in Hi. apply in_seq in Hj.
    destruct (le_lt_dec i j) as [L|L].
    - apply (sep_le i j x x t t) in E; auto; lia.
    - symmetry in E. apply (sep_le j i x x t t) in E; auto; lia.
  Qed.

  (* A second state s' reading v, reached in one pull. Then H pulls reach 2H + 2 different states
     reading v or 0: s, s', H pulls from z, H states from s, H - 1 states from s'. *)
  Variables z s s' : St.
  Hypothesis rz : rd z = 0.
  Hypothesis rs : rd s = v.
  Hypothesis rs' : rd s' = v.
  Hypothesis s_ne : s <> s'.
  Hypothesis reach_z : reach 0 z.
  Hypothesis reach_s : reach 0 s.
  Hypothesis reach_s' : reach 1 s'.
  Hypothesis H_pos : 1 <= H.

  Definition moved : list St :=
    s :: s' :: itM H z :: map (fun k => itM k s) (seq 1 H) ++ map (fun k => itM k s') (seq 1 (H - 1)).

  Lemma moved_length : length moved = 2 * H + 2.
  Proof. unfold moved. simpl. rewrite app_length, !map_length, !seq_length. lia. Qed.

  Lemma in_chain : forall x n y, In y (map (fun k => itM k x) (seq 1 n)) -> exists i, 1 <= i <= n /\ y = itM i x.
  Proof. intros x n y Hy. apply in_map_iff in Hy as [i [E Hi]]. apply in_seq in Hi. exists i. split; [lia | auto]. Qed.

  Lemma moved_reach : forall x, In x moved -> reach H x.
  Proof.
    intros x [E|[E|[E|E]]]; try subst x.
    - apply (reach_mono 0); [lia | exact reach_s].
    - apply (reach_mono 1); [lia | exact reach_s'].
    - replace H with (0 + H) at 1 by lia. apply reach_itM. exact reach_z.
    - apply in_app_or in E as [E|E]; apply in_chain in E as [i [Hi ->]].
      + apply (reach_mono (0 + i)); [lia | apply reach_itM; exact reach_s].
      + apply (reach_mono (1 + i)); [lia | apply reach_itM; exact reach_s'].
  Qed.

  Lemma moved_rd : forall x, In x moved -> rd x = v \/ rd x = 0.
  Proof.
    intros x [E|[E|[E|E]]]; try subst x; auto.
    - right. apply rd_itM; [lia | auto].
    - right. apply in_app_or in E as [E|E]; apply in_chain in E as [i [Hi ->]]; apply rd_itM; auto; lia.
  Qed.

  Lemma moved_nodup : NoDup moved.
  Proof.
    assert (Z0 : forall x, rd x = 0 -> x <> s /\ x <> s').
    { intros x R; split; intro E; subst x; [rewrite rs in R | rewrite rs' in R]; exact (v_pos R). }
    assert (C0 : forall x, In x (map (fun k => itM k s) (seq 1 H) ++ map (fun k => itM k s') (seq 1 (H - 1))) -> rd x = 0).
    { intros x E. apply in_app_or in E as [E|E]; apply in_chain in E as [i [Hi ->]]; apply rd_itM; auto; lia. }
    assert (RZ : rd (itM H z) = 0) by (apply rd_itM; [lia | auto]).
    unfold moved. constructor; [|constructor; [|constructor]].
    - intros [E|[E|E]].
      + exact (s_ne (eq_sym E)).
      + destruct (Z0 _ RZ) as [N _]. exact (N E).
      + destruct (Z0 _ (C0 _ E)) as [N _]. apply N. reflexivity.
    - intros [E|E].
      + destruct (Z0 _ RZ) as [_ N]. exact (N E).
      + destruct (Z0 _ (C0 _ E)) as [_ N]. apply N. reflexivity.
    - intro E. apply in_app_or in E as [E|E]; apply in_chain in E as [i [Hi E]]; symmetry in E.
      + apply (sep_le i H s z 0 0) in E; auto; try lia. destruct E as [_ E]. rewrite E, rz in rs. exact (v_pos (eq_sym rs)).
      + apply (sep_le i H s' z 1 0) in E; auto; lia.
    - apply nodup_app.
      + apply (chain_nodup s 0); auto.
      + apply (chain_nodup s' 1); auto. lia.
      + intros x E1 E2. apply in_chain in E1 as [i [Hi E1]]. apply in_chain in E2 as [j [Hj E2]].
        rewrite E1 in E2. destruct (le_lt_dec i j) as [L|L].
        * apply (sep_le i j s s' 0 1) in E2; auto; try lia. destruct E2 as [_ E2]. exact (s_ne E2).
        * symmetry in E2. apply (sep_le j i s' s 1 0) in E2; auto; try lia.
  Qed.
End OneLever.

(* ---------- the two-lever box ---------- *)
Section Levers.
  Variable St : Type.
  Hypothesis eq_dec : forall x y : St, {x = y} + {x <> y}.
  Variables F G : St -> St.
  Variable rd : St -> nat.
  Hypothesis F_read : forall x, rd (F x) = if Nat.eqb (rd x) 1 then 0 else rd x.
  Hypothesis G_read : forall x, rd (G x) = if Nat.eqb (rd x) 2 then 0 else rd x.
  Variables z a b : St.
  Hypothesis rz : rd z = 0.
  Hypothesis ra : rd a = 1.
  Hypothesis rb : rd b = 2.
  Variable T : nat.
  Hypothesis T_pos : 1 <= T.

  Inductive reach : nat -> St -> Prop :=
  | r_z : reach 0 z | r_a : reach 0 a | r_b : reach 0 b
  | r_stay : forall t x, reach t x -> reach (S t) x
  | r_F : forall t x, reach t x -> reach (S t) (F x)
  | r_G : forall t x, reach t x -> reach (S t) (G x).

  Notation itF := (itM St F).
  Notation itG := (itM St G).
  Definition chainF := map (fun k => itF k a) (seq 1 T).
  Definition chainG := map (fun k => itG k b) (seq 1 T).

  Lemma rmono : forall t u x, t <= u -> reach t x -> reach u x.
  Proof. exact (reach_mono St reach r_stay). Qed.
  Lemma ritF : forall k t x, reach t x -> reach (t + k) (itF k x).
  Proof. exact (reach_itM St F reach r_F). Qed.
  Lemma ritG : forall k t x, reach t x -> reach (t + k) (itG k x).
  Proof. exact (reach_itM St G reach r_G). Qed.
  Lemma one_ne : 1 <> 0. Proof. discriminate. Qed.
  Lemma two_ne : 2 <> 0. Proof. discriminate. Qed.

  Lemma in_chainF : forall x, In x chainF -> exists i, 1 <= i <= T /\ x = itF i a.
  Proof. intros x Hx. apply in_map_iff in Hx as [i [E Hi]]. apply in_seq in Hi. exists i. split; [lia | auto]. Qed.
  Lemma in_chainG : forall x, In x chainG -> exists i, 1 <= i <= T /\ x = itG i b.
  Proof. intros x Hx. apply in_map_iff in Hx as [i [E Hi]]. apply in_seq in Hi. exists i. split; [lia | auto]. Qed.
  Lemma rd_chainF : forall x, In x chainF -> rd x = 0.
  Proof. intros x Hx. destruct (in_chainF x Hx) as [i [Hi ->]]. apply (rd_itM St F rd 1 one_ne F_read); auto; lia. Qed.
  Lemma rd_chainG : forall x, In x chainG -> rd x = 0.
  Proof. intros x Hx. destruct (in_chainG x Hx) as [i [Hi ->]]. apply (rd_itM St G rd 2 two_ne G_read); auto; lia. Qed.
  Lemma reach_chainF : forall x, In x chainF -> reach T x.
  Proof. intros x Hx. destruct (in_chainF x Hx) as [i [Hi ->]]. apply (rmono (0 + i)); [lia | apply ritF, r_a]. Qed.
  Lemma reach_chainG : forall x, In x chainG -> reach T x.
  Proof. intros x Hx. destruct (in_chainG x Hx) as [i [Hi ->]]. apply (rmono (0 + i)); [lia | apply ritG, r_b]. Qed.

  (* ===== 1. an idle lever that moves a start: 2T + 3, with no commuting ===== *)
  Section Horizon.
    Hypothesis F_promise : forall t u x y, t < T -> u < T -> reach t x -> reach u y -> F x = F y -> x = y.
    Hypothesis G_promise : forall t u x y, t < T -> u < T -> reach t x -> reach u y -> G x = G y -> x = y.

    Theorem idle_places_a : G a <> a ->
      let l := b :: moved St F T z a (G a) in
      NoDup l /\ length l = 2 * T + 3 /\ forall x, In x l -> reach T x.
    Proof.
      intro Ne.
      assert (ra' : rd (G a) = 1) by (rewrite G_read, ra; reflexivity).
      assert (Ne' : a <> G a) by (intro E; apply Ne; symmetry; exact E).
      assert (R1 : reach 1 (G a)) by (apply r_G, r_a).
      pose proof (moved_nodup St F rd 1 one_ne F_read reach r_F T F_promise z a (G a) rz ra ra' Ne' r_z r_a R1 T_pos) as ND.
      pose proof (moved_length St F rd 1 one_ne T z a (G a) rz ra ra' T_pos) as LEN.
      pose proof (moved_reach St F rd 1 one_ne reach r_stay r_F T z a (G a) rz ra ra' r_z r_a R1 T_pos) as RE.
      pose proof (moved_rd St F rd 1 one_ne F_read T z a (G a) rz ra ra' T_pos) as RD.
      cbn zeta. split; [|split].
      - constructor; [|exact ND]. intro E. destruct (RD b E) as [Q|Q]; rewrite rb in Q; discriminate.
      - cbn [length]. rewrite LEN. lia.
      - intros x [E|E]; [subst x; apply (rmono 0); [lia | exact r_b] | exact (RE x E)].
    Qed.

    Theorem idle_lever_moves_a : G a <> a ->
      exists l, NoDup l /\ length l = 2 * T + 3 /\ forall x, In x l -> reach T x.
    Proof. intro Ne. exists (b :: moved St F T z a (G a)). exact (idle_places_a Ne). Qed.

    Theorem idle_places_b : F b <> b ->
      let l := a :: moved St G T z b (F b) in
      NoDup l /\ length l = 2 * T + 3 /\ forall x, In x l -> reach T x.
    Proof.
      intro Ne.
      assert (rb' : rd (F b) = 2) by (rewrite F_read, rb; reflexivity).
      assert (Ne' : b <> F b) by (intro E; apply Ne; symmetry; exact E).
      assert (R1 : reach 1 (F b)) by (apply r_F, r_b).
      pose proof (moved_nodup St G rd 2 two_ne G_read reach r_G T G_promise z b (F b) rz rb rb' Ne' r_z r_b R1 T_pos) as ND.
      pose proof (moved_length St G rd 2 two_ne T z b (F b) rz rb rb' T_pos) as LEN.
      pose proof (moved_reach St G rd 2 two_ne reach r_stay r_G T z b (F b) rz rb rb' r_z r_b R1 T_pos) as RE.
      pose proof (moved_rd St G rd 2 two_ne G_read T z b (F b) rz rb rb' T_pos) as RD.
      cbn zeta. split; [|split].
      - constructor; [|exact ND]. intro E. destruct (RD a E) as [Q|Q]; rewrite ra in Q; discriminate.
      - cbn [length]. rewrite LEN. lia.
      - intros x [E|E]; [subst x; apply (rmono 0); [lia | exact r_a] | exact (RE x E)].
    Qed.

    Theorem idle_lever_moves_b : F b <> b ->
      exists l, NoDup l /\ length l = 2 * T + 3 /\ forall x, In x l -> reach T x.
    Proof. intro Ne. exists (a :: moved St G T z b (F b)). exact (idle_places_b Ne). Qed.

    (* T + 3 counted inside R_T (the bound of ch21_levers.v, levers_need_T_plus_3, stated for the
       reached states, so that it also speaks about endless boxes) *)
    Definition extraF : St := if In_dec eq_dec z chainF then itF T z else z.

    Theorem levers_reach_T_plus_3 : exists l, NoDup l /\ length l = T + 3 /\ forall x, In x l -> reach T x.
    Proof.
      assert (NF : NoDup chainF) by (apply (chain_nodup St F rd 1 one_ne F_read reach r_F T F_promise a 0); auto using r_a).
      assert (EZ : rd extraF = 0).
      { unfold extraF. destruct (In_dec eq_dec z chainF); [apply (rd_itM St F rd 1 one_ne F_read); auto; lia | exact rz]. }
      assert (ER : reach T extraF).
      { unfold extraF. destruct (In_dec eq_dec z chainF);
          [replace T with (0 + T) at 1 by lia; apply ritF, r_z | apply (rmono 0); [lia | exact r_z]]. }
      assert (EO : ~ In extraF chainF).
      { unfold extraF. destruct (In_dec eq_dec z chainF) as [Hz | Hz]; [|exact Hz].
        intro E. destruct (in_chainF _ E) as [j [Hj Ej]]. symmetry in Ej.
        apply (sep_le St F rd 1 one_ne F_read reach r_F T F_promise j T a z 0 0) in Ej; auto using r_a, r_z; try lia.
        destruct Ej as [_ Ej]. rewrite Ej, rz in ra. discriminate. }
      exists (a :: b :: extraF :: chainF). split; [|split].
      - constructor; [|constructor; [|constructor]].
        + intros [E|[E|E]]; [rewrite <- E, rb in ra; discriminate | rewrite E, ra in EZ; discriminate |].
          pose proof (rd_chainF a E) as R. rewrite ra in R. discriminate.
        + intros [E|E]; [rewrite E, rb in EZ; discriminate |].
          pose proof (rd_chainF b E) as R. rewrite rb in R. discriminate.
        + exact EO.
        + exact NF.
      - simpl. unfold chainF. rewrite map_length, seq_length. lia.
      - intros x [E|[E|[E|E]]]; try subst x.
        + apply (rmono 0); [lia | exact r_a].
        + apply (rmono 0); [lia | exact r_b].
        + exact ER.
        + exact (reach_chainF x E).
    Qed.

    (* a box with at most 2T + 2 states has both idle levers holding the other start still,
       commuting or not *)
    Corollary small_box_holds_starts : forall all : list St, NoDup all -> (forall x, In x all) ->
        length all <= 2 * T + 2 -> G a = a /\ F b = b.
    Proof.
      intros all Hall Hin Hlen.
      destruct (eq_dec (G a) a) as [Ga | Ga]; [destruct (eq_dec (F b) b) as [Fb | Fb]; [auto|] |].
      - exfalso. destruct (idle_lever_moves_b Fb) as [l [ND [LEN _]]].
        pose proof (NoDup_incl_length ND (fun x _ => Hin x)). lia.
      - exfalso. destruct (idle_lever_moves_a Ga) as [l [ND [LEN _]]].
        pose proof (NoDup_incl_length ND (fun x _ => Hin x)). lia.
    Qed.

    (* ===== 2. commuting levers through horizon T: 2T + 2, with no condition on G a or F b ===== *)
    Hypothesis commute : forall t x, t < T -> reach t x -> F (G x) = G (F x).

    Section Simple.
      Hypothesis G_holds_a : G a = a.
      Hypothesis F_holds_b : F b = b.

      Lemma G_holds_chainF : forall k, k <= T -> G (itF k a) = itF k a.
      Proof.
        induction k as [|k IH]; intro Hk; simpl; [exact G_holds_a|].
        rewrite <- (commute k) by (try lia; replace k with (0 + k) at 1 by lia; apply ritF, r_a).
        rewrite IH by lia. reflexivity.
      Qed.
      Lemma F_holds_chainG : forall k, k <= T -> F (itG k b) = itG k b.
      Proof.
        induction k as [|k IH]; intro Hk; simpl; [exact F_holds_b|].
        rewrite (commute k) by (try lia; replace k with (0 + k) at 1 by lia; apply ritG, r_b).
        rewrite IH by lia. reflexivity.
      Qed.

      Lemma stepF_moves : forall i, i < T -> itF (S i) a <> itF i a.
      Proof.
        intros i Hi E. symmetry in E.
        apply (sep_le St F rd 1 one_ne F_read reach r_F T F_promise i (S i) a a 0 0) in E; auto using r_a; try lia.
      Qed.
      Lemma stepG_moves : forall i, i < T -> itG (S i) b <> itG i b.
      Proof.
        intros i Hi E. symmetry in E.
        apply (sep_le St G rd 2 two_ne G_read reach r_G T G_promise i (S i) b b 0 0) in E; auto using r_b; try lia.
      Qed.

      Lemma chains_meet_only_at_ends : forall i j, 1 <= i <= T -> 1 <= j <= T -> itF i a = itG j b -> i = T /\ j = T.
      Proof.
        intros i j Hi Hj E. split.
        - destruct (Nat.eq_dec i T) as [|N]; [assumption|]. exfalso.
          apply (stepF_moves i); [lia|]. simpl. rewrite E. apply F_holds_chainG. lia.
        - destruct (Nat.eq_dec j T) as [|N]; [assumption|]. exfalso.
          apply (stepG_moves j); [lia|]. simpl. rewrite <- E. apply G_holds_chainF. lia.
      Qed.

      Lemma z_off_chainF_when_shared : itF T a = itG T b -> ~ In z chainF.
      Proof.
        intros Sh Hz. destruct (in_chainF _ Hz) as [i [Hi Ei]].
        assert (Fc : F (itF T a) = itF T a) by (rewrite Sh; apply F_holds_chainG; lia).
        assert (Ec : itF (T - i) z = itF T a) by (rewrite Ei, itM_add; f_equal; lia).
        assert (Land : F (itF (T - 1) a) = F (itF T a)).
        { rewrite Fc. replace T with (S (T - 1)) at 2 by lia. reflexivity. }
        apply (F_promise (0 + (T - 1)) (0 + (T - i))) in Land; try lia;
          [| apply ritF; exact r_a | rewrite <- Ec; apply ritF; exact r_z].
        apply (stepF_moves (T - 1)); [lia|]. replace (S (T - 1)) with T by lia. symmetry. exact Land.
      Qed.
      Lemma z_off_chainG_when_shared : itF T a = itG T b -> ~ In z chainG.
      Proof.
        intros Sh Hz. destruct (in_chainG _ Hz) as [i [Hi Ei]].
        assert (Gc : G (itG T b) = itG T b) by (rewrite <- Sh; apply G_holds_chainF; lia).
        assert (Ec : itG (T - i) z = itG T b) by (rewrite Ei, itM_add; f_equal; lia).
        assert (Land : G (itG (T - 1) b) = G (itG T b)).
        { rewrite Gc. replace T with (S (T - 1)) at 2 by lia. reflexivity. }
        apply (G_promise (0 + (T - 1)) (0 + (T - i))) in Land; try lia;
          [| apply ritG; exact r_b | rewrite <- Ec; apply ritG; exact r_z].
        apply (stepG_moves (T - 1)); [lia|]. replace (S (T - 1)) with T by lia. symmetry. exact Land.
      Qed.

      Definition chainG_short := map (fun k => itG k b) (seq 1 (T - 1)).
      Lemma chainG_short_sub : forall x, In x chainG_short -> exists j, 1 <= j < T /\ x = itG j b.
      Proof. intros x Hx. apply in_map_iff in Hx as [j [E Hj]]. apply in_seq in Hj. exists j. split; [lia | auto]. Qed.

      Lemma simple_case : exists l, NoDup l /\ length l = 2 * T + 2 /\ forall x, In x l -> reach T x.
      Proof.
        assert (NF : NoDup chainF) by (apply (chain_nodup St F rd 1 one_ne F_read reach r_F T F_promise a 0); auto using r_a).
        assert (NG : NoDup chainG) by (apply (chain_nodup St G rd 2 two_ne G_read reach r_G T G_promise b 0); auto using r_b).
        assert (NGs : NoDup chainG_short)
          by (apply (chain_nodup St G rd 2 two_ne G_read reach r_G T G_promise b 0); auto using r_b; lia).
        assert (subG : forall x, In x chainG_short -> In x chainG).
        { intros x Hx. destruct (chainG_short_sub x Hx) as [j [Hj ->]]. apply in_map_iff. exists j. split; [reflexivity | apply in_seq; lia]. }
        assert (ab : a <> b) by (intro E; rewrite E, rb in ra; discriminate).
        assert (Za : forall x, rd x = 0 -> a <> x) by (intros x R E; rewrite <- E, ra in R; discriminate).
        assert (Zb : forall x, rd x = 0 -> b <> x) by (intros x R E; rewrite <- E, rb in R; discriminate).
        destruct (eq_dec (itF T a) (itG T b)) as [Sh | NSh].
        - exists (a :: b :: z :: chainF ++ chainG_short). split; [|split].
          + constructor; [|constructor; [|constructor]].
            * intros [E|[E|E]]; [exact (ab (eq_sym E)) | exact (Za z rz (eq_sym E)) |].
              apply in_app_or in E as [E|E]; [exact (Za a (rd_chainF a E) eq_refl) | exact (Za a (rd_chainG a (subG a E)) eq_refl)].
            * intros [E|E]; [exact (Zb z rz (eq_sym E)) |].
              apply in_app_or in E as [E|E]; [exact (Zb b (rd_chainF b E) eq_refl) | exact (Zb b (rd_chainG b (subG b E)) eq_refl)].
            * intro E. apply in_app_or in E as [E|E];
                [exact (z_off_chainF_when_shared Sh E) | exact (z_off_chainG_when_shared Sh (subG z E))].
            * apply nodup_app; auto. intros x H1 H2.
              destruct (in_chainF x H1) as [i [Hi ->]]. destruct (chainG_short_sub _ H2) as [j [Hj Ej]].
              destruct (chains_meet_only_at_ends i j) as [_ JT]; [lia | lia | exact Ej | lia].
          + simpl. rewrite app_length. unfold chainF, chainG_short. rewrite !map_length, !seq_length. lia.
          + intros x [E|[E|[E|E]]]; try subst x.
            * apply (rmono 0); [lia | exact r_a].
            * apply (rmono 0); [lia | exact r_b].
            * apply (rmono 0); [lia | exact r_z].
            * apply in_app_or in E as [E|E]; [exact (reach_chainF x E) | exact (reach_chainG x (subG x E))].
        - exists (a :: b :: chainF ++ chainG). split; [|split].
          + constructor; [|constructor].
            * intros [E|E]; [exact (ab (eq_sym E)) |].
              apply in_app_or in E as [E|E]; [exact (Za a (rd_chainF a E) eq_refl) | exact (Za a (rd_chainG a E) eq_refl)].
            * intro E. apply in_app_or in E as [E|E]; [exact (Zb b (rd_chainF b E) eq_refl) | exact (Zb b (rd_chainG b E) eq_refl)].
            * apply nodup_app; auto. intros x H1 H2.
              destruct (in_chainF x H1) as [i [Hi ->]]. destruct (in_chainG _ H2) as [j [Hj Ej]].
              destruct (chains_meet_only_at_ends i j) as [IT JT]; [lia | lia | exact Ej |].
              subst i j. exact (NSh Ej).
          + simpl. rewrite app_length. unfold chainF, chainG. rewrite !map_length, !seq_length. lia.
          + intros x [E|[E|E]]; try subst x.
            * apply (rmono 0); [lia | exact r_a].
            * apply (rmono 0); [lia | exact r_b].
            * apply in_app_or in E as [E|E]; [exact (reach_chainF x E) | exact (reach_chainG x E)].
      Qed.
    End Simple.

    Theorem commuting_levers_reach_2T_plus_2 :
      exists l, NoDup l /\ 2 * T + 2 <= length l /\ forall x, In x l -> reach T x.
    Proof.
      destruct (eq_dec (G a) a) as [Ga | Ga].
      - destruct (eq_dec (F b) b) as [Fb | Fb].
        + destruct (simple_case Ga Fb) as [l [ND [LEN RE]]]. exists l. split; [exact ND | split; [lia | exact RE]].
        + destruct (idle_lever_moves_b Fb) as [l [ND [LEN RE]]]. exists l. split; [exact ND | split; [lia | exact RE]].
      - destruct (idle_lever_moves_a Ga) as [l [ND [LEN RE]]]. exists l. split; [exact ND | split; [lia | exact RE]].
    Qed.

    (* the same count for the whole box *)
    Corollary commuting_levers_need_2T_plus_2_general :
      forall all : list St, NoDup all -> (forall x, In x all) -> 2 * T + 2 <= length all.
    Proof.
      intros all Hall Hin. destruct commuting_levers_reach_2T_plus_2 as [l [ND [LEN _]]].
      pose proof (NoDup_incl_length ND (fun x _ => Hin x)). lia.
    Qed.
    (* G swaps the two starts over 1. F fixes the start over 2. *)
    Section Swap.
      Hypothesis exchange : G (G a) = a.
      Hypothesis different : G a <> a.
      Hypothesis holds : F b = b.
      Hypothesis commute_all : forall x, F (G x) = G (F x).

      Lemma swap_go : forall i x, G (itF i x) = itF i (G x).
      Proof.
        induction i; intro x; simpl; [reflexivity|].
        rewrite <- commute_all, IHi. reflexivity.
      Qed.

      Lemma swap_d : forall j, F (itG j b) = itG j b.
      Proof.
        induction j; simpl; [exact holds|]. rewrite commute_all, IHj. reflexivity.
      Qed.

      Lemma swap_moves : forall i x, x = a \/ x = G a -> i < T -> F (itF i x) <> itF i x.
      Proof.
        intros i x [-> | ->] H E.
        - apply (stepF_moves i H). exact E.
        - apply (stepF_moves i H). apply (f_equal G) in E.
          rewrite <- commute_all, swap_go, exchange in E. exact E.
      Qed.

      Definition swap_line (x : St) (n : nat) := map (fun i => itF i x) (seq 0 n).
      Definition swap_pair := swap_line a T ++ swap_line (G a) T.
      Definition swap_tail := map (fun i => itG i b) (seq 0 (S T)).

      Lemma swap_sep : forall i j x y t u, reach t x -> reach u y ->
        t+i <= T -> u+j <= T -> rd x = 1 -> rd y = 1 ->
        itF i x = itF j y -> i = j /\ x = y.
      Proof.
        intros i j x y t u R Q L U A B E.
        destruct (le_dec i j).
        - apply (sep_le St F rd 1 one_ne F_read reach r_F T F_promise i j x y t u) in E; auto.
        - symmetry in E. apply (sep_le St F rd 1 one_ne F_read reach r_F T F_promise j i y x u t) in E; auto; try lia.
      Qed.

      Lemma swap_shape : forall p, In p swap_pair ->
        exists i x, i < T /\ (x = a \/ x = G a) /\ p = itF i x.
      Proof.
        intros p H. apply in_app_or in H. destruct H as [H|H];
          apply in_map_iff in H as [i [E I]]; apply in_seq in I.
        - exists i, a. split; [lia|auto].
        - exists i, (G a). split; [lia|auto].
      Qed.

      Lemma swap_tail_shape : forall p, In p swap_tail -> exists i, i <= T /\ p = itG i b.
      Proof.
        intros p H. apply in_map_iff in H as [i [E I]]. apply in_seq in I.
        exists i. split; [lia|auto].
      Qed.

      Lemma swap_rows_distinct : NoDup (swap_pair ++ swap_tail).
      Proof.
        assert (R : reach 1 (G a)) by (apply r_G, r_a).
        assert (A : rd (G a) = 1) by (rewrite G_read, ra; reflexivity).
        apply nodup_app.
        - unfold swap_pair. apply nodup_app.
          + apply nodup_map_on; [apply seq_NoDup|]. intros i j I J E.
            apply in_seq in I, J. apply (swap_sep i j a a 0 0) in E; auto using r_a; lia.
          + apply nodup_map_on; [apply seq_NoDup|]. intros i j I J E.
            apply in_seq in I, J. apply (swap_sep i j (G a) (G a) 1 1) in E; auto; lia.
          + intros p P Q. apply in_map_iff in P as [i [E I]], Q as [j [D J]].
            apply in_seq in I, J. subst p. apply (swap_sep j i (G a) a 1 0) in D; auto using r_a; try lia.
            destruct D. contradiction.
        - apply nodup_map_on; [apply seq_NoDup|]. intros i j I J E.
          apply in_seq in I, J. destruct (le_dec i j).
          + apply (sep_le St G rd 2 two_ne G_read reach r_G T G_promise i j b b 0 0) in E; auto using r_b; lia.
          + symmetry in E. apply (sep_le St G rd 2 two_ne G_read reach r_G T G_promise j i b b 0 0) in E; auto using r_b; lia.
        - intros p P Q. destruct (swap_shape p P) as [i [x [I [A' E]]]].
          destruct (swap_tail_shape p Q) as [j [J D]].
          apply (swap_moves i x A' I). rewrite <- E, D. apply swap_d.
      Qed.
      Lemma swap_late : forall x, (x = a \/ x = G a) ->
          F (itF T x) = itF T x ->
          forall i, i < T -> reach i (itF (T-1) x) ->
          forall j, j < T -> ~ reach j (itF T x).
      Proof.
        intros x X Fix i I P j J Q.
        assert (E : F (itF (T-1) x) = itF T x).
        { change (itF (S (T-1)) x = itF T x). f_equal. lia. }
        apply (swap_moves (T-1) x X ltac:(lia)).
        rewrite E. symmetry. apply (F_promise i j _ _ I J P Q). congruence.
      Qed.

      Lemma swap_extra : In (itF T a) swap_tail \/ ~ In (itF T a) swap_tail ->
        exists p, reach T p /\ ~ In p (swap_pair ++ swap_tail).
      Proof.
        assert (X : ~ In (itF T a) swap_pair).
        { intro E. destruct (swap_shape _ E) as [i [x [I [Q D]]]].
          destruct Q; subst x.
          - apply (swap_sep T i a a 0 0) in D; auto using r_a; lia.
          - assert (A : rd (G a) = 1) by (rewrite G_read, ra; reflexivity).
            apply (swap_sep T i a (G a) 0 1) in D; auto using r_a, r_G; lia. }
        intros [E|E].
        2: { exists (itF T a). split.
             - exact (ritF T 0 a r_a).
             - rewrite in_app_iff. tauto. }
        destruct (swap_tail_shape _ E) as [j [J D]].
        assert (Fix : F (itF T a) = itF T a) by (rewrite D; apply swap_d).
        exists z. split; [apply (rmono 0); [lia|apply r_z]|].
        intro H. apply in_app_or in H. destruct H as [H|H].
        - destruct (swap_shape _ H) as [i [x [I [Q P]]]].
          assert (A : rd x = 1) by (destruct Q; subst x; [exact ra|rewrite G_read, ra; reflexivity]).
          assert (L : 0 < i) by (destruct i; [simpl in P; congruence|lia]).
          assert (V : F (itF T x) = itF T x).
          { destruct Q; subst x; [exact Fix|]. rewrite <- swap_go, commute_all, Fix. reflexivity. }
          assert (R : forall n, i <= n -> reach (n-i) (itF n x)).
          { intros n N. pose proof (ritF (n-i) 0 z r_z) as K.
            rewrite P, (itM_add St F) in K. replace (n-i+i) with n in K by lia. exact K. }
          apply (swap_late x Q V (T-1-i) ltac:(lia) (R (T-1) ltac:(lia))
                   (T-i) ltac:(lia) (R T ltac:(lia))).
        - destruct (swap_tail_shape _ H) as [i [I P]].
          assert (L : 0 < i) by (destruct i; [simpl in P; congruence|lia]).
          pose proof (swap_late a (or_introl eq_refl) Fix (T-1) ltac:(lia)
            (ritF (T-1) 0 a r_a)) as N.
          rewrite D in N. destruct (lt_dec j T) as [K|K].
          + exact (N j K (ritG j 0 b r_b)).
          + pose proof (ritG (j-i) 0 z r_z) as R.
            rewrite P, (itM_add St G) in R. replace (j-i+i) with j in R by lia.
            exact (N (j-i) ltac:(lia) R).
      Qed.

      Lemma swap_list : In (itF T a) swap_tail \/ ~ In (itF T a) swap_tail ->
        exists l, NoDup l /\ length l = 3 * T + 2 /\ forall p, In p l -> reach T p.
      Proof.
        intro Dp. destruct (swap_extra Dp) as [p [R N]]. exists (p :: swap_pair ++ swap_tail).
        split; [constructor; auto using swap_rows_distinct|]. split.
        - cbn [length]. unfold swap_pair, swap_line, swap_tail.
          rewrite !app_length, !map_length, !seq_length. lia.
        - intros q [Q|Q]; [subst; exact R|]. apply in_app_or in Q. destruct Q as [Q|Q].
          + destruct (swap_shape q Q) as [i [x [I [E D]]]]. subst q.
            destruct E; subst x.
            * apply (rmono (0+i)); [lia|apply ritF, r_a].
            * apply (rmono (1+i)); [lia|apply ritF, r_G, r_a].
          + destruct (swap_tail_shape q Q) as [i [I D]]. subst q.
            apply (rmono (0+i)); [lia|apply ritG, r_b].
      Qed.

      (* Counting needs no equality decision on the hidden state type.
         Either case rules out a short list covering all the reached states. *)
      Theorem swap_horizon : forall all : list St,
        (forall p, reach T p -> In p all) -> 3*T+2 <= length all.
      Proof.
        intros all covers. destruct (le_dec (3*T+2) (length all)) as [H|H]; [exact H|].
        exfalso. enough (N : ~ (In (itF T a) swap_tail \/ ~ In (itF T a) swap_tail)) by tauto.
        intro Dp. destruct (swap_list Dp) as [l [ND [L R]]].
        pose proof (NoDup_incl_length ND (fun p I => covers p (R p I))). lia.
      Qed.
    End Swap.

  End Horizon.

  (* ===== 3. keeping states apart everywhere, forever: 2T + 3, with no condition on G a or F b ===== *)
  Section Forever.
    Hypothesis F_inj : forall x y, F x = F y -> x = y.
    Hypothesis G_inj : forall x y, G x = G y -> x = y.
    Hypothesis commute_all : forall x, F (G x) = G (F x).

    Lemma F_promise_any : forall H t u x y, t < H -> u < H -> reach t x -> reach u y -> F x = F y -> x = y.
    Proof. intros; apply F_inj; assumption. Qed.
    Lemma G_promise_any : forall H t u x y, t < H -> u < H -> reach t x -> reach u y -> G x = G y -> x = y.
    Proof. intros; apply G_inj; assumption. Qed.

    Section ForeverSimple.
      Hypothesis G_holds_a : G a = a.
      Hypothesis F_holds_b : F b = b.

      Lemma G_holds_chainF_all : forall k, G (itF k a) = itF k a.
      Proof. induction k; simpl; [exact G_holds_a | rewrite <- commute_all, IHk; reflexivity]. Qed.
      Lemma F_holds_chainG_all : forall k, F (itG k b) = itG k b.
      Proof. induction k; simpl; [exact F_holds_b | rewrite commute_all, IHk; reflexivity]. Qed.

      Lemma chainF_distinct_all : forall i j, i < j -> itF i a <> itF j a.
      Proof.
        intros i j Hij E.
        apply (sep_le St F rd 1 one_ne F_read reach r_F j (F_promise_any j) i j a a 0 0) in E; auto using r_a; lia.
      Qed.
      Lemma chainG_distinct_all : forall i j, i < j -> itG i b <> itG j b.
      Proof.
        intros i j Hij E.
        apply (sep_le St G rd 2 two_ne G_read reach r_G j (G_promise_any j) i j b b 0 0) in E; auto using r_b; lia.
      Qed.
      Lemma chains_disjoint_all : forall i j, itF i a <> itG j b.
      Proof.
        intros i j E. apply (chainF_distinct_all i (S i)); [lia|].
        simpl. rewrite E, F_holds_chainG_all. reflexivity.
      Qed.

      Definition extra : St :=
        if In_dec eq_dec z chainF then itF T z else if In_dec eq_dec z chainG then itG T z else z.

      Lemma extra_zero : rd extra = 0.
      Proof.
        unfold extra. destruct (In_dec eq_dec z chainF); [apply (rd_itM St F rd 1 one_ne F_read); auto|].
        destruct (In_dec eq_dec z chainG); [apply (rd_itM St G rd 2 two_ne G_read); auto | exact rz].
      Qed.
      Lemma extra_reached : reach T extra.
      Proof.
        unfold extra. destruct (In_dec eq_dec z chainF).
        - replace T with (0 + T) at 1 by lia. apply ritF, r_z.
        - destruct (In_dec eq_dec z chainG); [replace T with (0 + T) at 1 by lia; apply ritG, r_z|].
          apply (rmono 0); [lia | exact r_z].
      Qed.
      Lemma extra_off_chains : ~ In extra chainF /\ ~ In extra chainG.
      Proof.
        unfold extra. destruct (In_dec eq_dec z chainF) as [Hz | Hz].
        - destruct (in_chainF _ Hz) as [k [Hk Ek]]. rewrite Ek, itM_add. split.
          + intro E. destruct (in_chainF _ E) as [i [Hi Ei]]. exact (chainF_distinct_all i (T + k) ltac:(lia) (eq_sym Ei)).
          + intro E. destruct (in_chainG _ E) as [i [Hi Ei]]. exact (chains_disjoint_all (T + k) i Ei).
        - destruct (In_dec eq_dec z chainG) as [Hz' | Hz'].
          + destruct (in_chainG _ Hz') as [k [Hk Ek]]. rewrite Ek, itM_add. split.
            * intro E. destruct (in_chainF _ E) as [i [Hi Ei]]. exact (chains_disjoint_all i (T + k) (eq_sym Ei)).
            * intro E. destruct (in_chainG _ E) as [i [Hi Ei]]. exact (chainG_distinct_all i (T + k) ltac:(lia) (eq_sym Ei)).
          + split; assumption.
      Qed.

      Lemma forever_simple_case : exists l, NoDup l /\ length l = 2 * T + 3 /\ forall x, In x l -> reach T x.
      Proof.
        assert (NF : NoDup chainF).
        { apply nodup_map_on; [apply seq_NoDup|]. intros i j _ _ E.
          destruct (lt_eq_lt_dec i j) as [[L|Q]|L]; [exfalso; exact (chainF_distinct_all i j L E)
            | exact Q | exfalso; exact (chainF_distinct_all j i L (eq_sym E))]. }
        assert (NG : NoDup chainG).
        { apply nodup_map_on; [apply seq_NoDup|]. intros i j _ _ E.
          destruct (lt_eq_lt_dec i j) as [[L|Q]|L]; [exfalso; exact (chainG_distinct_all i j L E)
            | exact Q | exfalso; exact (chainG_distinct_all j i L (eq_sym E))]. }
        assert (ab : a <> b) by (intro E; rewrite E, rb in ra; discriminate).
        assert (Za : forall x, rd x = 0 -> a <> x) by (intros x R E; rewrite <- E, ra in R; discriminate).
        assert (Zb : forall x, rd x = 0 -> b <> x) by (intros x R E; rewrite <- E, rb in R; discriminate).
        destruct extra_off_chains as [OF OG].
        exists (a :: b :: extra :: chainF ++ chainG). split; [|split].
        - constructor; [|constructor; [|constructor]].
          + intros [E|[E|E]]; [exact (ab (eq_sym E)) | exact (Za extra extra_zero (eq_sym E)) |].
            apply in_app_or in E as [E|E]; [exact (Za a (rd_chainF a E) eq_refl) | exact (Za a (rd_chainG a E) eq_refl)].
          + intros [E|E]; [exact (Zb extra extra_zero (eq_sym E)) |].
            apply in_app_or in E as [E|E]; [exact (Zb b (rd_chainF b E) eq_refl) | exact (Zb b (rd_chainG b E) eq_refl)].
          + intro E. apply in_app_or in E as [E|E]; contradiction.
          + apply nodup_app; auto. intros x H1 H2.
            destruct (in_chainF _ H1) as [i [_ Ei]]. destruct (in_chainG _ H2) as [j [_ Ej]].
            rewrite Ei in Ej. exact (chains_disjoint_all i j Ej).
        - simpl. rewrite app_length. unfold chainF, chainG. rewrite !map_length, !seq_length. lia.
        - intros x [E|[E|[E|E]]]; try subst x.
          + apply (rmono 0); [lia | exact r_a].
          + apply (rmono 0); [lia | exact r_b].
          + exact extra_reached.
          + apply in_app_or in E as [E|E]; [exact (reach_chainF x E) | exact (reach_chainG x E)].
      Qed.
    End ForeverSimple.

    Theorem commuting_forever_reach_2T_plus_3 :
      exists l, NoDup l /\ length l = 2 * T + 3 /\ forall x, In x l -> reach T x.
    Proof.
      destruct (eq_dec (G a) a) as [Ga | Ga].
      - destruct (eq_dec (F b) b) as [Fb | Fb].
        + apply forever_simple_case; assumption.
        + apply idle_lever_moves_b; try assumption; try apply F_promise_any; try apply G_promise_any.
      - apply idle_lever_moves_a; try assumption; try apply F_promise_any; try apply G_promise_any.
    Qed.
  End Forever.
End Levers.

Check idle_lever_moves_a.
Check idle_lever_moves_b.
Check small_box_holds_starts.
Check levers_reach_T_plus_3.
Check commuting_levers_reach_2T_plus_2.
Check commuting_levers_need_2T_plus_2_general.
Check commuting_forever_reach_2T_plus_3.
Print Assumptions idle_places_a.
Print Assumptions idle_places_b.
Print Assumptions idle_lever_moves_a.
Print Assumptions idle_lever_moves_b.
Print Assumptions small_box_holds_starts.
Print Assumptions levers_reach_T_plus_3.
Print Assumptions commuting_levers_reach_2T_plus_2.
Print Assumptions commuting_levers_need_2T_plus_2_general.
Print Assumptions commuting_forever_reach_2T_plus_3.

(* The finite box is the closed list [places]. Its labels have no quotient. *)
Module SwapBox.
Inductive label := Z | Arm (other : bool) (i : nat) | Base (j : nat).
Definition digit p :=
  match p with Arm _ 0 => 1 | Base 0 => 2 | _ => 0 end.
Definition cost p :=
  match p with Z => 0 | Base i | Arm false i => i | Arm true i => S i end.
Definition a := Arm false 0.
Definition b := Base 0.
Section Model.
Variable T : nat.
Hypothesis pos : 1 <= T.
Definition places := Z :: map (Arm false) (seq 0 T) ++
                      map (Arm true) (seq 0 T) ++ map Base (seq 0 (S T)).
Definition left p :=
  match p with
  | Arm h i => if S i <? T then Arm h (S i) else Base T
  | _ => p
  end.
Definition right p :=
  match p with
  | Arm h i => Arm (negb h) i
  | Base j => Base (Nat.min (S j) T)
  | Z => Z
  end.
Definition valid p := match p with Z => True | Arm _ i => i < T | Base j => j <= T end.
Lemma listed : forall p, In p places <-> valid p.
Proof.
  intro p. unfold places. cbn [In]. rewrite !in_app_iff, !in_map_iff.
  destruct p as [|[] i|j]; cbn [valid].
  - tauto.
  - split.
    + intros [E|[ [k [E I]] | [ [k [E I]] | [k [E I]] ] ]]; try discriminate.
      inversion E; subst. apply in_seq in I. lia.
    + intro H. right; right; left. exists i. split; [auto|apply in_seq; lia].
  - split.
    + intros [E|[ [k [E I]] | [ [k [E I]] | [k [E I]] ] ]]; try discriminate.
      inversion E; subst. apply in_seq in I. lia.
    + intro H. right; left. exists i. split; [auto|apply in_seq; lia].
  - split.
    + intros [E|[ [k [E I]] | [ [k [E I]] | [k [E I]] ] ]]; try discriminate.
      inversion E; subst. apply in_seq in I. lia.
    + intro H. right; right; right. exists j. split; [auto|apply in_seq; lia].
Qed.
Lemma distinct : NoDup places.
Proof.
  unfold places. constructor.
  - rewrite !in_app_iff, !in_map_iff. intros [[k [E _]]|[[k [E _]]|[k [E _]]]]; discriminate.
  - apply nodup_app; [|apply nodup_app|].
    all: try (apply nodup_map_on; [apply seq_NoDup|intros; congruence]).
    all: intros p I J; apply in_map_iff in I as [k [E _]]; subst p.
    + apply in_map_iff in J as [i [D _]]. discriminate.
    + apply in_app_or in J. destruct J as [J|J]; apply in_map_iff in J as [i [D _]]; discriminate.
Qed.
Lemma step : forall p, valid p -> valid (left p) /\ valid (right p) /\
    cost (left p) <= S (cost p) /\ cost (right p) <= S (cost p).
Proof.
  intros [|[] i|j]; cbn [left right cost valid negb]; try (intuition lia).
  all: destruct (S i <? T) eqn:E; [apply Nat.ltb_lt in E|apply Nat.ltb_ge in E];
       cbn [cost valid]; intuition lia.
Qed.
Lemma early : forall t p, reach label left right Z a b t p -> valid p /\ cost p <= t.
Proof.
  intros t p R. induction R; cbn [a b cost valid]; try (intuition lia).
  all: destruct IHR as [I J]; pose proof (step _ I); intuition lia.
Qed.
Lemma left_inj : forall p q, cost p < T -> cost q < T -> left p = left q -> p = q.
Proof.
  intros [|[] i|j] [|[] k|l]; cbn [cost left]; intros P Q;
  repeat match goal with
  | |- context [if ?x <? ?y then _ else _] =>
    let D := fresh in destruct (x <? y) eqn:D; [apply Nat.ltb_lt in D | apply Nat.ltb_ge in D]
  end; intro Eq; inversion Eq; try congruence; try lia.
  f_equal. lia.
Qed.
Lemma right_inj : forall p q, cost p < T -> cost q < T -> right p = right q -> p = q.
Proof.
  intros [|[] i|j] [|[] k|l]; cbn [cost right negb]; intros P Q H; try congruence.
  rewrite !Nat.min_l in H by lia. congruence.
Qed.

Theorem swap_box :
  NoDup places /\ length places = 3*T+2 /\
  In Z places /\ In a places /\ In b places /\
  digit Z = 0 /\ digit a = 1 /\ digit b = 2 /\
  right (right a) = a /\ right a <> a /\ left b = b /\
  (forall p, In p places -> In (left p) places /\ In (right p) places) /\
  (forall p, left (right p) = right (left p)) /\
  (forall p, digit (left p) = if digit p =? 1 then 0 else digit p) /\
  (forall p, digit (right p) = if digit p =? 2 then 0 else digit p) /\
  (forall i j p q, i < T -> j < T ->
     reach label left right Z a b i p -> reach label left right Z a b j q ->
     (left p = left q -> p = q) /\ (right p = right q -> p = q)).
Proof.
  split; [apply distinct|]. split.
  { unfold places. cbn [length]. rewrite !app_length, !map_length, !seq_length. lia. }
  rewrite !listed. cbn [valid a b]. repeat split; try lia; try discriminate.
  - apply listed in H. apply listed. pose proof (step p H). tauto.
  - apply listed in H. apply listed. pose proof (step p H). tauto.
  - destruct p as [|h i|j]; cbn [left right]; try reflexivity.
    destruct (S i <? T); [reflexivity|]. cbn [right].
    rewrite Nat.min_r by lia. reflexivity.
  - destruct p as [|h i|j]; cbn [left]; try reflexivity.
    + destruct (S i <? T), i, T; cbn [digit]; try reflexivity; lia.
    + destruct j; reflexivity.
  - destruct p as [|h i|j]; cbn [right]; try reflexivity.
    + destruct i; reflexivity.
    + destruct j, T; cbn; try reflexivity; lia.
  - apply left_inj; try assumption; pose proof (early i p H1); pose proof (early j q H2); lia.
  - apply right_inj; try assumption; pose proof (early i p H1); pose proof (early j q H2); lia.
Qed.
End Model.
End SwapBox.
Check SwapBox.swap_box.
Check swap_horizon.
Print Assumptions swap_horizon.
Print Assumptions SwapBox.swap_box.
