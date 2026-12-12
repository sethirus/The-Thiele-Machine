(** WTuring: every W program compiled to a finite Turing machine table,
    with the compiled machine proved to compute exactly what the program
    computes.

    Finite tables.  A table [ftm] is a finite list of entries (state,
    symbol, write, move, next).  [ftm_delta] reads it as a Turing machine:
    the first entry matching the state and symbol fires; with none, the
    machine halts.  [tabulate] writes out any transition function that is
    silent outside finitely many states and symbols, and [tabulate_ok]
    proves the written table is the same machine.

    The tape.  A program over registers [0 .. K-1] keeps its registers in
    unary, side by side: cell [i] carries bit [x+1] exactly when [i] is
    below register [x], and bit 0 marks cell 0.  Each cell holds one of
    [2^(K+1)] symbols.  Between program steps the head rests on cell 0.

    The compiler lays the program out flat, one tape routine per statement
    position, and gives each position four Turing states.  Adding one to a
    register walks right to the end of its column, marks one more cell and
    walks back; taking one away clears the last marked cell; a test reads
    cell 0.  Nothing is shifted along the tape.

    Results (closed):
      tabulate_ok          a written-out table is the same machine.
      compile_simulates    every program step is carried out by the
                           compiled machine in at least one move, passing
                           only through states that have a move.
      w_to_turing_halts    a program that finishes makes the compiled
                           machine halt, holding the finishing registers.
      w_to_turing_back     a compiled machine that halts came from a
                           program that finishes with what the tape holds.
      w_to_turing          both together, for the finite table [wtm]. *)

From Coq Require Import List Bool Arith.PeanoNat Lia.
Import ListNotations.
From Kernel Require Import ProperSubsumption ShadowTuring TuringComplete WLang.
Import ProperSubsumption.

(** * Finite tables *)

Record entry := mk_entry { e_q : nat; e_s : nat; e_w : nat; e_d : Direction; e_n : nat }.

Definition ftm := list entry.

Definition ekey (q s : nat) (e : entry) : bool := Nat.eqb (e_q e) q && Nat.eqb (e_s e) s.

Definition ftm_delta (M : ftm) : TM_Delta := fun q s =>
  match find (ekey q s) M with
  | Some e => Some {| tm_write := e_w e; tm_move := e_d e; tm_next := e_n e |}
  | None => None
  end.

Definition opt_entry (delta : TM_Delta) (q s : nat) : list entry :=
  match delta q s with
  | Some tr => [mk_entry q s (tm_write tr) (tm_move tr) (tm_next tr)]
  | None => []
  end.

Definition tabulate (delta : TM_Delta) (nq ns : nat) : ftm :=
  flat_map (fun q => flat_map (opt_entry delta q) (seq 0 ns)) (seq 0 nq).

Lemma find_app : forall {A} (p : A -> bool) l1 l2,
  find p (l1 ++ l2) = match find p l1 with Some x => Some x | None => find p l2 end.
Proof. induction l1 as [|a l1 IH]; intros; simpl; [reflexivity |]. destruct (p a); auto. Qed.

Ltac cmp_cases :=
  repeat match goal with
  | |- context [?x <=? ?y] => destruct (Nat.leb_spec x y)
  | |- context [?x <? ?y] => destruct (Nat.ltb_spec x y)
  end; simpl; try reflexivity; try lia.

Lemma find_flat_map_seq : forall {A} (f : nat -> list A) (p : A -> bool) k,
  (forall x, x <> k -> find p (f x) = None) ->
  forall n a, find p (flat_map f (seq a n)) =
              if (a <=? k) && (k <? a + n) then find p (f k) else None.
Proof.
  intros A f p k Hf. induction n as [|n IH]; intro a; simpl.
  - cmp_cases.
  - rewrite find_app, IH. destruct (Nat.eq_dec a k) as [<- | Hne].
    + destruct (find p (f a)); cmp_cases.
    + rewrite (Hf a Hne). cmp_cases.
Qed.

Lemma find_flat_map_none : forall {A} (f : nat -> list A) (p : A -> bool) l,
  (forall x, find p (f x) = None) -> find p (flat_map f l) = None.
Proof. induction l as [|a l IH]; intro Hf; simpl; [reflexivity |]. rewrite find_app, Hf. auto. Qed.

Theorem tabulate_ok : forall delta nq ns,
  (forall q s, delta q s <> None -> q < nq /\ s < ns) ->
  forall q s, ftm_delta (tabulate delta nq ns) q s = delta q s.
Proof.
  intros delta nq ns Hb q s. unfold ftm_delta, tabulate.
  rewrite (find_flat_map_seq _ _ q).
  2: { intros x Hx. apply find_flat_map_none. intro y. unfold opt_entry.
       destruct (delta x y); simpl; [| reflexivity]. unfold ekey. simpl.
       destruct (Nat.eqb_spec x q); [congruence | reflexivity]. }
  rewrite (find_flat_map_seq _ _ s).
  2: { intros y Hy. unfold opt_entry. destruct (delta q y); simpl; [| reflexivity].
       unfold ekey. simpl. rewrite Nat.eqb_refl. destruct (Nat.eqb_spec y s); [congruence | reflexivity]. }
  unfold opt_entry. destruct (delta q s) as [tr |] eqn:E.
  - destruct (Hb q s ltac:(congruence)) as [Hq Hs]. unfold ekey. simpl. rewrite !Nat.eqb_refl.
    cmp_cases. destruct tr; reflexivity.
  - cmp_cases; destruct (find _ []); reflexivity.
Qed.

(** Running depends only on the transitions, not on how they are written. *)
Lemma tm_step_ext : forall d1 d2, (forall q s, d1 q s = d2 q s) ->
  forall c, tm_step d1 c = tm_step d2 c.
Proof. intros d1 d2 H c. unfold tm_step. rewrite H. reflexivity. Qed.

Lemma iter_ext : forall d1 d2, (forall q s, d1 q s = d2 q s) ->
  forall n c, Nat.iter n (tm_next_conf d1) c = Nat.iter n (tm_next_conf d2) c.
Proof.
  intros d1 d2 H n. induction n as [|n IH]; intro c; simpl; [reflexivity |].
  rewrite IH. unfold tm_next_conf. rewrite (tm_step_ext d1 d2 H). reflexivity.
Qed.

Lemma tm_computes_ext : forall d1 d2, (forall q s, d1 q s = d2 q s) ->
  forall w t, tm_computes d1 w t <-> tm_computes d2 w t.
Proof.
  intros d1 d2 H w t. unfold tm_computes, tm_result.
  split; intros [n [c [Hc [Hs [Ht Hb]]]]]; exists n, c.
  - rewrite <- (iter_ext d1 d2 H). rewrite <- (tm_step_ext d1 d2 H).
    repeat split; auto. intros k Hk. rewrite <- (iter_ext d1 d2 H), <- (tm_step_ext d1 d2 H). auto.
  - rewrite (iter_ext d1 d2 H). rewrite (tm_step_ext d1 d2 H).
    repeat split; auto. intros k Hk. rewrite (iter_ext d1 d2 H), (tm_step_ext d1 d2 H). auto.
Qed.

(** * Runs that keep moving *)

Definition reach (d : TM_Delta) (c : TM_Config) (n : nat) (c' : TM_Config) : Prop :=
  Nat.iter n (tm_next_conf d) c = c' /\
  forall k, k < n -> tm_step d (Nat.iter k (tm_next_conf d) c) <> None.

Lemma reach_step : forall d c c', tm_step d c = Some c' -> reach d c 1 c'.
Proof.
  intros d c c' H. split.
  - simpl. unfold tm_next_conf. rewrite H. reflexivity.
  - intros k Hk. assert (k = 0) by lia. subst. simpl. congruence.
Qed.

Lemma reach_trans : forall d c n1 c1 n2 c2,
  reach d c n1 c1 -> reach d c1 n2 c2 -> reach d c (n1 + n2) c2.
Proof.
  intros d c n1 c1 n2 c2 [H1 B1] [H2 B2]. split.
  - rewrite Nat.add_comm, Nat.iter_add, H1. exact H2.
  - intros k Hk. destruct (Nat.lt_ge_cases k n1) as [Hlt | Hge]; [auto |].
    replace k with ((k - n1) + n1) by lia. rewrite Nat.iter_add, H1. apply B2. lia.
Qed.

(** * Cells *)

Fixpoint bnum (bs : list bool) : nat :=
  match bs with [] => 0 | b :: r => (if b then 1 else 0) + 2 * bnum r end.

Lemma testbit_bnum : forall bs j, Nat.testbit (bnum bs) j = nth j bs false.
Proof.
  induction bs as [|b r IH]; intro j.
  - simpl bnum. rewrite Nat.testbit_0_l. destruct j; reflexivity.
  - destruct b.
    + change (bnum (true :: r)) with (1 + 2 * bnum r). replace (1 + 2 * bnum r) with (2 * bnum r + 1) by lia. destruct j.
      * apply Nat.testbit_odd_0.
      * rewrite Nat.testbit_odd_succ by lia. apply IH.
    + change (bnum (false :: r)) with (0 + 2 * bnum r). replace (0 + 2 * bnum r) with (2 * bnum r) by lia. destruct j.
      * apply Nat.testbit_even_0.
      * rewrite Nat.testbit_even_succ by lia. apply IH.
Qed.

Lemma bnum_lt : forall bs, bnum bs < 2 ^ length bs.
Proof. induction bs as [|b r IH]; simpl; [lia |]. destruct b; lia. Qed.

Lemma nth_map_seq_b : forall (f : nat -> bool) K a x, x < K ->
  nth x (map f (seq a K)) false = f (a + x).
Proof.
  induction K as [|K IH]; intros a x Hx; [lia |].
  destruct x as [|x]; simpl; [f_equal; lia | rewrite IH by lia; f_equal; lia].
Qed.

Definition cbits (K : nat) (v : store) (i : nat) : list bool :=
  Nat.eqb i 0 :: map (fun x => Nat.ltb i (v x)) (seq 0 K).

Definition cellv (K : nat) (v : store) (i : nat) : nat := bnum (cbits K v i).

Lemma cellv_bit0 : forall K v i, Nat.testbit (cellv K v i) 0 = Nat.eqb i 0.
Proof. intros. unfold cellv. rewrite testbit_bnum. reflexivity. Qed.

Lemma cellv_bitS : forall K v i x, x < K -> Nat.testbit (cellv K v i) (S x) = Nat.ltb i (v x).
Proof.
  intros K v i x Hx. unfold cellv. rewrite testbit_bnum. simpl.
  rewrite nth_map_seq_b by exact Hx. reflexivity.
Qed.

Lemma cellv_bit_hi : forall K v i x, K <= x -> Nat.testbit (cellv K v i) (S x) = false.
Proof.
  intros K v i x Hx. unfold cellv. rewrite testbit_bnum. simpl.
  apply nth_overflow. rewrite map_length, seq_length. exact Hx.
Qed.

Lemma cellv_lt : forall K v i, cellv K v i < 2 ^ S K.
Proof.
  intros. unfold cellv. pose proof (bnum_lt (cbits K v i)) as H.
  unfold cbits in H at 2. simpl in H. rewrite map_length, seq_length in H. simpl. exact H.
Qed.

Lemma cellv_ext : forall K v w i, (forall x, x < K -> Nat.ltb i (v x) = Nat.ltb i (w x)) ->
  cellv K v i = cellv K w i.
Proof.
  intros K v w i H. apply Nat.bits_inj. intro j. destruct j as [|x].
  - rewrite !cellv_bit0. reflexivity.
  - destruct (Nat.lt_ge_cases x K) as [Hx | Hx].
    + rewrite !cellv_bitS by exact Hx. apply H. exact Hx.
    + rewrite !cellv_bit_hi by exact Hx. reflexivity.
Qed.

Lemma cellv_zero : forall K v i, i <> 0 -> (forall x, x < K -> v x <= i) -> cellv K v i = 0.
Proof.
  intros K v i Hi Hv. apply Nat.bits_inj_0. intro j. destruct j as [|x].
  - rewrite cellv_bit0. apply Nat.eqb_neq. exact Hi.
  - destruct (Nat.lt_ge_cases x K) as [Hx | Hx].
    + rewrite cellv_bitS by exact Hx. apply Nat.ltb_ge. auto.
    + apply cellv_bit_hi. exact Hx.
Qed.

Lemma cellv_inc_at : forall K v x, x < K ->
  Nat.setbit (cellv K v (v x)) (S x) = cellv K (upd v x (S (v x))) (v x).
Proof.
  intros K v x Hx. apply Nat.bits_inj. intro j. rewrite Nat.setbit_eqb.
  destruct j as [|y].
  - rewrite !cellv_bit0. reflexivity.
  - destruct (Nat.lt_ge_cases y K) as [Hy | Hy].
    + rewrite !cellv_bitS by exact Hy. destruct (Nat.eq_dec y x) as [-> | Hne].
      * rewrite Nat.eqb_refl, upd_eq. symmetry. apply Nat.ltb_lt. lia.
      * rewrite upd_neq by exact Hne. destruct (Nat.eqb_spec (S x) (S y)); [lia | reflexivity].
    + rewrite !cellv_bit_hi by exact Hy. destruct (Nat.eqb_spec (S x) (S y)); [lia | reflexivity].
Qed.

Lemma cellv_inc_other : forall K v x i, i <> v x ->
  cellv K (upd v x (S (v x))) i = cellv K v i.
Proof.
  intros K v x i Hi. apply cellv_ext. intros y Hy. destruct (Nat.eq_dec y x) as [-> | Hne].
  - rewrite upd_eq. destruct (Nat.ltb_spec i (S (v x))), (Nat.ltb_spec i (v x)); auto; lia.
  - rewrite upd_neq by exact Hne. reflexivity.
Qed.

Lemma cellv_dec_at : forall K v x m, x < K -> v x = S m ->
  Nat.clearbit (cellv K v m) (S x) = cellv K (upd v x (pred (v x))) m.
Proof.
  intros K v x m Hx Hm. apply Nat.bits_inj. intro j. rewrite Nat.clearbit_eqb.
  destruct j as [|y].
  - rewrite !cellv_bit0. simpl. rewrite andb_true_r. reflexivity.
  - destruct (Nat.lt_ge_cases y K) as [Hy | Hy].
    + rewrite !cellv_bitS by exact Hy. destruct (Nat.eq_dec y x) as [-> | Hne].
      * rewrite Nat.eqb_refl, upd_eq, Hm. simpl. rewrite andb_false_r. symmetry. apply Nat.ltb_ge. lia.
      * rewrite upd_neq by exact Hne. destruct (Nat.eqb_spec (S x) (S y)); [lia |]. simpl.
        rewrite andb_true_r. reflexivity.
    + rewrite !cellv_bit_hi by exact Hy. reflexivity.
Qed.

Lemma cellv_dec_other : forall K v x i, i <> pred (v x) ->
  cellv K (upd v x (pred (v x))) i = cellv K v i.
Proof.
  intros K v x i Hi. apply cellv_ext. intros y Hy. destruct (Nat.eq_dec y x) as [-> | Hne].
  - rewrite upd_eq. destruct (Nat.ltb_spec i (pred (v x))), (Nat.ltb_spec i (v x)); auto; lia.
  - rewrite upd_neq by exact Hne. reflexivity.
Qed.

(** * The tape around a cell function *)

Definition mk_tape (c : nat -> nat) (j m : nat) : Tape :=
  {| tape_left := rev (map c (seq 0 j)); tape_head := c j; tape_right := map c (seq (S j) m) |}.

Definition rep (t : Tape) (c : nat -> nat) (j : nat) : Prop :=
  exists m, (forall i, S j + m <= i -> c i = 0) /\ t = mk_tape c j m.

Lemma rep_ext : forall t c c' j, (forall i, c i = c' i) -> rep t c j -> rep t c' j.
Proof.
  intros t c c' j H [m [Hz ->]]. exists m. split.
  - intros i Hi. rewrite <- H. auto.
  - unfold mk_tape. rewrite H. f_equal; [f_equal |]; apply map_ext; auto.
Qed.

Lemma rep_head : forall t c j, rep t c j -> tape_head t = c j.
Proof. intros t c j [m [_ ->]]. reflexivity. Qed.

Lemma rep_write_same : forall t c j, rep t c j -> write_tape (c j) t = t.
Proof. intros t c j [m [_ ->]]. reflexivity. Qed.

Lemma rev_map_seq_S : forall (c : nat -> nat) j,
  rev (map c (seq 0 (S j))) = c j :: rev (map c (seq 0 j)).
Proof. intros. rewrite seq_S, map_app, rev_app_distr. reflexivity. Qed.

Lemma rep_R : forall t c j, rep t c j -> rep (move_tape R t) c (S j).
Proof.
  intros t c j [m [Hz ->]]. destruct m as [|m].
  - exists 0. split; [intros i Hi; apply Hz; lia |]. unfold mk_tape. cbn [move_tape tape_right tape_left tape_head].
    rewrite rev_map_seq_S. rewrite (Hz (S j)) by lia. reflexivity.
  - exists m. split; [intros i Hi; apply Hz; lia |]. unfold mk_tape. cbn [move_tape tape_right tape_left tape_head].
    rewrite rev_map_seq_S. reflexivity.
Qed.

Lemma rep_L : forall t c j, rep t c (S j) -> rep (move_tape L t) c j.
Proof.
  intros t c j [m [Hz ->]]. exists (S m). split; [intros i Hi; apply Hz; lia |].
  unfold mk_tape. cbn [move_tape tape_right tape_left tape_head]. rewrite rev_map_seq_S. reflexivity.
Qed.

Lemma rep_stay : forall t c j, rep t c j -> rep (move_tape Stay t) c j.
Proof. intros. exact H. Qed.

Lemma rep_write : forall t c j s, rep t c j ->
  rep (write_tape s t) (fun i => if Nat.eqb i j then s else c i) j.
Proof.
  intros t c j s [m [Hz ->]]. exists m. split.
  - intros i Hi. destruct (Nat.eqb_spec i j); [lia |]. auto.
  - unfold mk_tape, write_tape. simpl. rewrite Nat.eqb_refl. f_equal; [f_equal |].
    + apply map_ext_in. intros i Hi. apply in_seq in Hi. destruct (Nat.eqb_spec i j); [lia | reflexivity].
    + apply map_ext_in. intros i Hi. apply in_seq in Hi. destruct (Nat.eqb_spec i j); [lia | reflexivity].
Qed.

Definition tr (w : nat) (d : Direction) (n : nat) : option TM_Transition :=
  Some {| tm_write := w; tm_move := d; tm_next := n |}.

Lemma rep_step : forall d q t c j w m n, rep t c j -> d q (c j) = tr w m n ->
  tm_step d {| tm_state := q; tm_tape := t |} =
  Some {| tm_state := n; tm_tape := move_tape m (write_tape w t) |}.
Proof.
  intros d q t c j w m n Hr Hd. unfold tm_step. simpl. rewrite (rep_head t c j Hr), Hd. reflexivity.
Qed.

Lemma scan_right : forall d q c n j t, rep t c j ->
  (forall i, j <= i -> i < j + n -> d q (c i) = tr (c i) R q) ->
  exists t', rep t' c (j + n) /\
             reach d {| tm_state := q; tm_tape := t |} n {| tm_state := q; tm_tape := t' |}.
Proof.
  intros d q c n. induction n as [|n IH]; intros j t Hr Hd.
  - exists t. rewrite Nat.add_0_r. split; [exact Hr |]. split; [reflexivity | intros; lia].
  - assert (Hs := rep_step d q t c j (c j) R q Hr (Hd j (le_n j) ltac:(lia))).
    rewrite (rep_write_same t c j Hr) in Hs.
    destruct (IH (S j) (move_tape R t) (rep_R t c j Hr)) as [t' [Hr' Hreach]].
    { intros i Hi1 Hi2. apply Hd; lia. }
    exists t'. replace (j + S n) with (S j + n) by lia. split; [exact Hr' |].
    change (S n) with (1 + n). eapply reach_trans; [apply reach_step; exact Hs | exact Hreach].
Qed.

Lemma scan_left : forall d q c n j t, rep t c (j + n) ->
  (forall i, j < i -> i <= j + n -> d q (c i) = tr (c i) L q) ->
  exists t', rep t' c j /\
             reach d {| tm_state := q; tm_tape := t |} n {| tm_state := q; tm_tape := t' |}.
Proof.
  intros d q c n. induction n as [|n IH]; intros j t Hr Hd.
  - exists t. rewrite Nat.add_0_r in Hr. split; [exact Hr |]. split; [reflexivity | intros; lia].
  - assert (Hs := rep_step d q t c (j + S n) (c (j + S n)) L q Hr (Hd (j + S n) ltac:(lia) (le_n _))).
    rewrite (rep_write_same t c _ Hr) in Hs.
    replace (j + S n) with (S (j + n)) in Hr by lia.
    destruct (IH j (move_tape L t) (rep_L t c (j + n) Hr)) as [t' [Hr' Hreach]].
    { intros i Hi1 Hi2. apply Hd; lia. }
    exists t'. split; [exact Hr' |].
    change (S n) with (1 + n). eapply reach_trans; [apply reach_step; exact Hs | exact Hreach].
Qed.

(** * Laying a program out flat *)

Inductive op : Type :=
| OInc : nat -> nat -> op            (* add one to a register, then go on *)
| ODec : nat -> nat -> op            (* take one away, then go on *)
| OTest : nat -> nat -> nat -> op.   (* register zero: first target; else second *)

Definition opstep (o : op) (v : store) : nat * store :=
  match o with
  | OInc x j => (j, upd v x (S (v x)))
  | ODec x j => (j, upd v x (pred (v x)))
  | OTest x j1 j2 => (if Nat.eqb (v x) 0 then j1 else j2, v)
  end.

Definition op_reg (o : op) : nat := match o with OInc x _ | ODec x _ | OTest x _ _ => x end.

Fixpoint size (s : stmt) : nat :=
  match s with
  | Skip | Inc _ | Dec _ => 1
  | Seq a b | IfZ _ a b => 1 + size a + size b
  | While _ b => 1 + size b
  end.

(** [compile s p e]: the code for [s] placed at position [p], going on to
    [e] when it is done. *)
Fixpoint compile (s : stmt) (p e : nat) : list op :=
  match s with
  | Skip => [OTest 0 e e]
  | Inc x => [OInc x e]
  | Dec x => [ODec x e]
  | Seq a b => OTest 0 (S p) (S p) :: compile a (S p) (S p + size a) ++ compile b (S p + size a) e
  | IfZ x a b => OTest x (S p) (S p + size a) :: compile a (S p) e ++ compile b (S p + size a) e
  | While x b => OTest x e (S p) :: compile b (S p) p
  end.

Lemma compile_length : forall s p e, length (compile s p e) = size s.
Proof.
  induction s; intros; simpl; try reflexivity; rewrite ?app_length, ?IHs1, ?IHs2, ?IHs; reflexivity.
Qed.

Definition at_ (code : list op) (p : nat) (l : list op) : Prop :=
  forall i, i < length l -> nth_error code (p + i) = nth_error l i.

Definition placed (code : list op) (s : stmt) (p e : nat) : Prop := at_ code p (compile s p e).

Lemma at_app : forall code p l1 l2, at_ code p (l1 ++ l2) ->
  at_ code p l1 /\ at_ code (p + length l1) l2.
Proof.
  intros code p l1 l2 H. split.
  - intros i Hi. rewrite H by (rewrite app_length; lia). rewrite nth_error_app1 by lia. reflexivity.
  - intros i Hi. rewrite <- Nat.add_assoc, H by (rewrite app_length; lia).
    rewrite nth_error_app2 by lia. f_equal. lia.
Qed.

Lemma at_eq : forall code p p' l, at_ code p l -> p = p' -> at_ code p' l.
Proof. intros; subst; assumption. Qed.

Lemma placed_seq : forall code a b p e, placed code (Seq a b) p e ->
  placed code a (S p) (S p + size a) /\ placed code b (S p + size a) e.
Proof.
  intros code a b p e H. unfold placed in *. simpl compile in H.
  change (at_ code p (?o :: ?l)) with (at_ code p ([o] ++ l)) in H.
  destruct (at_app _ _ _ _ H) as [_ H2]. destruct (at_app _ _ _ _ H2) as [Ha Hb].
  rewrite compile_length in Hb. simpl length in Ha, Hb.
  split; eapply at_eq; eauto; lia.
Qed.

Lemma placed_ifz : forall code x a b p e, placed code (IfZ x a b) p e ->
  placed code a (S p) e /\ placed code b (S p + size a) e.
Proof.
  intros code x a b p e H. unfold placed in *. simpl compile in H.
  change (at_ code p (?o :: ?l)) with (at_ code p ([o] ++ l)) in H.
  destruct (at_app _ _ _ _ H) as [_ H2]. destruct (at_app _ _ _ _ H2) as [Ha Hb].
  rewrite compile_length in Hb. simpl length in Ha, Hb.
  split; eapply at_eq; eauto; lia.
Qed.

Lemma placed_while : forall code x b p e, placed code (While x b) p e -> placed code b (S p) p.
Proof.
  intros code x b p e H. unfold placed in *. simpl compile in H.
  change (at_ code p (?o :: ?l)) with (at_ code p ([o] ++ l)) in H.
  destruct (at_app _ _ _ _ H) as [_ H2]. simpl length in H2. eapply at_eq; eauto; lia.
Qed.

Lemma placed_head : forall code s p e, placed code s p e ->
  nth_error code p = nth_error (compile s p e) 0.
Proof.
  intros code s p e H. rewrite <- (Nat.add_0_r p) at 1. apply H.
  rewrite compile_length. destruct s; simpl; lia.
Qed.

(** The rest of the work, as positions: [conts code pc k fin] says the work
    list [k] starts at [pc] and the last of it hands over to [fin]. *)
Fixpoint conts (code : list op) (pc : nat) (k : list stmt) (fin : nat) : Prop :=
  match k with
  | [] => pc = fin
  | s :: k' => exists e, placed code s pc e /\ conts code e k' fin
  end.

Lemma wsteps_S : forall n c, wsteps (S n) c = wstep (wsteps n c).
Proof. reflexivity. Qed.

(** One program step is one flat step. *)
Lemma conts_step : forall code pc s k fin v,
  conts code pc (s :: k) fin ->
  exists o, nth_error code pc = Some o /\
            conts code (fst (opstep o v)) (fst (wstep (s :: k, v))) fin /\
            snd (opstep o v) = snd (wstep (s :: k, v)).
Proof.
  intros code pc s k fin v [e [Hp Hk]]. pose proof (placed_head code s pc e Hp) as Hh.
  destruct s as [| x | x | a b | x a b | x b]; simpl in Hh.
  - exists (OTest 0 e e). split; [exact Hh |]. simpl. destruct (v 0 =? 0); auto.
  - exists (OInc x e). split; [exact Hh |]. simpl. auto.
  - exists (ODec x e). split; [exact Hh |]. simpl. auto.
  - exists (OTest 0 (S pc) (S pc)). split; [exact Hh |].
    destruct (placed_seq code a b pc e Hp) as [Ha Hb].
    cbn [opstep wstep fst snd]. split; [| destruct (v 0 =? 0); reflexivity].
    replace (if v 0 =? 0 then S pc else S pc) with (S pc) by (destruct (v 0 =? 0); reflexivity).
    exists (S pc + size a). split; [exact Ha |]. exists e. split; assumption.
  - exists (OTest x (S pc) (S pc + size a)). split; [exact Hh |].
    destruct (placed_ifz code x a b pc e Hp) as [Ha Hb].
    cbn [opstep wstep fst snd]. destruct (v x =? 0); simpl; (split; [| reflexivity]);
      exists e; split; assumption.
  - exists (OTest x e (S pc)). split; [exact Hh |].
    pose proof (placed_while code x b pc e Hp) as Hb.
    cbn [opstep wstep fst snd]. destruct (v x =? 0); simpl; (split; [| reflexivity]).
    + exact Hk.
    + exists pc. split; [exact Hb |]. exists e. split; assumption.
Qed.

(** * The Turing machine *)

(** Four states for each position.  [r = 0] starts the routine. *)
Definition gadget (pc : nat) (o : op) (r sy : nat) : option TM_Transition :=
  match o, r with
  | OTest x j1 j2, 0 => tr sy Stay (4 * (if Nat.testbit sy (S x) then j2 else j1))
  | OInc x j, 0 => if Nat.testbit sy (S x) then tr sy R (4 * pc)
                   else tr (Nat.setbit sy (S x)) Stay (S (4 * pc))
  | OInc x j, 1 => if Nat.testbit sy 0 then tr sy Stay (4 * j) else tr sy L (S (4 * pc))
  | ODec x j, 0 => if Nat.testbit sy (S x) then tr sy R (4 * pc)
                   else if Nat.testbit sy 0 then tr sy Stay (4 * j)
                   else tr sy L (S (4 * pc))
  | ODec x j, 1 => tr (Nat.clearbit sy (S x)) Stay (S (S (4 * pc)))
  | ODec x j, 2 => if Nat.testbit sy 0 then tr sy Stay (4 * j) else tr sy L (S (S (4 * pc)))
  | _, _ => None
  end.

Definition wdelta (K : nat) (code : list op) : TM_Delta := fun q sy =>
  if Nat.ltb sy (2 ^ S K) then
    match nth_error code (q / 4) with
    | Some o => gadget (q / 4) o (q mod 4) sy
    | None => None
    end
  else None.

Lemma div4 : forall pc r, r < 4 -> (4 * pc + r) / 4 = pc /\ (4 * pc + r) mod 4 = r.
Proof.
  intros pc r Hr. split.
  - symmetry. apply (Nat.div_unique _ _ _ r); lia.
  - symmetry. apply (Nat.mod_unique _ _ pc); lia.
Qed.

Lemma wdelta_at : forall K code pc o r sy, nth_error code pc = Some o -> r < 4 -> sy < 2 ^ S K ->
  wdelta K code (4 * pc + r) sy = gadget pc o r sy.
Proof.
  intros K code pc o r sy Ho Hr Hs. unfold wdelta. destruct (div4 pc r Hr) as [Hd Hm].
  rewrite Hd, Hm, Ho. destruct (Nat.ltb_spec sy (2 ^ S K)); [reflexivity | lia].
Qed.

Lemma wdelta_at0 : forall K code pc o sy, nth_error code pc = Some o -> sy < 2 ^ S K ->
  wdelta K code (4 * pc) sy = gadget pc o 0 sy.
Proof. intros. rewrite <- (wdelta_at K code pc o 0 sy) by (auto || lia). f_equal. lia. Qed.

Lemma wdelta_at1 : forall K code pc o sy, nth_error code pc = Some o -> sy < 2 ^ S K ->
  wdelta K code (S (4 * pc)) sy = gadget pc o 1 sy.
Proof. intros. rewrite <- (wdelta_at K code pc o 1 sy) by (auto || lia). f_equal. lia. Qed.

Lemma wdelta_at2 : forall K code pc o sy, nth_error code pc = Some o -> sy < 2 ^ S K ->
  wdelta K code (S (S (4 * pc))) sy = gadget pc o 2 sy.
Proof. intros. rewrite <- (wdelta_at K code pc o 2 sy) by (auto || lia). f_equal. lia. Qed.

Lemma wdelta_end : forall K code pc sy, length code <= pc -> wdelta K code (4 * pc) sy = None.
Proof.
  intros K code pc sy Hpc. unfold wdelta. destruct (div4 pc 0 ltac:(lia)) as [Hd _].
  rewrite Nat.add_0_r in Hd. rewrite Hd. rewrite (proj2 (nth_error_None code pc) Hpc).
  destruct (_ <? _); reflexivity.
Qed.

Lemma wdelta_bounded : forall K code q sy, wdelta K code q sy <> None ->
  q < 4 * length code /\ sy < 2 ^ S K.
Proof.
  intros K code q sy H. unfold wdelta in H. destruct (Nat.ltb_spec sy (2 ^ S K)); [| congruence].
  split; [| assumption].
  destruct (nth_error code (q / 4)) eqn:E; [| congruence].
  assert (q / 4 < length code) by (apply nth_error_Some; congruence).
  destruct (Nat.lt_ge_cases q (4 * length code)) as [Hq | Hq]; [exact Hq |].
  assert (length code <= q / 4).
  { rewrite <- (Nat.div_mul (length code) 4) by lia. apply Nat.Div0.div_le_mono. lia. }
  lia.
Qed.

Section Gadgets.

Variable K : nat.
Variable code : list op.
Let d := wdelta K code.

Definition bconf (pc : nat) (t : Tape) : TM_Config := {| tm_state := 4 * pc; tm_tape := t |}.

(** The routine at a position carries out its step, from cell 0 back to
    cell 0, in at least one move. *)
Lemma gadget_run : forall pc o v t, nth_error code pc = Some o -> op_reg o < K ->
  rep t (cellv K v) 0 ->
  exists n t', 1 <= n /\ reach d (bconf pc t) n (bconf (fst (opstep o v)) t') /\
               rep t' (cellv K (snd (opstep o v))) 0.
Proof.
  intros pc o v t Ho Hx Hr. destruct o as [x j | x j | x j1 j2]; simpl in Hx.
  - (* add one *)
    set (m := v x).
    destruct (scan_right d (4 * pc) (cellv K v) m 0 t Hr) as [t1 [Hr1 R1]].
    { intros i _ Hi. unfold d. rewrite (wdelta_at0 K code pc _ _ Ho) by apply cellv_lt.
      cbn [gadget]. rewrite cellv_bitS by exact Hx. destruct (Nat.ltb_spec i (v x)); [reflexivity | lia]. }
    simpl in Hr1.
    set (v' := upd v x (S (v x))).
    assert (S1 : tm_step d (bconf pc t1) =
                 Some {| tm_state := S (4 * pc);
                         tm_tape := move_tape Stay (write_tape (Nat.setbit (cellv K v m) (S x)) t1) |}).
    { apply (rep_step d _ t1 (cellv K v) m). exact Hr1. unfold d.
      rewrite (wdelta_at0 K code pc _ _ Ho) by apply cellv_lt.
      cbn [gadget]. rewrite cellv_bitS by exact Hx. destruct (Nat.ltb_spec m (v x)); [unfold m in *; lia | reflexivity]. }
    assert (Hr2 : rep (move_tape Stay (write_tape (Nat.setbit (cellv K v m) (S x)) t1)) (cellv K v') m).
    { apply rep_stay. eapply rep_ext; [| apply rep_write; exact Hr1].
      intro i. destruct (Nat.eq_dec i m) as [-> | Hne].
      - rewrite Nat.eqb_refl. unfold v', m. apply cellv_inc_at. exact Hx.
      - rewrite (proj2 (Nat.eqb_neq i m) Hne). unfold v'. symmetry. apply cellv_inc_other. exact Hne. }
    replace m with (0 + m) in Hr2 at 2 by lia.
    destruct (scan_left d (S (4 * pc)) (cellv K v') m 0 _ Hr2) as [t3 [Hr3 R3]].
    { intros i Hi1 Hi2. unfold d. rewrite (wdelta_at1 K code pc _ _ Ho) by apply cellv_lt.
      cbn [gadget]. rewrite cellv_bit0. destruct (Nat.eqb_spec i 0); [lia | reflexivity]. }
    assert (S4 : tm_step d {| tm_state := S (4 * pc); tm_tape := t3 |} =
                 Some {| tm_state := 4 * j; tm_tape := move_tape Stay (write_tape (cellv K v' 0) t3) |}).
    { apply (rep_step d _ t3 (cellv K v') 0). exact Hr3. unfold d.
      rewrite (wdelta_at1 K code pc _ _ Ho) by apply cellv_lt.
      cbn [gadget]. rewrite cellv_bit0. reflexivity. }
    rewrite (rep_write_same t3 _ 0 Hr3) in S4.
    exists (m + 1 + m + 1), t3. split; [lia |]. split; [| exact Hr3].
    eapply reach_trans; [eapply reach_trans; [eapply reach_trans |] |].
    + exact R1.
    + apply reach_step. exact S1.
    + exact R3.
    + apply reach_step. exact S4.
  - (* take one away *)
    set (m := v x).
    destruct (scan_right d (4 * pc) (cellv K v) m 0 t Hr) as [t1 [Hr1 R1]].
    { intros i _ Hi. unfold d. rewrite (wdelta_at0 K code pc _ _ Ho) by apply cellv_lt.
      cbn [gadget]. rewrite cellv_bitS by exact Hx. destruct (Nat.ltb_spec i (v x)); [reflexivity | lia]. }
    simpl in Hr1.
    destruct m as [|m'] eqn:Em.
    + (* the register was already 0 *)
      assert (S1 : tm_step d (bconf pc t1) =
                   Some {| tm_state := 4 * j; tm_tape := move_tape Stay (write_tape (cellv K v 0) t1) |}).
      { apply (rep_step d _ t1 (cellv K v) 0). exact Hr1. unfold d.
        rewrite (wdelta_at0 K code pc _ _ Ho) by apply cellv_lt.
        cbn [gadget]. rewrite cellv_bitS by exact Hx. rewrite cellv_bit0.
        destruct (Nat.ltb_spec 0 (v x)); [unfold m in *; lia | reflexivity]. }
      rewrite (rep_write_same t1 _ 0 Hr1) in S1.
      exists 1, t1. split; [lia |]. split.
      * replace 1 with (0 + 1) by lia. eapply reach_trans; [exact R1 | apply reach_step; exact S1].
      * eapply rep_ext; [| exact Hr1]. intro i. simpl. apply cellv_ext. intros y Hy.
        destruct (Nat.eq_dec y x) as [-> | Hne]; [rewrite upd_eq | rewrite upd_neq by exact Hne; reflexivity].
        unfold m in Em. rewrite Em. reflexivity.
    + set (v' := upd v x (pred (v x))).
      assert (Hvx : v x = S m') by exact Em.
      assert (S1 : tm_step d (bconf pc t1) =
                   Some {| tm_state := S (4 * pc);
                           tm_tape := move_tape L (write_tape (cellv K v (S m')) t1) |}).
      { apply (rep_step d _ t1 (cellv K v) (S m')). exact Hr1. unfold d.
        rewrite (wdelta_at0 K code pc _ _ Ho) by apply cellv_lt.
        cbn [gadget]. rewrite cellv_bitS by exact Hx. rewrite cellv_bit0.
        destruct (Nat.ltb_spec (S m') (v x)); [lia |]. reflexivity. }
      rewrite (rep_write_same t1 _ _ Hr1) in S1.
      pose proof (rep_L t1 (cellv K v) m' Hr1) as Hr2.
      assert (S2 : tm_step d {| tm_state := S (4 * pc); tm_tape := move_tape L t1 |} =
                   Some {| tm_state := S (S (4 * pc));
                           tm_tape := move_tape Stay (write_tape (Nat.clearbit (cellv K v m') (S x))
                                                                 (move_tape L t1)) |}).
      { apply (rep_step d _ _ (cellv K v) m'). exact Hr2. unfold d.
        rewrite (wdelta_at1 K code pc _ _ Ho) by apply cellv_lt. reflexivity. }
      assert (Hr3 : rep (move_tape Stay (write_tape (Nat.clearbit (cellv K v m') (S x)) (move_tape L t1)))
                        (cellv K v') m').
      { apply rep_stay. eapply rep_ext; [| apply rep_write; exact Hr2].
        intro i. destruct (Nat.eq_dec i m') as [-> | Hne].
        - rewrite Nat.eqb_refl. unfold v'. apply cellv_dec_at; assumption.
        - rewrite (proj2 (Nat.eqb_neq i m') Hne). unfold v'. symmetry. apply cellv_dec_other. rewrite Hvx. exact Hne. }
      replace m' with (0 + m') in Hr3 at 2 by lia.
      destruct (scan_left d (S (S (4 * pc))) (cellv K v') m' 0 _ Hr3) as [t4 [Hr4 R4]].
      { intros i Hi1 Hi2. unfold d. rewrite (wdelta_at2 K code pc _ _ Ho) by apply cellv_lt.
        cbn [gadget]. rewrite cellv_bit0. destruct (Nat.eqb_spec i 0); [lia | reflexivity]. }
      assert (S5 : tm_step d {| tm_state := S (S (4 * pc)); tm_tape := t4 |} =
                   Some {| tm_state := 4 * j; tm_tape := move_tape Stay (write_tape (cellv K v' 0) t4) |}).
      { apply (rep_step d _ t4 (cellv K v') 0). exact Hr4. unfold d.
        rewrite (wdelta_at2 K code pc _ _ Ho) by apply cellv_lt.
        cbn [gadget]. rewrite cellv_bit0. reflexivity. }
      rewrite (rep_write_same t4 _ 0 Hr4) in S5.
      exists (S m' + 1 + 1 + m' + 1), t4. split; [lia |]. split; [| exact Hr4].
      eapply reach_trans; [eapply reach_trans; [eapply reach_trans; [eapply reach_trans |] |] |].
      * exact R1.
      * apply reach_step. exact S1.
      * apply reach_step. exact S2.
      * exact R4.
      * apply reach_step. exact S5.
  - (* test *)
    assert (S1 : tm_step d (bconf pc t) =
                 Some {| tm_state := 4 * (if Nat.eqb (v x) 0 then j1 else j2);
                         tm_tape := move_tape Stay (write_tape (cellv K v 0) t) |}).
    { apply (rep_step d _ t (cellv K v) 0). exact Hr. unfold d.
      rewrite (wdelta_at0 K code pc _ _ Ho) by apply cellv_lt.
      cbn [gadget]. rewrite cellv_bitS by exact Hx.
      destruct (Nat.ltb_spec 0 (v x)), (Nat.eqb_spec (v x) 0); try lia; reflexivity. }
    rewrite (rep_write_same t _ 0 Hr) in S1.
    exists 1, t. split; [lia |]. split; [apply reach_step; exact S1 | exact Hr].
Qed.

End Gadgets.

(** * The compiled machine *)

Fixpoint wvars (K : nat) (s : stmt) : Prop :=
  match s with
  | Skip => True
  | Inc x | Dec x => x < K
  | Seq a b => wvars K a /\ wvars K b
  | IfZ x a b => x < K /\ wvars K a /\ wvars K b
  | While x b => x < K /\ wvars K b
  end.

Fixpoint maxvar (s : stmt) : nat :=
  match s with
  | Skip => 0
  | Inc x | Dec x => x
  | Seq a b => Nat.max (maxvar a) (maxvar b)
  | IfZ x a b => Nat.max x (Nat.max (maxvar a) (maxvar b))
  | While x b => Nat.max x (maxvar b)
  end.

Lemma wvars_mono : forall s K K', K <= K' -> wvars K s -> wvars K' s.
Proof. induction s; simpl; intuition (eauto; lia). Qed.

Lemma wvars_maxvar : forall s, wvars (S (maxvar s)) s.
Proof.
  induction s as [| x | x | a IHa b IHb | x a IHa b IHb | x b IHb]; simpl; try lia; try exact I.
  - split; [apply (wvars_mono a (S (maxvar a))) | apply (wvars_mono b (S (maxvar b)))]; auto; lia.
  - split; [lia | split; [apply (wvars_mono a (S (maxvar a))) | apply (wvars_mono b (S (maxvar b)))]; auto; lia].
  - split; [lia | apply (wvars_mono b (S (maxvar b))); auto; lia].
Qed.

Lemma compile_regs : forall K s p e o, 0 < K -> wvars K s -> In o (compile s p e) -> op_reg o < K.
Proof.
  intros K s. induction s; intros p e o HK Hw Hin; simpl in Hw, Hin;
    repeat match goal with H : _ /\ _ |- _ => destruct H end.
  - destruct Hin as [<- | []]. exact HK.
  - destruct Hin as [<- | []]. exact Hw.
  - destruct Hin as [<- | []]. exact Hw.
  - destruct Hin as [<- | Hin]; [exact HK |]. apply in_app_or in Hin. destruct Hin; eauto.
  - destruct Hin as [<- | Hin]; [simpl; assumption |]. apply in_app_or in Hin. destruct Hin; eauto.
  - destruct Hin as [<- | Hin]; [simpl; assumption |]. eauto.
Qed.

(** The registers [0 .. K-1] written down the tape. *)
Definition bnd (K : nat) (v : store) : nat := list_max (map v (seq 0 K)).

Lemma bnd_ge : forall K v x, x < K -> v x <= bnd K v.
Proof.
  intros K v x Hx. unfold bnd.
  pose proof (proj1 (list_max_le (map v (seq 0 K)) _) (le_n _)) as H.
  rewrite Forall_forall in H. apply H. apply in_map. apply in_seq. lia.
Qed.

Definition win (K : nat) (v : store) : list Symbol := map (cellv K v) (seq 0 (S (bnd K v))).

Lemma win_rep : forall K v, rep (tm_tape (tm_input (win K v))) (cellv K v) 0.
Proof.
  intros K v. exists (bnd K v). split.
  - intros i Hi. apply cellv_zero; [lia |]. intros x Hx. pose proof (bnd_ge K v x Hx). lia.
  - reflexivity.
Qed.

(** Reading register [x] off a tape: the marked cells from the head on. *)
Fixpoint lead (x : nat) (l : list nat) : nat :=
  match l with [] => 0 | a :: r => if Nat.testbit a (S x) then S (lead x r) else 0 end.

Definition tread (x : nat) (t : Tape) : nat := lead x (tape_head t :: tape_right t).

Lemma lead_seq : forall K v x, x < K -> forall len a, a <= v x -> v x <= a + len ->
  lead x (map (cellv K v) (seq a len)) = v x - a.
Proof.
  intros K v x Hx len. induction len as [|len IH]; intros a H1 H2.
  - simpl. lia.
  - cbn [seq map lead]. rewrite cellv_bitS by exact Hx. destruct (Nat.ltb_spec a (v x)).
    + rewrite IH by lia. lia.
    + lia.
Qed.

Lemma tread_rep : forall K v t x, rep t (cellv K v) 0 -> x < K -> tread x t = v x.
Proof.
  intros K v t x [m [Hz ->]] Hx. unfold tread, mk_tape. cbn [tape_head tape_right].
  change (cellv K v 0 :: map (cellv K v) (seq 1 m)) with (map (cellv K v) (seq 0 (S m))).
  assert (v x <= S m).
  { destruct (Nat.le_gt_cases (v x) (S m)) as [H | H]; [exact H |].
    specialize (Hz (S m) ltac:(lia)). exfalso.
    assert (Nat.testbit (cellv K v (S m)) (S x) = true).
    { rewrite cellv_bitS by exact Hx. apply Nat.ltb_lt. exact H. }
    rewrite Hz, Nat.testbit_0_l in H0. discriminate. }
  rewrite lead_seq by lia. lia.
Qed.

(** * Finding the first time *)

Lemma bounded_search : forall (Q : nat -> Prop), (forall n, Q n \/ ~ Q n) ->
  forall n, (forall k, k <= n -> ~ Q k) \/
            (exists m, Q m /\ m <= n /\ forall k, k < m -> ~ Q k).
Proof.
  intros Q Hd n. induction n as [|n IH].
  - destruct (Hd 0) as [H | H].
    + right. exists 0. split; [exact H | split; [lia | intros; lia]].
    + left. intros k Hk. assert (k = 0) by lia. subst. exact H.
  - destruct IH as [Hall | [m [Qm [Hm Hb]]]].
    + destruct (Hd (S n)) as [H | H].
      * right. exists (S n). split; [exact H | split; [lia |]]. intros k Hk. apply Hall. lia.
      * left. intros k Hk. destruct (Nat.eq_dec k (S n)) as [-> | Hne]; [exact H |]. apply Hall. lia.
    + right. exists m. split; [exact Qm | split; [lia | exact Hb]].
Qed.

Definition whalt_at (P : stmt) (v : store) (n : nat) : Prop := fst (wsteps n ([P], v)) = [].

Lemma whalt_dec : forall P v n, whalt_at P v n \/ ~ whalt_at P v n.
Proof.
  intros P v n. unfold whalt_at. destruct (fst (wsteps n ([P], v))); [left; reflexivity | right; discriminate].
Qed.

Section Compiled.

Variable P : stmt.
Variable K : nat.
Hypothesis HK : 0 < K.
Hypothesis HP : wvars K P.

Let code := compile P 0 (size P).
Let d := wdelta K code.

Lemma code_regs : forall pc o, nth_error code pc = Some o -> op_reg o < K.
Proof. intros pc o H. apply (compile_regs K P 0 (size P)); auto. eapply nth_error_In. exact H. Qed.

Lemma code_length : length code = size P.
Proof. apply compile_length. Qed.

(** Every program step is carried out by the machine in at least one move. *)
Theorem compile_simulates : forall v n,
  (forall k, k < n -> fst (wsteps k ([P], v)) <> []) ->
  exists T pc t, n <= T /\
    reach d (tm_input (win K v)) T (bconf pc t) /\
    conts code pc (fst (wsteps n ([P], v))) (size P) /\
    rep t (cellv K (snd (wsteps n ([P], v)))) 0.
Proof.
  intros v n. induction n as [|n IH]; intro Hrun.
  - exists 0, 0, (tm_tape (tm_input (win K v))). split; [lia |]. split.
    + split; [reflexivity | intros; lia].
    + split; [| apply win_rep]. simpl. exists (size P). split; [| reflexivity].
      intros i Hi. reflexivity.
  - destruct IH as [T [pc [t [HT [Hreach [Hc Hr]]]]]]; [intros k Hk; apply Hrun; lia |].
    destruct (wsteps n ([P], v)) as [k w] eqn:Ew. simpl in Hc, Hr.
    destruct k as [| s k]; [exfalso; apply (Hrun n); [lia | rewrite Ew; reflexivity] |].
    destruct (conts_step code pc s k (size P) w Hc) as [o [Ho [Hc' Hs']]].
    destruct (gadget_run K code pc o w t Ho (code_regs pc o Ho) Hr) as [g [t' [Hg [Rg Hr']]]].
    exists (T + g), (fst (opstep o w)), t'. split; [lia |]. split.
    + eapply reach_trans; [exact Hreach | exact Rg].
    + rewrite wsteps_S, Ew. split; [exact Hc' |]. rewrite <- Hs'. exact Hr'.
Qed.

Lemma halted_tm : forall t, tm_step d (bconf (size P) t) = None.
Proof.
  intro t. unfold tm_step, bconf. cbn [tm_state tm_tape]. unfold d. rewrite wdelta_end by (rewrite code_length; lia).
  reflexivity.
Qed.

(** A program that finishes makes the machine halt, holding its registers. *)
Theorem w_to_turing_halts : forall v v', exec P v v' ->
  exists t, tm_computes d (win K v) t /\ forall x, x < K -> tread x t = v' x.
Proof.
  intros v v' He. apply exec_iff_halts in He. destruct He as [n Hn].
  destruct (bounded_search (whalt_at P v) (whalt_dec P v) n) as [Hall | [m [Hm [Hmn Hb]]]].
  { exfalso. apply (Hall n (le_n n)). unfold whalt_at. rewrite Hn. reflexivity. }
  destruct (compile_simulates v m Hb) as [T [pc [t [_ [Hreach [Hc Hr]]]]]].
  unfold whalt_at in Hm.
  destruct (wsteps m ([P], v)) as [k w] eqn:Ew. simpl in Hm. subst k. simpl in Hc, Hr. subst pc.
  assert (w = v').
  { replace n with (m + (n - m)) in Hn by lia. rewrite wsteps_add, Ew, wsteps_halted in Hn.
    congruence. }
  subst w. exists t. split.
  - exists T, (bconf (size P) t). destruct Hreach as [Hit Hnh].
    split; [exact Hit |]. split; [apply halted_tm |]. split; [reflexivity |]. exact Hnh.
  - intros x Hx. apply (tread_rep K v' t x Hr Hx).
Qed.

(** A machine that halts came from a program that finishes with what the
    tape holds. *)
Theorem w_to_turing_back : forall v t, tm_computes d (win K v) t ->
  exists v', exec P v v' /\ forall x, x < K -> tread x t = v' x.
Proof.
  intros v t [T [c [Hc [Hs [Ht Hb]]]]].
  destruct (bounded_search (whalt_at P v) (whalt_dec P v) T) as [Hall | [m [Hm [HmT Hbm]]]].
  { exfalso. destruct (compile_simulates v (S T)) as [T' [pc [t' [HT' [[_ Hnh] _]]]]].
    - intros k Hk. apply Hall. lia.
    - apply (Hnh T); [lia |]. rewrite Hc. exact Hs. }
  destruct (compile_simulates v m Hbm) as [T0 [pc [t0 [_ [[Hit0 Hnh0] [Hc0 Hr0]]]]]].
  unfold whalt_at in Hm.
  destruct (wsteps m ([P], v)) as [k w] eqn:Ew. simpl in Hm. subst k. simpl in Hc0, Hr0. subst pc.
  assert (T0 = T).
  { destruct (Nat.lt_trichotomy T0 T) as [Hlt | [Heq | Hgt]]; [| exact Heq |].
    - exfalso. apply (Hb T0 Hlt). rewrite Hit0. apply halted_tm.
    - exfalso. apply (Hnh0 T Hgt). rewrite Hc. exact Hs. }
  subst T0. rewrite Hit0 in Hc. subst c. simpl in Ht. subst t0.
  exists w. split.
  - apply exec_iff_halts. exists m. exact Ew.
  - intros x Hx. apply (tread_rep K w t x Hr0 Hx).
Qed.

End Compiled.

(** The compiled program as a finite table. *)
Definition wtm (P : stmt) (K : nat) : ftm :=
  tabulate (wdelta K (compile P 0 (size P))) (4 * size P) (2 ^ S K).

Lemma wtm_delta : forall P K q s,
  ftm_delta (wtm P K) q s = wdelta K (compile P 0 (size P)) q s.
Proof.
  intros P K. unfold wtm. apply tabulate_ok. intros q s H.
  pose proof (wdelta_bounded K _ q s H) as Hb. rewrite compile_length in Hb. exact Hb.
Qed.

Theorem w_to_turing : forall P K, 0 < K -> wvars K P -> forall v,
  (forall v', exec P v v' ->
     exists t, tm_computes (ftm_delta (wtm P K)) (win K v) t /\ forall x, x < K -> tread x t = v' x) /\
  (forall t, tm_computes (ftm_delta (wtm P K)) (win K v) t ->
     exists v', exec P v v' /\ forall x, x < K -> tread x t = v' x).
Proof.
  intros P K HK HP v. split.
  - intros v' He. destruct (w_to_turing_halts P K HK HP v v' He) as [t [Ht Hx]].
    exists t. split; [| exact Hx]. apply (tm_computes_ext _ _ (wtm_delta P K)). exact Ht.
  - intros t Ht. apply (tm_computes_ext _ _ (wtm_delta P K)) in Ht.
    exact (w_to_turing_back P K HK HP v t Ht).
Qed.
