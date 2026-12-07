(* SCOPE NOTE: standalone proof scope. A short check written beside the book: it states its own machine and conditions as hypotheses and uses only the Coq standard library, so it does not import the foundation chain. *)
(* Chapter twenty-two: the butterfly on numbers that wrap around. On whole numbers that wrap around at a power
   of two the plain butterfly sends exactly two pairs to one, and the transform built from it on 2^d registers
   wide enough to count to 2^d sends exactly 2^(d 2^(d-1)) inputs to each output it reaches. *)

From Coq Require Import ZArith List Lia PeanoNat.
Import ListNotations.
Open Scope Z_scope.

(* ------------------------------------------------------------------ *)
(* Part 1. The registers, the butterfly and the transform.             *)
(* ------------------------------------------------------------------ *)

(* A row of 2^d registers. One register holds a whole number. A row of 2^(d+1) registers is its first half
   and its second half, so register i of the first half and register i of the second half are registers
   i and i + 2^d of the row. *)
Fixpoint vec (d : nat) : Type :=
  match d with
  | O => Z
  | S d' => (vec d' * vec d')%type
  end.

(* A row is valid when every register holds a number from 0 up to m - 1. On two registers, valid m 1 (a, b)
   reads 0 <= a < m and 0 <= b < m. *)
Fixpoint valid (m : Z) (d : nat) : vec d -> Prop :=
  match d with
  | O => fun a => 0 <= a < m
  | S d' => fun v => let (x, y) := v in valid m d' x /\ valid m d' y
  end.

(* The plain butterfly on numbers that wrap around at m: the sum and the difference. *)
Definition butterfly (m : Z) (p : Z * Z) : Z * Z :=
  let (a, b) := p in ((a + b) mod m, (a - b) mod m).

(* One layer on two rows x and y of 2^d registers each: a butterfly on register i of x and register i of y,
   for every i. The sums go to the first row and the differences to the second. *)
Fixpoint layer (m : Z) (d : nat) : vec d * vec d -> vec d * vec d :=
  match d with
  | O => butterfly m
  | S d' => fun v =>
      let '((x1, x2), (y1, y2)) := v in
      let (s1, t1) := layer m d' (x1, y1) in
      let (s2, t2) := layer m d' (x2, y2) in
      ((s1, s2), (t1, t2))
  end.

(* The transform on 2^d registers. On one register it does nothing. On 2^(d+1) registers it runs a butterfly
   on registers i and i + 2^d for every i below 2^d, and then the transform for d on each half. *)
Fixpoint wm (m : Z) (d : nat) : vec d -> vec d :=
  match d with
  | O => fun a => a
  | S d' => fun v => let (s, t) := layer m d' v in (wm m d' s, wm m d' t)
  end.

(* The number of butterflies the transform runs: on 2^(d+1) registers, 2^d in the first layer and then
   two transforms for d. *)
Fixpoint butterflies (d : nat) : nat :=
  match d with
  | O => O
  | S d' => (2 ^ d' + 2 * butterflies d')%nat
  end.

(* ------------------------------------------------------------------ *)
(* Part 2. Counting.                                                   *)
(* ------------------------------------------------------------------ *)

(* Exactly c things have the property P: a list with no repeats, of length c, holds just those things. *)
Definition count_is {A : Type} (P : A -> Prop) (c : nat) : Prop :=
  exists l : list A, NoDup l /\ length l = c /\ forall a, In a l <-> P a.

(* Two ways to keep a list free of repeats: map it one to one, or join it to a list it shares nothing with. *)
Lemma nodup_map : forall (A B : Type) (f : A -> B) (l : list A),
  (forall a a', In a l -> In a' l -> f a = f a' -> a = a') -> NoDup l -> NoDup (map f l).
Proof.
  intros A B f l Hinj Hl. induction Hl as [|a l Hna Hl IH]; simpl; constructor.
  - intro Hin. apply in_map_iff in Hin. destruct Hin as [a' [E Ha']].
    assert (Ea : a' = a) by (apply Hinj; [right; exact Ha' | left; reflexivity | exact E]).
    subst a'. exact (Hna Ha').
  - apply IH. intros x x' Hx Hx'. apply Hinj; right; assumption.
Qed.

Lemma nodup_app : forall (A : Type) (l l' : list A),
  NoDup l -> NoDup l' -> (forall a, In a l -> ~ In a l') -> NoDup (l ++ l').
Proof.
  intros A l l' Hl Hl' Hsep. induction Hl as [|a l Hna Hl IH]; simpl; [exact Hl'|]. constructor.
  - intro Hin. apply in_app_or in Hin. destruct Hin as [Hin|Hin]; [exact (Hna Hin)|].
    exact (Hsep a (or_introl eq_refl) Hin).
  - apply IH. intros x Hx. apply Hsep. right. exact Hx.
Qed.

(* Just one thing has the property. *)
Lemma count_one : forall (A : Type) (P : A -> Prop) (a0 : A),
  (forall a, P a <-> a = a0) -> count_is P 1.
Proof.
  intros A P a0 H. exists [a0]. split; [|split].
  - constructor; [intros []|constructor].
  - reflexivity.
  - intro a. rewrite H. simpl. split; [intros [E|[]]; symmetry; exact E | intro E; left; symmetry; exact E].
Qed.

(* Pairs: the counts multiply. *)
Lemma count_pairs : forall (A B : Type) (P : A -> Prop) (Q : B -> Prop) (a b : nat),
  count_is P a -> count_is Q b ->
  count_is (fun p : A * B => let (x, y) := p in P x /\ Q y) (a * b).
Proof.
  intros A B P Q a b [l [Hl [Ll Il]]] [l' [Hl' [Ll' Il']]].
  exists (list_prod l l'). split; [|split].
  - clear Ll Il. induction Hl as [|x l Hnx Hl IH]; simpl; [constructor|].
    apply nodup_app.
    + apply nodup_map; [|exact Hl']. intros y y' _ _ E. injection E as E. exact E.
    + exact IH.
    + intros [x' y'] H1 H2. apply in_map_iff in H1. destruct H1 as [y0 [E _]]. injection E as E _.
      apply in_prod_iff in H2. apply Hnx. rewrite E. apply H2.
  - rewrite prod_length, Ll, Ll'. reflexivity.
  - intros [x y]. rewrite in_prod_iff, Il, Il'. reflexivity.
Qed.

(* A map with a map back carries the count over. *)
Lemma count_carried : forall (A B : Type) (P : A -> Prop) (Q : B -> Prop) (f : A -> B) (g : B -> A)
  (c : nat), count_is P c ->
  (forall a, P a -> Q (f a) /\ g (f a) = a) ->
  (forall b, Q b -> P (g b) /\ f (g b) = b) ->
  count_is Q c.
Proof.
  intros A B P Q f g c [l [Hl [Ll Il]]] Hf Hg.
  exists (map f l). split; [|split].
  - apply nodup_map; [|exact Hl]. intros a a' Ha Ha' E. apply Il in Ha, Ha'.
    rewrite <- (proj2 (Hf a Ha)), <- (proj2 (Hf a' Ha')), E. reflexivity.
  - rewrite map_length. exact Ll.
  - intro b. rewrite in_map_iff. split.
    + intros [a [E Ha]]. subst b. apply Hf, Il, Ha.
    + intro Hb. destruct (Hg b Hb) as [Hp E]. exists (g b). split; [exact E | apply Il; exact Hp].
Qed.

(* ------------------------------------------------------------------ *)
(* Part 3. One butterfly.                                              *)
(* ------------------------------------------------------------------ *)

Lemma pow2_pos : forall j : nat, 0 < 2 ^ Z.of_nat j.
Proof. intro j. apply Z.pow_pos_nonneg; lia. Qed.

(* Two numbers less than 2 m apart that wrap to the same place are the same or m apart. *)
Lemma same_place_is_a_step : forall m x y, 0 < m -> - (2 * m) < x - y < 2 * m ->
  x mod m = y mod m -> x - y = - m \/ x - y = 0 \/ x - y = m.
Proof.
  intros m x y Hm Hr E.
  pose proof (Z_div_mod_eq_full x m) as Hx. pose proof (Z_div_mod_eq_full y m) as Hy.
  assert (Hq : x - y = m * (x / m - y / m)) by lia.
  set (q := x / m - y / m) in *.
  assert (Hb : -2 < q < 2) by nia.
  assert (Hc : q = -1 \/ q = 0 \/ q = 1) by lia.
  destruct Hc as [Hc|[Hc|Hc]]; rewrite Hc in Hq; lia.
Qed.

(* Half a turn: adding h and wrapping at m = 2 h goes up by h or down by h. *)
Lemma half_turn : forall h m a, 0 < h -> m = 2 * h -> 0 <= a < m ->
  (a < h /\ (a + h) mod m = a + h) \/ (h <= a /\ (a + h) mod m = a - h).
Proof.
  intros h m a Hh Em Ha. subst m. destruct (Z_lt_le_dec a h) as [L|L]; [left|right]; (split; [exact L|]).
  - apply Z.mod_small. lia.
  - replace (a + h) with (a - h + 1 * (2 * h)) by ring. rewrite Z_mod_plus_full. apply Z.mod_small. lia.
Qed.

(* With m = 2 h: the twin of (a, b) is another pair, and the pairs sent where (a, b) is sent are just
   these two. *)
Lemma butterfly_twin : forall h m a b, 0 < h -> m = 2 * h -> 0 <= a < m -> 0 <= b < m ->
  ((a + h) mod m, (b + h) mod m) <> (a, b) /\
  (forall p : Z * Z, valid m 1 p /\ butterfly m p = butterfly m (a, b) <->
                     p = (a, b) \/ p = ((a + h) mod m, (b + h) mod m)).
Proof.
  intros h m a b Hh Em Ha Hb. split.
  - intro E. injection E as E1 _. destruct (half_turn h m a Hh Em Ha) as [[_ E]|[_ E]]; rewrite E in E1; lia.
  - intros [a' b']. simpl. split.
    + intros [[Va Vb] E]. injection E as E1 E2.
      apply same_place_is_a_step in E1; [|lia|lia]. apply same_place_is_a_step in E2; [|lia|lia].
      destruct (half_turn h m a Hh Em Ha) as [[La Ea]|[La Ea]], (half_turn h m b Hh Em Hb) as [[Lb Eb]|[Lb Eb]];
        rewrite Ea, Eb; destruct E1 as [E1|[E1|E1]], E2 as [E2|[E2|E2]];
        first [left; f_equal; lia | right; f_equal; lia].
    + intros [E|E]; injection E as E1 E2; subst a' b'.
      * split; [split; assumption | reflexivity].
      * split; [split; apply Z.mod_pos_bound; lia|]. f_equal.
        -- rewrite Zplus_mod_idemp_l, Zplus_mod_idemp_r.
           replace (a + h + (b + h)) with (a + b + 1 * m) by lia. apply Z_mod_plus_full.
        -- rewrite Zminus_mod_idemp_l, Zminus_mod_idemp_r. f_equal. lia.
Qed.

(* A register holds a number below m = 2^k, with k at least 1. Take any pair the butterfly reaches, say
   the one that (a, b) is sent to. Exactly two pairs are sent to it: (a, b) and its twin half a turn away,
   ((a + m/2) mod m, (b + m/2) mod m). The two are different, and no other pair is sent there. *)
Theorem a_wraparound_butterfly_sends_two_pairs_to_one : forall (k : nat) (a b : Z),
  (1 <= k)%nat -> let m := 2 ^ Z.of_nat k in
  0 <= a < m -> 0 <= b < m ->
  let twin := ((a + m / 2) mod m, (b + m / 2) mod m) in
  twin <> (a, b) /\
  (forall p : Z * Z, valid m 1 p /\ butterfly m p = butterfly m (a, b) <-> p = (a, b) \/ p = twin) /\
  count_is (fun p : Z * Z => valid m 1 p /\ butterfly m p = butterfly m (a, b)) 2.
Proof.
  intros k a b Hk m. destruct k as [|k]; [lia|].
  pose proof (pow2_pos k) as Hh. set (h := 2 ^ Z.of_nat k) in *.
  assert (Em : m = 2 * h) by (unfold m, h; rewrite Nat2Z.inj_succ; apply Z.pow_succ_r; lia).
  clearbody m h.
  assert (Ed : m / 2 = h) by (rewrite Em, Z.mul_comm; apply Z.div_mul; lia). rewrite Ed.
  intros Ha Hb twin. subst twin. destruct (butterfly_twin h m a b Hh Em Ha Hb) as [Hne Hall].
  split; [exact Hne|]. split; [exact Hall|].
  exists [(a, b); ((a + h) mod m, (b + h) mod m)]. split; [|split].
  - constructor; [intros [E|[]]; exact (Hne E) | constructor; [intros []|constructor]].
  - reflexivity.
  - intro p. rewrite Hall. simpl. split.
    + intros [E|[E|[]]]; [left|right]; symmetry; exact E.
    + intros [E|E]; [left | right; left]; symmetry; exact E.
Qed.

(* ------------------------------------------------------------------ *)
(* Part 4. The same sums with no wrapping.                             *)
(* ------------------------------------------------------------------ *)

(* Register by register: the sum, the difference, the wrapped number, and the row of zeros. *)
Fixpoint zadd (d : nat) : vec d -> vec d -> vec d :=
  match d with
  | O => fun a b => a + b
  | S d' => fun x y => let (x1, x2) := x in let (y1, y2) := y in (zadd d' x1 y1, zadd d' x2 y2)
  end.

Fixpoint zsub (d : nat) : vec d -> vec d -> vec d :=
  match d with
  | O => fun a b => a - b
  | S d' => fun x y => let (x1, x2) := x in let (y1, y2) := y in (zsub d' x1 y1, zsub d' x2 y2)
  end.

Fixpoint vmod (m : Z) (d : nat) : vec d -> vec d :=
  match d with
  | O => fun a => a mod m
  | S d' => fun x => let (x1, x2) := x in (vmod m d' x1, vmod m d' x2)
  end.

Fixpoint vzero (d : nat) : vec d :=
  match d with
  | O => 0
  | S d' => (vzero d', vzero d')
  end.

(* The transform with no wrapping at all. *)
Fixpoint wz (d : nat) : vec d -> vec d :=
  match d with
  | O => fun a => a
  | S d' => fun v => let (x, y) := v in (wz d' (zadd d' x y), wz d' (zsub d' x y))
  end.

(* A wrapped row is valid, and wrapping leaves a valid row as it is. *)
Lemma valid_vmod : forall m d x, 0 < m -> valid m d (vmod m d x).
Proof.
  intros m d x Hm. revert x. induction d as [|d IH]; simpl.
  - intro a. apply Z.mod_pos_bound. exact Hm.
  - intros [x1 x2]. split; apply IH.
Qed.

Lemma vmod_valid : forall m d x, valid m d x -> vmod m d x = x.
Proof.
  induction d as [|d IH]; simpl.
  - intros a Ha. apply Z.mod_small. exact Ha.
  - intros [x1 x2] [H1 H2]. rewrite (IH x1 H1), (IH x2 H2). reflexivity.
Qed.

Lemma vmod_vmod : forall m d x, vmod m d (vmod m d x) = vmod m d x.
Proof.
  induction d as [|d IH]; simpl.
  - intro a. apply Zmod_mod.
  - intros [x1 x2]. rewrite !IH. reflexivity.
Qed.

(* Wrapping at 1 leaves only zeros. *)
Lemma vmod_one : forall d x, vmod 1 d x = vzero d.
Proof.
  induction d as [|d IH]; simpl.
  - intro a. apply Z.mod_1_r.
  - intros [x1 x2]. rewrite !IH. reflexivity.
Qed.

(* Rows that wrap to the same rows have sums, and differences, that wrap to the same row. *)
Lemma vmod_zadd_cong : forall m d x x' y y', vmod m d x = vmod m d x' -> vmod m d y = vmod m d y' ->
  vmod m d (zadd d x y) = vmod m d (zadd d x' y').
Proof.
  induction d as [|d IH]; simpl.
  - intros x x' y y' Hx Hy. rewrite (Zplus_mod x y), (Zplus_mod x' y'), Hx, Hy. reflexivity.
  - intros [x1 x2] [x1' x2'] [y1 y2] [y1' y2'] Hx Hy. injection Hx as Hx1 Hx2. injection Hy as Hy1 Hy2.
    f_equal; apply IH; assumption.
Qed.

Lemma vmod_zsub_cong : forall m d x x' y y', vmod m d x = vmod m d x' -> vmod m d y = vmod m d y' ->
  vmod m d (zsub d x y) = vmod m d (zsub d x' y').
Proof.
  induction d as [|d IH]; simpl.
  - intros x x' y y' Hx Hy. rewrite (Zminus_mod x y), (Zminus_mod x' y'), Hx, Hy. reflexivity.
  - intros [x1 x2] [x1' x2'] [y1 y2] [y1' y2'] Hx Hy. injection Hx as Hx1 Hx2. injection Hy as Hy1 Hy2.
    f_equal; apply IH; assumption.
Qed.

(* Add y back after taking it away, or take it away after adding it. *)
Lemma vmod_add_back : forall m d s y,
  vmod m d (zadd d (vmod m d (zsub d s y)) y) = vmod m d s.
Proof.
  induction d as [|d IH]; simpl.
  - intros s y. rewrite Zplus_mod_idemp_l. f_equal. lia.
  - intros [s1 s2] [y1 y2]. rewrite !IH. reflexivity.
Qed.

Lemma vmod_sub_back : forall m d x y,
  vmod m d (zsub d (vmod m d (zadd d x y)) y) = vmod m d x.
Proof.
  induction d as [|d IH]; simpl.
  - intros x y. rewrite Zminus_mod_idemp_l. f_equal. lia.
  - intros [x1 x2] [y1 y2]. rewrite !IH. reflexivity.
Qed.

(* Adding a row that wraps to zero changes nothing, and two rows that wrap to the same row differ by one
   that wraps to zero. *)
Lemma vmod_zero_add : forall m d u t, vmod m d u = vzero d -> vmod m d (zadd d u t) = vmod m d t.
Proof.
  induction d as [|d IH]; simpl.
  - intros u t Hu. rewrite <- Zplus_mod_idemp_l, Hu. reflexivity.
  - intros [u1 u2] [t1 t2] Hu. injection Hu as Hu1 Hu2. rewrite (IH u1 t1 Hu1), (IH u2 t2 Hu2). reflexivity.
Qed.

Lemma vmod_same_sub : forall m d u t, vmod m d u = vmod m d t -> vmod m d (zsub d u t) = vzero d.
Proof.
  induction d as [|d IH]; simpl.
  - intros u t H. rewrite Zminus_mod, H, Z.sub_diag. apply Zmod_0_l.
  - intros [u1 u2] [t1 t2] H. injection H as H1 H2. rewrite (IH u1 t1 H1), (IH u2 t2 H2). reflexivity.
Qed.

(* Sums and differences of sums and differences, taken in the other order. *)
Lemma swap_inner : forall d a b c e,
  zadd d (zadd d a b) (zadd d c e) = zadd d (zadd d a c) (zadd d b e) /\
  zsub d (zadd d a b) (zadd d c e) = zadd d (zsub d a c) (zsub d b e) /\
  zadd d (zsub d a b) (zsub d c e) = zsub d (zadd d a c) (zadd d b e) /\
  zsub d (zsub d a b) (zsub d c e) = zsub d (zsub d a c) (zsub d b e).
Proof.
  induction d as [|d IH]; simpl.
  - intros a b c e. lia.
  - intros [a1 a2] [b1 b2] [c1 c2] [e1 e2].
    destruct (IH a1 b1 c1 e1) as [P1 [P2 [P3 P4]]]. destruct (IH a2 b2 c2 e2) as [Q1 [Q2 [Q3 Q4]]].
    rewrite P1, P2, P3, P4, Q1, Q2, Q3, Q4. repeat split; reflexivity.
Qed.

(* With no wrapping the transform of a sum is the sum of the transforms, and the same for a difference. *)
Lemma wz_linear : forall d x y,
  wz d (zadd d x y) = zadd d (wz d x) (wz d y) /\ wz d (zsub d x y) = zsub d (wz d x) (wz d y).
Proof.
  induction d as [|d IH]; simpl.
  - intros x y. split; reflexivity.
  - intros [x1 x2] [y1 y2]. destruct (swap_inner d x1 y1 x2 y2) as [P1 [P2 [P3 P4]]].
    rewrite P1, P2, P3, P4.
    rewrite (proj1 (IH (zadd d x1 x2) (zadd d y1 y2))), (proj1 (IH (zsub d x1 x2) (zsub d y1 y2))).
    rewrite (proj2 (IH (zadd d x1 x2) (zadd d y1 y2))), (proj2 (IH (zsub d x1 x2) (zsub d y1 y2))).
    split; reflexivity.
Qed.

(* Rows that wrap to the same row have transforms that wrap to the same row. *)
Lemma wz_cong : forall m d x y, vmod m d x = vmod m d y -> vmod m d (wz d x) = vmod m d (wz d y).
Proof.
  induction d as [|d IH]; simpl.
  - intros x y H. exact H.
  - intros [x1 x2] [y1 y2] H. injection H as H1 H2.
    f_equal; apply IH; [apply vmod_zadd_cong | apply vmod_zsub_cong]; assumption.
Qed.

Lemma wz_vmod : forall m d x, vmod m d (wz d (vmod m d x)) = vmod m d (wz d x).
Proof. intros m d x. apply wz_cong, vmod_vmod. Qed.

(* A layer is the wrapped sums and the wrapped differences. *)
Lemma layer_eq : forall m d x y, layer m d (x, y) = (vmod m d (zadd d x y), vmod m d (zsub d x y)).
Proof.
  induction d as [|d IH]; simpl.
  - reflexivity.
  - intros [x1 x2] [y1 y2]. rewrite !IH. reflexivity.
Qed.

(* On a valid row the transform is the one with no wrapping, wrapped at the end. *)
Lemma wm_wz : forall m d x, 0 < m -> valid m d x -> wm m d x = vmod m d (wz d x).
Proof.
  intros m d x Hm. revert x. induction d as [|d IH]; simpl.
  - intros a Ha. symmetry. apply Z.mod_small. exact Ha.
  - intros [x1 x2] _. rewrite layer_eq. rewrite !IH by (apply valid_vmod; exact Hm).
    rewrite !wz_vmod. reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* Part 5. The rows sent to zero.                                      *)
(* ------------------------------------------------------------------ *)

(* The valid rows whose transform wraps to zero. *)
Definition kernel (m : Z) (d : nat) (v : vec d) : Prop :=
  valid m d v /\ vmod m d (wz d v) = vzero d.

(* A number below 2 h is a number below h and one more bit. join puts them together; hi reads the bit. *)
Fixpoint join (h : Z) (d : nat) : vec d -> vec d -> vec d :=
  match d with
  | O => fun z e => z + h * e
  | S d' => fun z e => let (z1, z2) := z in let (e1, e2) := e in (join h d' z1 e1, join h d' z2 e2)
  end.

Fixpoint hi (h : Z) (d : nat) : vec d -> vec d :=
  match d with
  | O => fun y => y / h
  | S d' => fun y => let (y1, y2) := y in (hi h d' y1, hi h d' y2)
  end.

(* join and hi stay in range, and each undoes the other. *)
Lemma join_valid : forall h m d z e, 0 < h -> m = 2 * h -> valid h d z -> valid 2 d e ->
  valid m d (join h d z e).
Proof.
  intros h m d z e Hh Em. revert z e. induction d as [|d IH]; simpl.
  - intros z e Hz He. subst m. assert (Hc : e = 0 \/ e = 1) by lia. destruct Hc as [Hc|Hc]; rewrite Hc; lia.
  - intros [z1 z2] [e1 e2] [Hz1 Hz2] [He1 He2]. split; apply IH; assumption.
Qed.

Lemma join_split : forall h d z e, 0 < h -> valid h d z -> valid 2 d e ->
  vmod h d (join h d z e) = z /\ hi h d (join h d z e) = e.
Proof.
  intros h d z e Hh. revert z e. induction d as [|d IH]; simpl.
  - intros z e Hz He. split.
    + rewrite (Z.mul_comm h e), Z_mod_plus_full. apply Z.mod_small. exact Hz.
    + rewrite (Z.mul_comm h e), Z.div_add by lia. rewrite Z.div_small by exact Hz. reflexivity.
  - intros [z1 z2] [e1 e2] [Hz1 Hz2] [He1 He2].
    destruct (IH z1 e1 Hz1 He1) as [P1 P2]. destruct (IH z2 e2 Hz2 He2) as [Q1 Q2].
    rewrite P1, P2, Q1, Q2. split; reflexivity.
Qed.

Lemma split_join : forall h d y, join h d (vmod h d y) (hi h d y) = y.
Proof.
  induction d as [|d IH]; simpl.
  - intro y. pose proof (Z_div_mod_eq_full y h). lia.
  - intros [y1 y2]. rewrite !IH. reflexivity.
Qed.

Lemma hi_valid : forall h m d y, 0 < h -> m = 2 * h -> valid m d y -> valid 2 d (hi h d y).
Proof.
  intros h m d y Hh Em. revert y. induction d as [|d IH]; simpl.
  - intros y Hy. subst m. split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia].
  - intros [y1 y2] [H1 H2]. split; apply IH; assumption.
Qed.

(* Taking z and a bit away twice is taking z away twice, once the numbers wrap at m = 2 h. *)
Lemma sub_join_twice : forall h m d s z e, m = 2 * h ->
  vmod m d (zsub d (vmod m d (zsub d s (join h d z e))) (join h d z e)) =
  vmod m d (zsub d s (zadd d z z)).
Proof.
  intros h m d s z e Em. revert s z e. induction d as [|d IH]; simpl.
  - intros s z e. subst m. rewrite Zminus_mod_idemp_l.
    replace (s - (z + h * e) - (z + h * e)) with (s - (z + z) + (- e) * (2 * h)) by ring.
    apply Z_mod_plus_full.
  - intros [s1 s2] [z1 z2] [e1 e2]. rewrite !IH. reflexivity.
Qed.

(* Twice a row that wraps to zero at h wraps to zero at m = 2 h. *)
Lemma twice_wraps_to_zero : forall h m d u v, m = 2 * h -> vmod m d u = vzero d -> vmod h d v = vzero d ->
  vmod m d (zsub d u (zadd d v v)) = vzero d.
Proof.
  intros h m d u v Em. revert u v. induction d as [|d IH]; simpl.
  - intros u v Hu Hv. subst m.
    pose proof (Z_div_mod_eq_full u (2 * h)) as Eu. pose proof (Z_div_mod_eq_full v h) as Ev.
    replace (u - (v + v)) with ((u / (2 * h) - v / h) * (2 * h)) by lia. apply Z_mod_mult.
  - intros [u1 u2] [v1 v2] Hu Hv. injection Hu as Hu1 Hu2. injection Hv as Hv1 Hv2.
    rewrite (IH u1 v1 Hu1 Hv1), (IH u2 v2 Hu2 Hv2). reflexivity.
Qed.

(* If the sum and the difference both wrap to zero at m = 2 h, the second row wraps to zero at h. *)
Lemma half_wraps_to_zero : forall h m d u v, m = 2 * h ->
  vmod m d (zadd d u v) = vzero d -> vmod m d (zsub d u v) = vzero d -> vmod h d v = vzero d.
Proof.
  intros h m d u v Em. revert u v. induction d as [|d IH]; simpl.
  - intros u v Ha Hs. subst m.
    pose proof (Z_div_mod_eq_full (u + v) (2 * h)) as Ea. pose proof (Z_div_mod_eq_full (u - v) (2 * h)) as Es.
    assert (Ev : v = ((u + v) / (2 * h) - (u - v) / (2 * h)) * h) by lia.
    rewrite Ev. apply Z_mod_mult.
  - intros [u1 u2] [v1 v2] Ha Hs. injection Ha as Ha1 Ha2. injection Hs as Hs1 Hs2.
    rewrite (IH u1 v1 Ha1 Hs1), (IH u2 v2 Ha2 Hs2). reflexivity.
Qed.

(* The rows of bits on 2^d registers number 2^(2^d). *)
Lemma bits_count : forall d, count_is (valid 2 d) (2 ^ 2 ^ d).
Proof.
  induction d as [|d IH].
  - exists [0; 1]. split; [|split].
    + constructor; [intros [E|[]]; discriminate | constructor; [intros []|constructor]].
    + reflexivity.
    + intro a. simpl. lia.
  - replace (2 ^ 2 ^ S d)%nat with (2 ^ 2 ^ d * 2 ^ 2 ^ d)%nat.
    + exact (count_pairs _ _ _ _ _ _ IH IH).
    + rewrite <- Nat.pow_add_r. f_equal. simpl. lia.
Qed.

(* The step. A row of 2^(d+1) registers that wrap at m = 2 h is sent to zero just when it is made, in one
   way only, from a row s sent to zero at m, a row z sent to zero at h, and a row e of bits: the second
   half is y = z + h e and the first half is s - y. *)
Lemma kernel_step : forall h m d (a b c : nat), 0 < h -> m = 2 * h ->
  count_is (kernel m d) a -> count_is (kernel h d) b -> count_is (valid 2 d) c ->
  count_is (kernel m (S d)) (a * b * c).
Proof.
  intros h m d a b c Hh Em Ha Hb Hc.
  assert (Hm : 0 < m) by lia.
  refine (count_carried _ _ _ _
    (fun p : vec d * vec d * vec d =>
       let '(s, z, e) := p in (vmod m d (zsub d s (join h d z e)), join h d z e))
    (fun v : vec d * vec d =>
       let (x, y) := v in (vmod m d (zadd d x y), vmod h d y, hi h d y))
    _ (count_pairs _ _ _ _ _ _ (count_pairs _ _ _ _ _ _ Ha Hb) Hc) _ _).
  - intros [[s z] e] [[[Vs Ks] [Vz Kz]] Ve].
    destruct (join_split h d z e Hh Vz Ve) as [E1 E2].
    split; [split; [split|]|].
    + apply valid_vmod. exact Hm.
    + apply (join_valid h m); assumption.
    + simpl. f_equal.
      * rewrite (wz_cong m d _ s (vmod_add_back _ _ _ _)). exact Ks.
      * rewrite (wz_cong m d _ _ (sub_join_twice h m d s z e Em)).
        rewrite (proj2 (wz_linear d s (zadd d z z))), (proj1 (wz_linear d z z)).
        apply (twice_wraps_to_zero h m); assumption.
    + rewrite vmod_add_back, (vmod_valid _ _ _ Vs), E1, E2. reflexivity.
  - intros [x y] [[Vx Vy] K]. simpl in K. injection K as K1 K2.
    split; [split; [split|]|].
    + split; [apply valid_vmod; exact Hm|]. rewrite wz_vmod. exact K1.
    + split; [apply valid_vmod; exact Hh|]. rewrite wz_vmod.
      rewrite (proj1 (wz_linear d x y)) in K1. rewrite (proj2 (wz_linear d x y)) in K2.
      exact (half_wraps_to_zero h m d _ _ Em K1 K2).
    + apply (hi_valid h m); assumption.
    + rewrite split_join, vmod_sub_back, (vmod_valid _ _ _ Vx). reflexivity.
Qed.

(* The exponent of the count: on 2^d registers that wrap at 2^j, 2^(F d j) rows are sent to zero. *)
Fixpoint F (d j : nat) : nat :=
  match d with
  | O => O
  | S d' => match j with
            | O => O
            | S j' => (2 ^ d' + F d' j + F d' j')%nat
            end
  end.

Lemma kernel_count : forall d j, count_is (kernel (2 ^ Z.of_nat j) d) (2 ^ F d j).
Proof.
  induction d as [|d IH]; intro j.
  - pose proof (pow2_pos j) as Hm. set (m := 2 ^ Z.of_nat j) in *. clearbody m.
    apply (count_one _ _ 0). intro a. unfold kernel. simpl. split.
    + intros [Va Ea]. rewrite Z.mod_small in Ea by exact Va. exact Ea.
    + intro Ea. rewrite Ea. split; [lia | apply Zmod_0_l].
  - destruct j as [|j].
    + apply (count_one _ _ (vzero (S d))). intro v. change (2 ^ Z.of_nat 0) with 1. unfold kernel. split.
      * intros [Vv _]. rewrite <- (vmod_valid _ _ _ Vv). apply vmod_one.
      * intro Ev. rewrite Ev. split; [|apply vmod_one].
        rewrite <- (vmod_one (S d) (vzero (S d))). apply valid_vmod. lia.
    + replace (2 ^ F (S d) (S j))%nat with (2 ^ F d (S j) * 2 ^ F d j * 2 ^ 2 ^ d)%nat.
      * apply (kernel_step (2 ^ Z.of_nat j)); [apply pow2_pos | | apply IH | apply IH | apply bits_count].
        rewrite Nat2Z.inj_succ. apply Z.pow_succ_r. lia.
      * change (F (S d) (S j)) with (2 ^ d + F d (S j) + F d j)%nat.
        rewrite <- !Nat.pow_add_r. f_equal. lia.
Qed.

(* When the registers are wide enough to count to 2^d the exponent is the number of butterflies. *)
Lemma F_wide : forall d j, (d <= j)%nat -> F d j = butterflies d.
Proof.
  induction d as [|d IH]; intros j H; [reflexivity|]. destruct j as [|j]; [lia|].
  change (F (S d) (S j)) with (2 ^ d + F d (S j) + F d j)%nat.
  change (butterflies (S d)) with (2 ^ d + 2 * butterflies d)%nat.
  rewrite (IH (S j)), (IH j) by lia. lia.
Qed.

(* The number of butterflies is d 2^(d-1), half of d 2^d. On one register, d = 0, that reads 0. *)
Lemma butterflies_twice : forall d, (butterflies d * 2 = d * 2 ^ d)%nat.
Proof.
  induction d as [|d IH]; [reflexivity|].
  change (butterflies (S d)) with (2 ^ d + 2 * butterflies d)%nat. rewrite Nat.pow_succ_r'. lia.
Qed.

Lemma butterflies_closed : forall d, butterflies d = (d * 2 ^ (d - 1))%nat.
Proof.
  intros [|d]; [reflexivity|]. pose proof (butterflies_twice (S d)) as H.
  rewrite Nat.pow_succ_r' in H. replace (S d - 1)%nat with d by lia. lia.
Qed.

(* ------------------------------------------------------------------ *)
(* Part 6. The transform.                                              *)
(* ------------------------------------------------------------------ *)

(* A register holds a number below m = 2^k, and there are 2^d registers with d at most k, so a register is
   wide enough to count to the number of registers. The transform runs d 2^(d-1) butterflies, which is
   butterflies_closed. Every row w it reaches has exactly 2^(d 2^(d-1)) valid rows sent to it: one doubling
   for each butterfly. On one register, d = 0, the exponent reads 0 and the count is 1. *)
Theorem the_wraparound_transform_sends_this_many_inputs_to_one : forall (k d : nat) (w : vec d),
  (d <= k)%nat -> let m := 2 ^ Z.of_nat k in
  (exists x0 : vec d, valid m d x0 /\ wm m d x0 = w) ->
  count_is (fun x : vec d => valid m d x /\ wm m d x = w) (2 ^ (d * 2 ^ (d - 1))).
Proof.
  intros k d w Hd m [x0 [V0 W0]].
  assert (Hm : 0 < m) by apply pow2_pos.
  rewrite <- butterflies_closed, <- (F_wide d k Hd).
  refine (count_carried _ _ _ _
    (fun v : vec d => vmod m d (zadd d v x0)) (fun x : vec d => vmod m d (zsub d x x0))
    _ (kernel_count d k) _ _).
  - intros v [Vv Kv]. split; [split|].
    + apply valid_vmod. exact Hm.
    + rewrite (wm_wz m d _ Hm (valid_vmod m d _ Hm)), wz_vmod, (proj1 (wz_linear d v x0)).
      rewrite (vmod_zero_add m d _ _ Kv), <- (wm_wz m d x0 Hm V0). exact W0.
    + rewrite vmod_sub_back. apply vmod_valid. exact Vv.
  - intros x [Vx Wx]. split; [split|].
    + apply valid_vmod. exact Hm.
    + rewrite wz_vmod, (proj2 (wz_linear d x x0)). apply vmod_same_sub.
      rewrite <- (wm_wz m d x Hm Vx), <- (wm_wz m d x0 Hm V0), Wx, W0. reflexivity.
    + rewrite vmod_add_back. apply vmod_valid. exact Vx.
Qed.

Print Assumptions a_wraparound_butterfly_sends_two_pairs_to_one.
Print Assumptions the_wraparound_transform_sends_this_many_inputs_to_one.
