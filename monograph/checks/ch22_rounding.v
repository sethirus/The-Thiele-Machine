(* SCOPE NOTE: standalone proof scope. A short check written beside the book: it states its own machine and conditions as hypotheses and uses only the Coq standard library, so it does not import the foundation chain. *)
(* Chapter twenty-two: the butterfly in rounded arithmetic. In floats that keep p binary digits a butterfly on
   two numbers of one size sends at most two pairs to one, and those only when their sum is odd, so fewer than
   half the pairs have a partner; and it forgets a far smaller number whole. A step that adds to one register
   an amount worked out from the other, rounded any way, forgets nothing. The numbers here have no limit on
   their size, so nothing overflows or underflows: this is rounding to the nearest with ties to even, as
   machines do it inside their range. *)

From Coq Require Import List ZArith Lia Bool.
Import ListNotations.
Open Scope Z_scope.

(* ------------------------------------------------------------------ *)
(* Part 1. Rounding to p binary digits, ties to the even neighbour.    *)
(* ------------------------------------------------------------------ *)

(* All numbers are whole numbers, counted in units of the last place of the smaller operand. *)

(* The whole number nearest to x / q. When x lies halfway between two multiples of q, the even one of the two
   quotients is taken. *)
Definition nearest_even (x q : Z) : Z :=
  let k := x / q in
  let r := x mod q in
  if 2 * r <? q then k
  else if q <? 2 * r then k + 1
  else if Z.even k then k else k + 1.

(* Rounding a number that is not negative. L is the count of binary digits of x. A number of at most p digits
   is kept as it is. A longer one goes to the nearest multiple of q = 2^(L - p), the place of its p-th digit. *)
Definition round_positive (p x : Z) : Z :=
  let L := Z.log2 x + 1 in
  if L <=? p then x else 2 ^ (L - p) * nearest_even x (2 ^ (L - p)).

(* Rounding any whole number to p leading binary digits: a negative number is rounded as its opposite is. *)
Definition fl (p x : Z) : Z :=
  if 0 <=? x then round_positive p x else - round_positive p (- x).

(* The quotient chosen is the one below x / q or the one above, the multiple of q it names is within half of q
   from x, and at exactly half of q the quotient is even. *)
Lemma nearest_even_is_near : forall x q, 0 < q ->
  x / q <= nearest_even x q <= x / q + 1 /\
  2 * Z.abs (q * nearest_even x q - x) <= q /\
  (2 * Z.abs (q * nearest_even x q - x) = q -> Z.even (nearest_even x q) = true).
Proof.
  intros x q Hq. unfold nearest_even. cbv zeta.
  pose proof (Z.div_mod x q ltac:(lia)) as Hx. pose proof (Z.mod_pos_bound x q Hq) as Hr.
  set (k0 := x / q) in *. set (r := x mod q) in *.
  destruct (2 * r <? q) eqn:E1; [apply Z.ltb_lt in E1 | apply Z.ltb_ge in E1].
  - replace (q * k0 - x) with (- r) by lia. lia.
  - destruct (q <? 2 * r) eqn:E2; [apply Z.ltb_lt in E2 | apply Z.ltb_ge in E2].
    + replace (q * (k0 + 1) - x) with (q - r) by lia. lia.
    + destruct (Z.even k0) eqn:E3.
      * replace (q * k0 - x) with (- r) by lia. split; [lia|]. split; [lia|]. intros _. exact E3.
      * replace (q * (k0 + 1) - x) with (q - r) by lia. split; [lia|]. split; [lia|]. intros _.
        rewrite Z.add_1_r, Z.even_succ, <- Z.negb_even, E3. reflexivity.
Qed.

(* No other quotient will do: a multiple of q nearer to x than half of q, or at half of q with an even
   quotient, is the one chosen. *)
Lemma nearest_even_is_the_only_one : forall x q k, 0 < q ->
  2 * Z.abs (q * k - x) < q \/ (2 * Z.abs (q * k - x) = q /\ Z.even k = true) ->
  nearest_even x q = k.
Proof.
  intros x q k Hq Hk.
  destruct (nearest_even_is_near x q Hq) as [_ [Hn Ht]].
  set (k1 := nearest_even x q) in *.
  destruct (Z.eq_dec k1 k) as [e|n]; [exact e|]. exfalso.
  assert (Hgap : q <= Z.abs (q * k1 - q * k)) by nia.
  destruct Hk as [Hk|[Hk Hev]]; [lia|].
  assert (Hev1 : Z.even k1 = true) by (apply Ht; lia).
  assert (Hnext : k1 = k + 1 \/ k1 = k - 1) by nia.
  apply Z.even_spec in Hev, Hev1. destruct Hev as [m Hm], Hev1 as [m1 Hm1]. lia.
Qed.

Lemma twice_a_power : forall n, 1 <= n -> 2 ^ n = 2 * 2 ^ (n - 1).
Proof. intros n Hn. replace n with (Z.succ (n - 1)) at 1 by lia. apply Z.pow_succ_r. lia. Qed.

(* Zero is kept, and a number and its opposite are rounded alike. *)
Lemma fl_of_zero : forall p, 3 <= p -> fl p 0 = 0.
Proof.
  intros p Hp. unfold fl, round_positive. simpl.
  destruct (1 <=? p) eqn:E; [reflexivity | apply Z.leb_gt in E; lia].
Qed.

Lemma fl_of_opposite : forall p x, 3 <= p -> fl p (- x) = - fl p x.
Proof.
  intros p x Hp. destruct (Z.eq_dec x 0) as [->|Hx].
  - simpl (- 0). rewrite fl_of_zero by exact Hp. reflexivity.
  - unfold fl. destruct (0 <=? x) eqn:E1; destruct (0 <=? - x) eqn:E2;
      try apply Z.leb_le in E1; try apply Z.leb_gt in E1; try apply Z.leb_le in E2; try apply Z.leb_gt in E2;
      try lia.
    rewrite Z.opp_involutive. reflexivity.
Qed.

(* What fl does to a positive number x of L binary digits. If L is at most p, x is kept. If not, with
   q = 2^(L - p), the result is q times a quotient k of p digits (or the next power of two), it is within half
   of q from x, and at exactly half of q the quotient is even. No other multiple of q meets these terms: one
   that is nearer to x than half of q, or at half of q with an even quotient, is the result. So fl rounds to
   the nearest number of p digits, ties to the even neighbour. *)
Theorem fl_rounds_to_the_nearest_with_ties_to_even : forall p x, 3 <= p -> 0 < x ->
  let L := Z.log2 x + 1 in
  let q := 2 ^ (L - p) in
  2 ^ (L - 1) <= x < 2 ^ L /\
  (L <= p -> fl p x = x) /\
  (p < L ->
     (exists k, fl p x = q * k /\ 2 ^ (p - 1) <= k <= 2 ^ p /\
                2 * Z.abs (fl p x - x) <= q /\
                (2 * Z.abs (fl p x - x) = q -> Z.even k = true)) /\
     (forall k, 2 * Z.abs (q * k - x) < q \/ (2 * Z.abs (q * k - x) = q /\ Z.even k = true) ->
                fl p x = q * k)).
Proof.
  intros p x Hp Hx L q. pose proof (Z.log2_spec x Hx) as HL.
  assert (Hfl : fl p x = round_positive p x).
  { unfold fl. destruct (0 <=? x) eqn:E; [reflexivity | apply Z.leb_gt in E; lia]. }
  assert (Hlen : 2 ^ (L - 1) <= x < 2 ^ L).
  { subst L. replace (Z.log2 x + 1 - 1) with (Z.log2 x) by lia. rewrite Z.add_1_r. exact HL. }
  split; [exact Hlen|]. split.
  - intro HLp. rewrite Hfl. unfold round_positive. fold L.
    destruct (L <=? p) eqn:E; [reflexivity | apply Z.leb_gt in E; lia].
  - intro HLp. rewrite Hfl. unfold round_positive. fold L. fold q.
    destruct (L <=? p) eqn:E; [apply Z.leb_le in E; lia|].
    assert (Hq : 0 < q) by (apply Z.pow_pos_nonneg; lia).
    split.
    + destruct (nearest_even_is_near x q Hq) as [Hk [Hn Ht]].
      exists (nearest_even x q). split; [reflexivity|]. split; [|split; assumption].
      assert (E1 : 2 ^ (L - 1) = q * 2 ^ (p - 1)).
      { subst q. rewrite <- Z.pow_add_r by lia. f_equal. lia. }
      assert (E2 : 2 ^ L = q * 2 ^ p).
      { subst q. rewrite <- Z.pow_add_r by lia. f_equal. lia. }
      pose proof (twice_a_power p ltac:(lia)) as E3.
      pose proof (Z.div_mod x q ltac:(lia)) as Hd. pose proof (Z.mod_pos_bound x q Hq) as Hr.
      rewrite E1, E2 in Hlen. rewrite E3 in *.
      assert (2 ^ (p - 1) <= x / q < 2 * 2 ^ (p - 1)) by nia. lia.
    + intros k Hk. f_equal. apply nearest_even_is_the_only_one; assumption.
Qed.

(* A number of at most p digits is kept, whatever its sign. *)
Lemma fl_keeps_a_short_number : forall p x, 3 <= p -> Z.abs x < 2 ^ p -> fl p x = x.
Proof.
  intros p x Hp Hx.
  assert (Hpos : forall y, 0 < y < 2 ^ p -> fl p y = y).
  { intros y Hy. apply (fl_rounds_to_the_nearest_with_ties_to_even p y Hp); [lia|].
    assert (Z.log2 y < p) by (apply Z.log2_lt_pow2; lia). lia. }
  destruct (Z.lt_trichotomy x 0) as [Hneg|[->|Hgt]].
  - replace x with (- (- x)) by lia. rewrite fl_of_opposite by exact Hp. rewrite Hpos; lia.
  - apply fl_of_zero. exact Hp.
  - apply Hpos. lia.
Qed.

(* A number of p + e digits, e at least 1, goes to the multiple of 2^e that is nearer to it than half of 2^e,
   or at half of 2^e and with an even quotient. *)
Lemma fl_takes_the_nearest_multiple : forall p x e k, 3 <= p -> 0 < e ->
  2 ^ (p - 1) * 2 ^ e <= x < 2 ^ p * 2 ^ e ->
  2 * Z.abs (2 ^ e * k - x) < 2 ^ e \/ (2 * Z.abs (2 ^ e * k - x) = 2 ^ e /\ Z.even k = true) ->
  fl p x = 2 ^ e * k.
Proof.
  intros p x e k Hp He Hx Hk.
  rewrite <- !Z.pow_add_r in Hx by lia.
  assert (Hpos : 0 < 2 ^ (p - 1 + e)) by (apply Z.pow_pos_nonneg; lia).
  assert (HL : Z.log2 x = p - 1 + e).
  { apply Z.log2_unique; [lia|]. replace (Z.succ (p - 1 + e)) with (p + e) by lia. exact Hx. }
  destruct (fl_rounds_to_the_nearest_with_ties_to_even p x Hp ltac:(lia)) as [_ [_ Hlong]].
  rewrite HL in Hlong. replace (p - 1 + e + 1 - p) with e in Hlong by lia.
  apply Hlong; [lia | exact Hk].
Qed.

(* ------------------------------------------------------------------ *)
(* Part 2. The butterfly on two numbers of the same size.              *)
(* ------------------------------------------------------------------ *)

(* A number of exactly p binary digits, in units of its last place. *)
Definition has_p_digits (p a : Z) : Prop := 2 ^ (p - 1) <= a < 2 ^ p.

(* A valid pair: two numbers of p digits in the same units. *)
Definition valid (p : Z) (ab : Z * Z) : Prop := has_p_digits p (fst ab) /\ has_p_digits p (snd ab).

(* The butterfly: the rounded sum and the rounded difference. *)
Definition butterfly (p : Z) (ab : Z * Z) : Z * Z := (fl p (fst ab + snd ab), fl p (fst ab - snd ab)).

Lemma two_pairs_are_the_same_or_not : forall u v : Z * Z, u = v \/ u <> v.
Proof.
  intros [a b] [c d]. destruct (Z.eq_dec a c) as [->|Hac]; [|right; congruence].
  destruct (Z.eq_dec b d) as [->|Hbd]; [left; reflexivity | right; congruence].
Qed.

(* The difference is kept. An even sum is kept. An odd sum goes to the multiple of 4 next to it. *)
Theorem a_same_size_butterfly_rounds_only_an_odd_sum : forall p a b, 3 <= p -> valid p (a, b) ->
  fl p (a - b) = a - b /\
  (Z.even (a + b) = true -> fl p (a + b) = a + b) /\
  (Z.odd (a + b) = true ->
     exists k, fl p (a + b) = 4 * k /\ (a + b = 4 * k - 1 \/ a + b = 4 * k + 1)).
Proof.
  intros p a b Hp [[Ha1 Ha2] [Hb1 Hb2]]. cbn [fst snd] in *.
  pose proof (twice_a_power p ltac:(lia)) as E.
  assert (Hs : 2 ^ (p - 1) * 2 ^ 1 <= a + b < 2 ^ p * 2 ^ 1) by (change (2 ^ 1) with 2; lia).
  split; [apply fl_keeps_a_short_number; lia|]. split.
  - intro Hev. apply Z.even_spec in Hev. destruct Hev as [m Hm].
    rewrite (fl_takes_the_nearest_multiple p (a + b) 1 m Hp ltac:(lia) Hs).
    + change (2 ^ 1) with 2. lia.
    + left. change (2 ^ 1) with 2. lia.
  - intro Hod. apply Z.odd_spec in Hod. destruct Hod as [m Hm].
    destruct (Z.Even_or_Odd m) as [[j Hj]|[j Hj]].
    + exists j. rewrite (fl_takes_the_nearest_multiple p (a + b) 1 (2 * j) Hp ltac:(lia) Hs).
      * change (2 ^ 1) with 2. lia.
      * right. change (2 ^ 1) with 2. split; [lia|]. apply Z.even_spec. exists j. reflexivity.
    + exists (j + 1). rewrite (fl_takes_the_nearest_multiple p (a + b) 1 (2 * (j + 1)) Hp ltac:(lia) Hs).
      * change (2 ^ 1) with 2. lia.
      * right. change (2 ^ 1) with 2. split; [lia|]. apply Z.even_spec. exists (j + 1). reflexivity.
Qed.

(* Two different valid pairs with the same image have the same difference and odd sums, and the two sums are
   the numbers one below and one above the same multiple of 4. *)
Theorem two_pairs_meet_only_when_the_sum_is_odd : forall p a b c d, 3 <= p ->
  valid p (a, b) -> valid p (c, d) -> (a, b) <> (c, d) ->
  butterfly p (a, b) = butterfly p (c, d) ->
  Z.odd (a + b) = true /\ Z.odd (c + d) = true /\ a - b = c - d /\
  exists k, (a + b = 4 * k - 1 /\ c + d = 4 * k + 1) \/ (a + b = 4 * k + 1 /\ c + d = 4 * k - 1).
Proof.
  intros p a b c d Hp Hab Hcd Hne HB.
  destruct (a_same_size_butterfly_rounds_only_an_odd_sum p a b Hp Hab) as [D1 [Ev1 Od1]].
  destruct (a_same_size_butterfly_rounds_only_an_odd_sum p c d Hp Hcd) as [D2 [Ev2 Od2]].
  unfold butterfly in HB. cbn [fst snd] in HB. injection HB as HS HD. rewrite D1, D2 in HD.
  assert (Hne' : a + b <> c + d) by (intro Hs; apply Hne; f_equal; lia).
  rewrite <- (Z.negb_even (a + b)) in Od1 |- *. rewrite <- (Z.negb_even (c + d)) in Od2 |- *.
  destruct (Z.even (a + b)) eqn:Eab; destruct (Z.even (c + d)) eqn:Ecd.
  - specialize (Ev1 eq_refl). specialize (Ev2 eq_refl). lia.
  - specialize (Ev1 eq_refl). destruct (Od2 eq_refl) as [k [Hk Hk']]. lia.
  - specialize (Ev2 eq_refl). destruct (Od1 eq_refl) as [k [Hk Hk']]. lia.
  - destruct (Od1 eq_refl) as [k [Hk Hk']]. destruct (Od2 eq_refl) as [k2 [Hk2 Hk2']].
    split; [reflexivity|]. split; [reflexivity|]. split; [exact HD|]. exists k. lia.
Qed.

(* Of three valid pairs with the same image, two are the same pair: at most two pairs go to one. *)
Theorem a_rounded_butterfly_sends_at_most_two_pairs_to_one : forall p u v w, 3 <= p ->
  valid p u -> valid p v -> valid p w ->
  butterfly p u = butterfly p v -> butterfly p v = butterfly p w ->
  u = v \/ v = w \/ u = w.
Proof.
  intros p [a1 b1] [a2 b2] [a3 b3] Hp Hu Hv Hw Huv Hvw.
  destruct (two_pairs_are_the_same_or_not (a1, b1) (a2, b2)) as [E1|N1]; [left; exact E1|].
  destruct (two_pairs_are_the_same_or_not (a2, b2) (a3, b3)) as [E2|N2]; [right; left; exact E2|].
  right. right.
  destruct (two_pairs_meet_only_when_the_sum_is_odd p a1 b1 a2 b2 Hp Hu Hv N1 Huv) as [_ [_ [D1 [k1 S1]]]].
  destruct (two_pairs_meet_only_when_the_sum_is_odd p a2 b2 a3 b3 Hp Hv Hw N2 Hvw) as [_ [_ [D2 [k2 S2]]]].
  f_equal; lia.
Qed.

(* The pairing of the valid pairs: keep a, add 1 to an even b and take 1 from an odd b. So b goes to the
   other number that has the same digits but the last. *)
Definition swap_parity (ab : Z * Z) : Z * Z :=
  (fst ab, if Z.even (snd ab) then snd ab + 1 else snd ab - 1).

(* The pairing sends valid pairs to valid pairs, is its own inverse, and turns an even sum into an odd one
   and an odd sum into an even one. *)
Theorem the_pairing_turns_an_even_sum_into_an_odd_one : forall p ab, 3 <= p -> valid p ab ->
  valid p (swap_parity ab) /\
  swap_parity (swap_parity ab) = ab /\
  Z.even (fst (swap_parity ab) + snd (swap_parity ab)) = negb (Z.even (fst ab + snd ab)).
Proof.
  intros p [a b] Hp [[Ha1 Ha2] [Hb1 Hb2]]. unfold swap_parity, valid, has_p_digits. cbn [fst snd] in *.
  pose proof (twice_a_power p ltac:(lia)) as E. pose proof (twice_a_power (p - 1) ltac:(lia)) as E'.
  destruct (Z.even b) eqn:Eb.
  - assert (Hb : exists m, b = 2 * m) by (apply Z.even_spec; exact Eb). destruct Hb as [m Hm].
    split; [lia|]. rewrite !Z.even_add, Eb. simpl. split; [f_equal; lia|].
    destruct (Z.even a); reflexivity.
  - assert (Hb : exists m, b = 2 * m + 1).
    { apply Z.odd_spec. rewrite <- Z.negb_even, Eb. reflexivity. }
    destruct Hb as [m Hm].
    split; [lia|]. rewrite !Z.even_add, !Z.even_sub, Eb. simpl. split; [f_equal; lia|].
    destruct (Z.even a); reflexivity.
Qed.

(* The valid pair made of the smallest number and the one after it has an odd sum and is alone in its
   image. *)
Theorem some_pair_with_an_odd_sum_is_alone : forall p, 3 <= p ->
  valid p (2 ^ (p - 1), 2 ^ (p - 1) + 1) /\
  Z.odd (2 ^ (p - 1) + (2 ^ (p - 1) + 1)) = true /\
  forall cd, valid p cd -> butterfly p cd = butterfly p (2 ^ (p - 1), 2 ^ (p - 1) + 1) ->
             cd = (2 ^ (p - 1), 2 ^ (p - 1) + 1).
Proof.
  intros p Hp.
  pose proof (twice_a_power p ltac:(lia)) as E. pose proof (twice_a_power (p - 1) ltac:(lia)) as E1.
  pose proof (twice_a_power (p - 1 - 1) ltac:(lia)) as E2.
  assert (HR : 0 < 2 ^ (p - 1 - 1 - 1)) by (apply Z.pow_pos_nonneg; lia).
  assert (Hv : valid p (2 ^ (p - 1), 2 ^ (p - 1) + 1)).
  { unfold valid, has_p_digits. cbn [fst snd]. lia. }
  split; [exact Hv|]. split.
  - apply Z.odd_spec. exists (2 ^ (p - 1)). lia.
  - intros [c d] Hcd HB.
    destruct (two_pairs_are_the_same_or_not (c, d) (2 ^ (p - 1), 2 ^ (p - 1) + 1)) as [Heq|Hne];
      [exact Heq|]. exfalso.
    destruct (two_pairs_meet_only_when_the_sum_is_odd p c d _ _ Hp Hcd Hv Hne HB) as [_ [_ [_ [k S]]]].
    destruct Hcd as [[Hc1 Hc2] [Hd1 Hd2]]. cbn [fst snd] in *. lia.
Qed.

(* ------------------------------------------------------------------ *)
(* Part 3. Counting the pairs of the same size.                        *)
(* ------------------------------------------------------------------ *)

Lemma no_repeats_after_a_one_to_one_map : forall (A B : Type) (g : A -> B) (l : list A),
  (forall x y, In x l -> In y l -> g x = g y -> x = y) -> NoDup l -> NoDup (map g l).
Proof.
  intros A B g l Hg Hl. revert Hg. induction Hl as [|x l Hx Hl IH]; intro Hg; simpl; constructor.
  - intro Hin. apply in_map_iff in Hin. destruct Hin as [y [Hy Hyl]].
    apply Hx. rewrite <- (Hg y x); [exact Hyl | right; exact Hyl | left; reflexivity | exact Hy].
  - apply IH. intros y z Hy Hz. apply Hg; right; assumption.
Qed.

Lemma no_repeats_in_two_lists_joined : forall (A : Type) (l m : list A),
  NoDup l -> NoDup m -> (forall x, In x l -> ~ In x m) -> NoDup (l ++ m).
Proof.
  intros A l m Hl Hm Hd. revert Hd. induction Hl as [|x l Hx Hl IH]; intro Hd; simpl; [exact Hm|].
  constructor.
  - intro Hin. apply in_app_or in Hin.
    destruct Hin as [Hin|Hin]; [exact (Hx Hin) | exact (Hd x (or_introl eq_refl) Hin)].
  - apply IH. intros y Hy. apply Hd. right. exact Hy.
Qed.

Lemma no_repeats_in_a_list_of_pairs : forall (A : Type) (l m : list A),
  NoDup l -> NoDup m -> NoDup (list_prod l m).
Proof.
  intros A l m Hl Hm. induction Hl as [|x l Hx Hl IH]; simpl; [constructor|].
  apply no_repeats_in_two_lists_joined.
  - apply no_repeats_after_a_one_to_one_map; [|exact Hm]. intros y z _ _ E. injection E as E. exact E.
  - exact IH.
  - intros [y z] Hin Hin'. apply in_map_iff in Hin. destruct Hin as [w [E _]]. injection E as E1 E2.
    subst. apply in_prod_iff in Hin'. apply Hx. apply Hin'.
Qed.

(* A map of a list into itself that is its own inverse and turns the answer of a test around pairs each
   entry that passes with one that fails: the list is twice as long as the part that passes. *)
Lemma a_pairing_halves_a_list : forall (A : Type) (f : A -> bool) (g : A -> A) (l : list A),
  NoDup l -> (forall x, In x l -> In (g x) l) -> (forall x, In x l -> g (g x) = x) ->
  (forall x, In x l -> f (g x) = negb (f x)) ->
  length l = (2 * length (filter f l))%nat.
Proof.
  intros A f g l Hl Hmap Hinv Hf.
  assert (Hle : forall h1 h2 : A -> bool, (forall x, In x l -> h1 x = true -> h2 (g x) = true) ->
                (length (filter h1 l) <= length (filter h2 l))%nat).
  { intros h1 h2 Hh. rewrite <- (map_length g (filter h1 l)). apply NoDup_incl_length.
    - apply no_repeats_after_a_one_to_one_map; [|apply NoDup_filter; exact Hl].
      intros x y Hx Hy E. apply filter_In in Hx, Hy.
      transitivity (g (g x)); [symmetry; apply Hinv; apply Hx | rewrite E; apply Hinv; apply Hy].
    - intros y Hy. apply in_map_iff in Hy. destruct Hy as [x [<- Hx]]. apply filter_In in Hx.
      destruct Hx as [Hx Hhx]. apply filter_In. split; [apply Hmap; exact Hx | apply Hh; assumption]. }
  assert (H1 : (length (filter f l) <= length (filter (fun x => negb (f x)) l))%nat).
  { apply Hle. intros x Hx Hfx. rewrite (Hf x Hx), Hfx. reflexivity. }
  assert (H2 : (length (filter (fun x => negb (f x)) l) <= length (filter f l))%nat).
  { apply Hle. intros x Hx Hfx. rewrite (Hf x Hx). exact Hfx. }
  pose proof (filter_length f l). lia.
Qed.

Lemma a_weaker_test_keeps_more : forall (A : Type) (f g : A -> bool) (l : list A),
  (forall y, In y l -> f y = true -> g y = true) ->
  (length (filter f l) <= length (filter g l))%nat.
Proof.
  intros A f g l. induction l as [|y l IH]; intro H; simpl; [lia|].
  assert (IH' := IH (fun z Hz => H z (or_intror Hz))).
  destruct (f y) eqn:Ef.
  - rewrite (H y (or_introl eq_refl) Ef). simpl. lia.
  - destruct (g y); simpl; lia.
Qed.

(* If one test passes whatever another passes, and passes one entry more, it keeps more of the list. *)
Lemma a_test_that_drops_one_more_keeps_fewer : forall (A : Type) (f g : A -> bool) (l : list A) (x : A),
  (forall y, In y l -> f y = true -> g y = true) -> In x l -> f x = false -> g x = true ->
  (length (filter f l) < length (filter g l))%nat.
Proof.
  intros A f g l x H Hx Hf Hg. destruct (in_split x l Hx) as [l1 [l2 ->]].
  rewrite !filter_app. simpl. rewrite Hf, Hg. rewrite !app_length. simpl.
  assert (H1 : (length (filter f l1) <= length (filter g l1))%nat).
  { apply a_weaker_test_keeps_more. intros y Hy. apply H. apply in_or_app. left. exact Hy. }
  assert (H2 : (length (filter f l2) <= length (filter g l2))%nat).
  { apply a_weaker_test_keeps_more. intros y Hy. apply H. apply in_or_app. right. right. exact Hy. }
  lia.
Qed.

(* The numbers of p digits, counted up from the smallest, and all the valid pairs. *)
(* SAFE: powers of two in Z are nonnegative, including zero for a negative exponent. *)
Definition p_digit_numbers (p : Z) : list Z :=
  map (fun i => 2 ^ (p - 1) + Z.of_nat i) (seq 0 (Z.to_nat (2 ^ (p - 1)))).
Definition pairs (p : Z) : list (Z * Z) := list_prod (p_digit_numbers p) (p_digit_numbers p).

Lemma the_list_holds_each_number_once : forall p, 3 <= p ->
  NoDup (p_digit_numbers p) /\ forall a, In a (p_digit_numbers p) <-> has_p_digits p a.
Proof.
  intros p Hp. pose proof (twice_a_power p ltac:(lia)) as E.
  assert (HP : 0 < 2 ^ (p - 1)) by (apply Z.pow_pos_nonneg; lia).
  unfold p_digit_numbers, has_p_digits. split.
  - apply no_repeats_after_a_one_to_one_map; [|apply seq_NoDup]. intros i j _ _ Hij. lia.
  - intro a. rewrite in_map_iff. split.
    + intros [i [Hi Hin]]. apply in_seq in Hin. lia.
    + intros Ha.
      assert (0 <= a - 2 ^ (p - 1)) by lia.
      (* SAFE: the lower bound on a makes this an exact index. *)
      exists (Z.to_nat (a - 2 ^ (p - 1))). split; [lia|]. apply in_seq. lia.
Qed.

(* The list of pairs has no repeats and holds just the valid pairs. *)
Theorem the_list_holds_each_valid_pair_once : forall p, 3 <= p ->
  NoDup (pairs p) /\ forall ab, In ab (pairs p) <-> valid p ab.
Proof.
  intros p Hp. destruct (the_list_holds_each_number_once p Hp) as [Hnd Hin]. split.
  - apply no_repeats_in_a_list_of_pairs; exact Hnd.
  - intros [a b]. unfold pairs, valid. rewrite in_prod_iff, !Hin. cbn [fst snd]. tauto.
Qed.

(* Exactly half the valid pairs have an even sum. *)
Theorem half_the_pairs_have_an_even_sum : forall p, 3 <= p ->
  length (pairs p) = (2 * length (filter (fun ab => Z.even (fst ab + snd ab)) (pairs p)))%nat.
Proof.
  intros p Hp. destruct (the_list_holds_each_valid_pair_once p Hp) as [Hnd Hin].
  apply (a_pairing_halves_a_list _ _ swap_parity); [exact Hnd| | |].
  - intros x Hx. apply Hin. apply the_pairing_turns_an_even_sum_into_an_odd_one; [exact Hp|].
    apply Hin. exact Hx.
  - intros x Hx. apply (the_pairing_turns_an_even_sum_into_an_odd_one p); [exact Hp|]. apply Hin. exact Hx.
  - intros x Hx. apply (the_pairing_turns_an_even_sum_into_an_odd_one p); [exact Hp|]. apply Hin. exact Hx.
Qed.

(* Whether two pairs are the same pair, as a test. *)
Definition same (u v : Z * Z) : bool := (fst u =? fst v) && (snd u =? snd v).

(* Whether a pair has a partner: some valid pair that is not the same pair has the same image. *)
Definition has_partner (p : Z) (ab : Z * Z) : bool :=
  existsb (fun cd => negb (same cd ab) && same (butterfly p cd) (butterfly p ab)) (pairs p).

Lemma same_means_equal : forall u v, same u v = true <-> u = v.
Proof.
  intros [a b] [c d]. unfold same. cbn [fst snd]. rewrite andb_true_iff, !Z.eqb_eq. split.
  - intros [-> ->]. reflexivity.
  - intro E. injection E as -> ->. split; reflexivity.
Qed.

(* The test says what it should. *)
Theorem has_partner_means_what_it_says : forall p ab, 3 <= p ->
  has_partner p ab = true <->
  exists cd, valid p cd /\ cd <> ab /\ butterfly p cd = butterfly p ab.
Proof.
  intros p ab Hp. destruct (the_list_holds_each_valid_pair_once p Hp) as [_ Hin].
  unfold has_partner. rewrite existsb_exists. split.
  - intros [cd [Hcd Ht]]. apply andb_true_iff in Ht. destruct Ht as [Ht1 Ht2].
    exists cd. split; [apply Hin; exact Hcd|]. split; [|apply same_means_equal; exact Ht2].
    intro Heq. apply same_means_equal in Heq. rewrite Heq in Ht1. discriminate Ht1.
  - intros [cd [Hcd [Hne HB]]]. exists cd. split; [apply Hin; exact Hcd|].
    apply andb_true_iff. split; [|apply same_means_equal; exact HB].
    destruct (same cd ab) eqn:Es; [|reflexivity]. exfalso. apply Hne. apply same_means_equal. exact Es.
Qed.

(* Fewer than half the valid pairs have a partner. A pair alone in its image forgets nothing and a pair with
   a partner forgets one bit, so the butterfly forgets less than half a bit on average. *)
Theorem fewer_than_half_the_pairs_have_a_partner : forall p, 3 <= p ->
  (2 * length (filter (has_partner p) (pairs p)) < length (pairs p))%nat.
Proof.
  intros p Hp. destruct (the_list_holds_each_valid_pair_once p Hp) as [_ Hin].
  pose proof (half_the_pairs_have_an_even_sum p Hp) as Hhalf.
  pose proof (filter_length (fun ab => Z.even (fst ab + snd ab)) (pairs p)) as Hsplit.
  destruct (some_pair_with_an_odd_sum_is_alone p Hp) as [Hv [Hodd Halone]].
  assert (Hlt : (length (filter (has_partner p) (pairs p)) <
                 length (filter (fun ab => negb (Z.even (fst ab + snd ab))) (pairs p)))%nat).
  { apply (a_test_that_drops_one_more_keeps_fewer _ _ _ _ (2 ^ (p - 1), 2 ^ (p - 1) + 1)).
    - intros [a b] Hy Hpart. apply has_partner_means_what_it_says in Hpart; [|exact Hp].
      destruct Hpart as [[c d] [Hcd [Hne HB]]]. apply Hin in Hy. cbn [fst snd]. rewrite Z.negb_even.
      apply (two_pairs_meet_only_when_the_sum_is_odd p c d a b Hp Hcd Hy Hne HB).
    - apply Hin. exact Hv.
    - destruct (has_partner p (2 ^ (p - 1), 2 ^ (p - 1) + 1)) eqn:Epart; [|reflexivity].
      apply has_partner_means_what_it_says in Epart; [|exact Hp].
      destruct Epart as [cd [Hcd [Hne HB]]]. exfalso. apply Hne. apply Halone; assumption.
    - cbn [fst snd]. rewrite Z.negb_even. exact Hodd. }
  lia.
Qed.

(* ------------------------------------------------------------------ *)
(* Part 4. The butterfly on two numbers far apart.                     *)
(* ------------------------------------------------------------------ *)

(* The larger number is A * 2^d, with A of p digits: its last place stands d places above the unit. The
   smaller number b has p digits in the unit. Once d is at least p + 2, the rounded sum and the rounded
   difference are both the larger number, whatever b is: all 2^(p - 1) values of b go to one output. *)
Theorem a_far_smaller_number_is_forgotten_whole : forall p d A b, 3 <= p -> p + 2 <= d ->
  has_p_digits p A -> has_p_digits p b ->
  butterfly p (A * 2 ^ d, b) = (A * 2 ^ d, A * 2 ^ d).
Proof.
  intros p d A b Hp Hd [HA1 HA2] [Hb1 Hb2].
  pose proof (twice_a_power p ltac:(lia)) as E. pose proof (twice_a_power d ltac:(lia)) as Ed.
  assert (HP : 0 < 2 ^ (p - 1)) by (apply Z.pow_pos_nonneg; lia).
  assert (Hbig : 4 * 2 ^ p <= 2 ^ d).
  { replace (4 * 2 ^ p) with (2 ^ (p + 2)); [apply Z.pow_le_mono_r; lia|].
    rewrite Z.pow_add_r by lia. change (2 ^ 2) with 4. lia. }
  unfold butterfly. cbn [fst snd]. f_equal.
  - rewrite (fl_takes_the_nearest_multiple p (A * 2 ^ d + b) d A Hp ltac:(lia)).
    + apply Z.mul_comm.
    + nia.
    + left. replace (2 ^ d * A - (A * 2 ^ d + b)) with (- b) by lia. lia.
  - destruct (Z.eq_dec A (2 ^ (p - 1))) as [EA|NA].
    + rewrite (fl_takes_the_nearest_multiple p (A * 2 ^ d - b) (d - 1) (2 ^ p) Hp ltac:(lia)).
      * rewrite EA, E, Ed. ring.
      * rewrite EA, E, Ed. nia.
      * left. replace (2 ^ (d - 1) * 2 ^ p - (A * 2 ^ d - b)) with b by (rewrite EA, E, Ed; ring). lia.
    + rewrite (fl_takes_the_nearest_multiple p (A * 2 ^ d - b) d A Hp ltac:(lia)).
      * apply Z.mul_comm.
      * nia.
      * left. replace (2 ^ d * A - (A * 2 ^ d - b)) with b by lia. lia.
Qed.

(* There are 2^(p - 1) numbers of p digits, and beside such a larger number each of them gives the same
   output: the butterfly forgets p - 1 bits, the whole of the smaller number but its size. *)
Theorem all_the_smaller_numbers_go_to_one : forall p d A, 3 <= p -> p + 2 <= d -> has_p_digits p A ->
  (* SAFE: p >= 3 makes this power of two strictly positive. *)
  length (p_digit_numbers p) = Z.to_nat (2 ^ (p - 1)) /\
  forall b, In b (p_digit_numbers p) -> butterfly p (A * 2 ^ d, b) = (A * 2 ^ d, A * 2 ^ d).
Proof.
  intros p d A Hp Hd HA. split.
  - unfold p_digit_numbers. rewrite map_length. apply seq_length.
  - intros b Hb. apply a_far_smaller_number_is_forgotten_whole; try assumption.
    apply the_list_holds_each_number_once; assumption.
Qed.

(* ------------------------------------------------------------------ *)
(* Part 5. A step that adds a rounded amount.                          *)
(* ------------------------------------------------------------------ *)

(* The step adds to the first register an amount r worked out from the second, and keeps the second. The
   step back takes the same amount away. r may be any function, so it may round as it likes: r y may be
   fl p (c * y), or any other rounding of any amount worked out from y. *)
Definition add_rounded (r : Z -> Z) (xy : Z * Z) : Z * Z := (fst xy + r (snd xy), snd xy).
Definition take_rounded (r : Z -> Z) (uy : Z * Z) : Z * Z := (fst uy - r (snd uy), snd uy).

(* The step back undoes the step and the step undoes the step back, so the step is one-to-one and onto. *)
Theorem a_step_that_adds_a_rounded_amount_forgets_nothing : forall r : Z -> Z,
  (forall xy, take_rounded r (add_rounded r xy) = xy) /\
  (forall uy, add_rounded r (take_rounded r uy) = uy) /\
  (forall xy xy', add_rounded r xy = add_rounded r xy' -> xy = xy') /\
  (forall uy, exists xy, add_rounded r xy = uy).
Proof.
  intro r.
  assert (H1 : forall xy, take_rounded r (add_rounded r xy) = xy).
  { intros [x y]. unfold take_rounded, add_rounded. cbn [fst snd]. f_equal. lia. }
  assert (H2 : forall uy, add_rounded r (take_rounded r uy) = uy).
  { intros [u y]. unfold take_rounded, add_rounded. cbn [fst snd]. f_equal. lia. }
  split; [exact H1|]. split; [exact H2|]. split.
  - intros xy xy' Heq. rewrite <- (H1 xy), <- (H1 xy'), Heq. reflexivity.
  - intro uy. exists (take_rounded r uy). apply H2.
Qed.

(* The same holds for any kind of number with an adding that can be done in either order and undone. *)
Section AnyAdding.

Variable G : Type.
Variable add : G -> G -> G.
Variable zero : G.
Variable opp : G -> G.
Hypothesis add_in_either_order : forall x y, add x y = add y x.
Hypothesis add_in_any_grouping : forall x y z, add (add x y) z = add x (add y z).
Hypothesis adding_zero_changes_nothing : forall x, add x zero = x.
Hypothesis adding_the_opposite_gives_zero : forall x, add x (opp x) = zero.
Variable r : G -> G.

Definition add_amount (xy : G * G) : G * G := (add (fst xy) (r (snd xy)), snd xy).
Definition take_amount (uy : G * G) : G * G := (add (fst uy) (opp (r (snd uy))), snd uy).

Theorem a_step_that_adds_an_amount_forgets_nothing_wherever_adding_can_be_undone :
  (forall xy, take_amount (add_amount xy) = xy) /\ (forall uy, add_amount (take_amount uy) = uy).
Proof.
  split.
  - intros [x y]. unfold take_amount, add_amount. cbn [fst snd]. f_equal.
    rewrite add_in_any_grouping, adding_the_opposite_gives_zero. apply adding_zero_changes_nothing.
  - intros [u y]. unfold take_amount, add_amount. cbn [fst snd]. f_equal.
    rewrite add_in_any_grouping, (add_in_either_order (opp (r y))), adding_the_opposite_gives_zero.
    apply adding_zero_changes_nothing.
Qed.

End AnyAdding.

Print Assumptions fl_rounds_to_the_nearest_with_ties_to_even.
Print Assumptions a_same_size_butterfly_rounds_only_an_odd_sum.
Print Assumptions two_pairs_meet_only_when_the_sum_is_odd.
Print Assumptions a_rounded_butterfly_sends_at_most_two_pairs_to_one.
Print Assumptions the_pairing_turns_an_even_sum_into_an_odd_one.
Print Assumptions some_pair_with_an_odd_sum_is_alone.
Print Assumptions the_list_holds_each_valid_pair_once.
Print Assumptions half_the_pairs_have_an_even_sum.
Print Assumptions has_partner_means_what_it_says.
Print Assumptions fewer_than_half_the_pairs_have_a_partner.
Print Assumptions a_far_smaller_number_is_forgotten_whole.
Print Assumptions all_the_smaller_numbers_go_to_one.
Print Assumptions a_step_that_adds_a_rounded_amount_forgets_nothing.
Print Assumptions a_step_that_adds_an_amount_forgets_nothing_wherever_adding_can_be_undone.
