(* SCOPE NOTE: standalone proof scope.  A short check written beside the book: it
   states its dimensions and cups as Boolean tests on the Coq standard library alone
   and does not import the foundation chain. *)
(** How many cups a dimension needs.

    Chapter five asks how many cups a dimension needs for the smallest job,
    telling where the record is.  A cup here is any yes-or-no question about
    the record's place, not only "at least this place".  It rises when
    climbing never knocks it back down: if one place is at or below another
    and the cup is up at the first, it's up at the second.  Cups tell the
    places apart when no two places leave the same cups up.  They show which
    place sits above which when one place is at or below another exactly
    when every cup up at the first is up at the second.

      a_climb_needs_a_cup_for_every_step
                     rising cups that tell the places apart are at least as
                     many as the steps of any climb through different places.
      telling_places_apart_needs_enough_cups
                     k cups tell at most 2 to the k places apart.
      the_fan_is_a_dimension, the_crown_is_a_dimension
                     the two examples: three places above a bottom, none of
                     them above another (the fan), and two places each below
                     two others (the crown).  Both follow the two rules and
                     the third.
      one_cup_cant_tell_the_fan_apart, two_cups_tell_the_fan_apart
                     the fan takes two cups, one up at the first and third
                     places and one up at the second and third.
      two_cups_put_the_third_place_over_the_first
                     but every cup up at the first place is up at the third,
                     though the first isn't at or below the third.
      two_cups_cant_show_the_fan, three_cups_show_the_fan
                     showing which sits above which takes three.
      two_cups_cant_tell_the_crown_apart, three_cups_tell_the_crown_apart
                     the crown has a one-step climb and four places, and two
                     rising cups still can't tell it apart; three can.
      three_cups_cant_show_the_crown, four_cups_show_the_crown
                     showing which sits above which takes four. *)

From Coq Require Import List Bool Arith Lia FinFun.
Import ListNotations.

(** * Cups *)

Definition rises {A : Type} (le : A -> A -> bool) (c : A -> bool) : Prop :=
  forall x y, le x y = true -> c x = true -> c y = true.

Definition pattern {A : Type} (cups : list (A -> bool)) (x : A) : list bool :=
  map (fun c => c x) cups.

Definition tells_apart {A : Type} (cups : list (A -> bool)) : Prop :=
  forall x y, pattern cups x = pattern cups y -> x = y.

(** Every cup up at x is up at y. *)
Definition ups_within {A : Type} (cups : list (A -> bool)) (x y : A) : bool :=
  forallb (fun c => implb (c x) (c y)) cups.

Definition shows {A : Type} (le : A -> A -> bool) (cups : list (A -> bool)) : Prop :=
  forall x y, le x y = ups_within cups x y.

(** How many cups are up at a place. *)
Fixpoint ups {A : Type} (cups : list (A -> bool)) (x : A) : nat :=
  match cups with [] => 0 | c :: r => (if c x then 1 else 0) + ups r x end.

Lemma ups_le_length : forall {A : Type} (cups : list (A -> bool)) x, ups cups x <= length cups.
Proof. induction cups as [| c r IH]; intro x; simpl; [lia | destruct (c x); specialize (IH x); lia]. Qed.

(** When every cup up at x is up at y, at least as many cups are up at y. *)
Lemma ups_mono : forall {A : Type} (cups : list (A -> bool)) x y,
  (forall c, In c cups -> c x = true -> c y = true) -> ups cups x <= ups cups y.
Proof.
  induction cups as [| c r IH]; intros x y H; simpl; [lia |].
  assert (Hc : c x = true -> c y = true) by (apply H; left; reflexivity).
  assert (Hr : forall d, In d r -> d x = true -> d y = true) by (intros d Hd; apply H; right; exact Hd).
  specialize (IH x y Hr).
  destruct (c x), (c y); try lia; specialize (Hc eq_refl); discriminate.
Qed.

(** And if the two leave different cups up, more cups are up at y. *)
Lemma ups_grow : forall {A : Type} (cups : list (A -> bool)) x y,
  (forall c, In c cups -> c x = true -> c y = true) ->
  pattern cups x <> pattern cups y -> ups cups x < ups cups y.
Proof.
  induction cups as [| c r IH]; intros x y H Hne.
  - exfalso. apply Hne. reflexivity.
  - assert (Hr : forall d, In d r -> d x = true -> d y = true) by (intros d Hd; apply H; right; exact Hd).
    assert (Htail : c x = c y -> pattern r x <> pattern r y).
    { intros Ec Er. apply Hne. unfold pattern in *. simpl. rewrite Ec, Er. reflexivity. }
    simpl. destruct (c x) eqn:Ex, (c y) eqn:Ey.
    + specialize (IH x y Hr (Htail eq_refl)). lia.
    + specialize (H c (or_introl eq_refl) Ex). congruence.
    + pose proof (ups_mono r x y Hr). lia.
    + specialize (IH x y Hr (Htail eq_refl)). lia.
Qed.

(** * Two counts for any dimension *)

Theorem a_climb_needs_a_cup_for_every_step :
  forall {A : Type} (le : A -> A -> bool) (cups : list (A -> bool)) (place : nat -> A) n,
  (forall c, In c cups -> rises le c) -> tells_apart cups ->
  (forall i, i < n -> le (place i) (place (S i)) = true /\ place i <> place (S i)) ->
  n <= length cups.
Proof.
  intros A le cups place n Hr Ht Hclimb.
  assert (Hi : forall i, i <= n -> i <= ups cups (place i)).
  { induction i as [| i IH]; intro Hin; [lia |].
    destruct (Hclimb i ltac:(lia)) as [Hle Hne].
    assert (Hg : ups cups (place i) < ups cups (place (S i))).
    { apply ups_grow.
      - intros c Hc Hx. exact (Hr c Hc _ _ Hle Hx).
      - intro E. apply Hne. apply Ht. exact E. }
    specialize (IH ltac:(lia)). lia. }
  specialize (Hi n (le_n n)). pose proof (ups_le_length cups (place n)). lia.
Qed.

(** Every list of k yes-or-no answers. *)
Fixpoint words (k : nat) : list (list bool) :=
  match k with
  | 0 => [[]]
  | S k => map (cons true) (words k) ++ map (cons false) (words k)
  end.

Lemma words_length : forall k, length (words k) = 2 ^ k.
Proof.
  induction k as [| k IH]; simpl; [reflexivity |].
  rewrite app_length, !map_length, IH. lia.
Qed.

Lemma in_words : forall w, In w (words (length w)).
Proof.
  induction w as [| b w IH]; simpl; [left; reflexivity |].
  apply in_or_app. destruct b; [left | right]; apply in_map; exact IH.
Qed.

Theorem telling_places_apart_needs_enough_cups :
  forall {A : Type} (cups : list (A -> bool)) (places : list A),
  NoDup places -> tells_apart cups -> length places <= 2 ^ length cups.
Proof.
  intros A cups places Hnd Ht.
  rewrite <- (map_length (pattern cups) places), <- words_length.
  apply NoDup_incl_length.
  - apply Injective_map_NoDup; [exact Ht | exact Hnd].
  - intros w Hw. apply in_map_iff in Hw as [x [<- _]].
    replace (length cups) with (length (pattern cups x)) by (unfold pattern; apply map_length).
    apply in_words.
Qed.

(** Climbing keeps a rising cup up: as a yes-or-no test. *)
Lemma rises_implb : forall {A : Type} (le : A -> A -> bool) c x y,
  rises le c -> le x y = true -> implb (c x) (c y) = true.
Proof.
  intros A le c x y R H. destruct (c x) eqn:E; simpl; [rewrite (R x y H E) |]; reflexivity.
Qed.

(** Two cups that tell places apart leave different cups up at two
    different places: as a yes-or-no test. *)
Lemma apart2 : forall {A : Type} (c1 c2 : A -> bool) x y,
  tells_apart [c1; c2] -> x <> y -> negb (Bool.eqb (c1 x) (c1 y) && Bool.eqb (c2 x) (c2 y)) = true.
Proof.
  intros A c1 c2 x y T Hxy.
  destruct (Bool.eqb (c1 x) (c1 y)) eqn:E1, (Bool.eqb (c2 x) (c2 y)) eqn:E2; try reflexivity.
  exfalso. apply Bool.eqb_prop in E1, E2. apply Hxy, T. unfold pattern. simpl. rewrite E1, E2. reflexivity.
Qed.

(** * The fan: three places above a bottom *)

Inductive fan := bottom | first | second | third.

Definition fan_le (x y : fan) : bool :=
  match x, y with
  | bottom, _ => true
  | first, first | second, second | third, third => true
  | _, _ => false
  end.

Theorem the_fan_is_a_dimension :
  (forall x, fan_le x x = true) /\
  (forall x y z, fan_le x y = true -> fan_le y z = true -> fan_le x z = true) /\
  (forall x y, fan_le x y = true -> fan_le y x = true -> x = y).
Proof.
  split; [| split]; [intros [] | intros [] [] [] | intros [] []]; simpl; auto; discriminate.
Qed.

Definition fan_places := [bottom; first; second; third].

Lemma fan_places_nodup : NoDup fan_places.
Proof. repeat constructor; simpl; intuition discriminate. Qed.

Theorem one_cup_cant_tell_the_fan_apart : forall c : fan -> bool, ~ tells_apart [c].
Proof.
  intros c T. pose proof (telling_places_apart_needs_enough_cups [c] fan_places fan_places_nodup T) as H.
  simpl in H. lia.
Qed.

Definition up_at_first_and_third (x : fan) : bool :=
  match x with first | third => true | _ => false end.
Definition up_at_second_and_third (x : fan) : bool :=
  match x with second | third => true | _ => false end.

Theorem two_cups_tell_the_fan_apart :
  rises fan_le up_at_first_and_third /\ rises fan_le up_at_second_and_third /\
  tells_apart [up_at_first_and_third; up_at_second_and_third].
Proof.
  split; [| split].
  - intros [] [] H Hx; simpl in *; congruence.
  - intros [] [] H Hx; simpl in *; congruence.
  - intros [] [] H; unfold pattern in H; simpl in H; congruence.
Qed.

Theorem two_cups_put_the_third_place_over_the_first :
  ups_within [up_at_first_and_third; up_at_second_and_third] first third = true /\
  fan_le first third = false.
Proof. split; reflexivity. Qed.

Theorem two_cups_cant_show_the_fan : forall c1 c2 : fan -> bool, ~ shows fan_le [c1; c2].
Proof.
  intros c1 c2 H.
  assert (K : forall x y, fan_le x y = false -> ups_within [c1; c2] x y = false)
    by (intros x y E; rewrite <- (H x y); exact E).
  assert (E : ups_within [c1; c2] first second || ups_within [c1; c2] second first ||
              ups_within [c1; c2] first third || ups_within [c1; c2] third first ||
              ups_within [c1; c2] second third || ups_within [c1; c2] third second = true).
  { unfold ups_within; simpl.
    destruct (c1 first), (c2 first), (c1 second), (c2 second), (c1 third), (c2 third);
      reflexivity. }
  rewrite (K first second), (K second first), (K first third), (K third first),
          (K second third), (K third second) in E by reflexivity.
  discriminate.
Qed.

Definition at_least_fan (a : fan) (x : fan) : bool := fan_le a x.

Theorem three_cups_show_the_fan :
  shows fan_le [at_least_fan first; at_least_fan second; at_least_fan third].
Proof. intros [] []; reflexivity. Qed.

(** * The crown: two places each below two others *)

Inductive crown := low1 | low2 | high1 | high2.

Definition crown_le (x y : crown) : bool :=
  match x, y with
  | low1, low1 | low2, low2 | high1, high1 | high2, high2 => true
  | low1, high1 | low1, high2 | low2, high1 | low2, high2 => true
  | _, _ => false
  end.

Theorem the_crown_is_a_dimension :
  (forall x, crown_le x x = true) /\
  (forall x y z, crown_le x y = true -> crown_le y z = true -> crown_le x z = true) /\
  (forall x y, crown_le x y = true -> crown_le y x = true -> x = y).
Proof.
  split; [| split]; [intros [] | intros [] [] [] | intros [] []]; simpl; auto; discriminate.
Qed.

(** Climbing from either low place to either high place keeps a rising cup
    up, and four different places need four different patterns.  On two
    cups no assignment does both. *)
Theorem two_cups_cant_tell_the_crown_apart : forall c1 c2 : crown -> bool,
  rises crown_le c1 -> rises crown_le c2 -> ~ tells_apart [c1; c2].
Proof.
  intros c1 c2 R1 R2 T.
  assert (E :
    implb (c1 low1) (c1 high1) && implb (c1 low1) (c1 high2) &&
    implb (c1 low2) (c1 high1) && implb (c1 low2) (c1 high2) &&
    implb (c2 low1) (c2 high1) && implb (c2 low1) (c2 high2) &&
    implb (c2 low2) (c2 high1) && implb (c2 low2) (c2 high2) &&
    negb (Bool.eqb (c1 low1) (c1 low2) && Bool.eqb (c2 low1) (c2 low2)) &&
    negb (Bool.eqb (c1 low1) (c1 high1) && Bool.eqb (c2 low1) (c2 high1)) &&
    negb (Bool.eqb (c1 low1) (c1 high2) && Bool.eqb (c2 low1) (c2 high2)) &&
    negb (Bool.eqb (c1 low2) (c1 high1) && Bool.eqb (c2 low2) (c2 high1)) &&
    negb (Bool.eqb (c1 low2) (c1 high2) && Bool.eqb (c2 low2) (c2 high2)) &&
    negb (Bool.eqb (c1 high1) (c1 high2) && Bool.eqb (c2 high1) (c2 high2)) = false).
  { destruct (c1 low1), (c1 low2), (c1 high1), (c1 high2),
             (c2 low1), (c2 low2), (c2 high1), (c2 high2); reflexivity. }
  rewrite !(rises_implb crown_le c1 _ _ R1),
          !(rises_implb crown_le c2 _ _ R2),
          !(apart2 c1 c2 _ _ T) in E by (reflexivity || discriminate).
  discriminate.
Qed.

Definition up_at_low1_and_above (x : crown) : bool :=
  match x with low2 => false | _ => true end.
Definition up_at_low2_and_above (x : crown) : bool :=
  match x with low1 => false | _ => true end.
Definition up_at_high2 (x : crown) : bool :=
  match x with high2 => true | _ => false end.

Theorem three_cups_tell_the_crown_apart :
  rises crown_le up_at_low1_and_above /\ rises crown_le up_at_low2_and_above /\
  rises crown_le up_at_high2 /\
  tells_apart [up_at_low1_and_above; up_at_low2_and_above; up_at_high2].
Proof.
  split; [| split; [| split]].
  - intros [] [] H Hx; simpl in *; congruence.
  - intros [] [] H Hx; simpl in *; congruence.
  - intros [] [] H Hx; simpl in *; congruence.
  - intros [] [] H; unfold pattern in H; simpl in H; congruence.
Qed.

(** The two low places can't sit one above the other, nor can the two high
    places, and each high place has to keep up every cup either low place
    has up.  On three cups no assignment does all of that. *)
Theorem three_cups_cant_show_the_crown : forall c1 c2 c3 : crown -> bool,
  ~ shows crown_le [c1; c2; c3].
Proof.
  intros c1 c2 c3 H.
  assert (K : forall x y, crown_le x y = ups_within [c1; c2; c3] x y) by exact H.
  assert (E : negb (ups_within [c1; c2; c3] low1 low2) && negb (ups_within [c1; c2; c3] low2 low1) &&
              negb (ups_within [c1; c2; c3] high1 high2) && negb (ups_within [c1; c2; c3] high2 high1) &&
              ups_within [c1; c2; c3] low1 high1 && ups_within [c1; c2; c3] low1 high2 &&
              ups_within [c1; c2; c3] low2 high1 && ups_within [c1; c2; c3] low2 high2 = false).
  { unfold ups_within; simpl.
    destruct (c1 low1), (c1 low2), (c1 high1), (c1 high2),
             (c2 low1), (c2 low2), (c2 high1), (c2 high2),
             (c3 low1), (c3 low2), (c3 high1), (c3 high2); reflexivity. }
  rewrite <- !K in E. discriminate.
Qed.

Definition at_least_crown (a : crown) (x : crown) : bool := crown_le a x.

Theorem four_cups_show_the_crown :
  shows crown_le [at_least_crown low1; at_least_crown low2; at_least_crown high1; at_least_crown high2].
Proof. intros [] []; reflexivity. Qed.

Print Assumptions ups_le_length.
Print Assumptions ups_mono.
Print Assumptions ups_grow.
Print Assumptions a_climb_needs_a_cup_for_every_step.
Print Assumptions words_length.
Print Assumptions in_words.
Print Assumptions telling_places_apart_needs_enough_cups.
Print Assumptions rises_implb.
Print Assumptions apart2.
Print Assumptions the_fan_is_a_dimension.
Print Assumptions fan_places_nodup.
Print Assumptions one_cup_cant_tell_the_fan_apart.
Print Assumptions two_cups_tell_the_fan_apart.
Print Assumptions two_cups_put_the_third_place_over_the_first.
Print Assumptions two_cups_cant_show_the_fan.
Print Assumptions three_cups_show_the_fan.
Print Assumptions the_crown_is_a_dimension.
Print Assumptions two_cups_cant_tell_the_crown_apart.
Print Assumptions three_cups_tell_the_crown_apart.
Print Assumptions three_cups_cant_show_the_crown.
Print Assumptions four_cups_show_the_crown.
