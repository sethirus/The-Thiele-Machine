(** The price a machine's own table forces.

    The kernel's toll asks for a price of at least 1 on any move that can
    raise the reading, and the number is written on the card by hand.
    This file takes the price off the card.  It reads the table: a move
    that sends two different states to one state costs 1, and a move
    that never does costs 0.

    In finite room that price is a toll (a reading that stays and rises
    makes the machine a Thiele machine with no price supplied), it is the
    least price that covers every merge, and it also falls on a merge
    that raises nothing, which the toll leaves free.  Without the bound
    on room a move can raise the reading and merge nothing.  Then every
    press lands on a place the run has never used. *)

From Coq Require Import List Bool Lia Arith.
From Kernel Require Import AxCore AxMerge AxThiele.
Import ListNotations.

Section Room.

Variable A : Type.
Variable P : BPre A.
Variable X : AxSys A P.

Notation St := (ax_state A P X).
Notation In' := (ax_instr A P X).
Notation step := (ax_step A P X).
Notation read := (ax_rec A P X).

Fixpoint press (i : In') (n : nat) (s : St) : St :=
  match n with
  | 0 => s
  | S n => step (press i n s) i
  end.

Lemma press_first (i : In') (n : nat) (s : St) :
  press i (S n) s = press i n (step s i).
Proof.
  induction n as [|n IH]; [reflexivity|].
  change (step (press i (S n) s) i = step (press i n (step s i)) i).
  now rewrite IH.
Qed.

Lemma press_rises (i : In') (n : nat) (s : St) :
  ax_grows (X:=X) -> bp_le P (read s) (read (press i n s)).
Proof.
  intros grows. induction n as [|n IH]; [apply bp_le_refl|].
  eapply bp_le_trans; [exact IH | apply grows].
Qed.

(** A move that raises the reading and merges nothing never lands on a
    place it has used.  The cost is a new place at every press. *)
Theorem a_rise_with_no_merge_takes_a_new_place (i : In') (s : St) :
  ax_grows (X:=X) -> ax_step_injective X i -> ax_exits (X:=X) s i ->
  forall a b, a < b -> press i a s <> press i b s.
Proof.
  intros grows inj up a. induction a as [|a IH]; intros b lt same.
  - destruct b as [|b]; [lia|]. apply up.
    simpl in same. rewrite same at 2.
    change (step (press i b s) i) with (press i (S b) s).
    rewrite press_first. apply press_rises. exact grows.
  - destruct b as [|b]; [lia|]. simpl in same.
    apply inj in same. exact (IH b ltac:(lia) same).
Qed.

Section Finite.

Variable all : list St.
Hypothesis finite : ax_finite X all.
Variable eq_dec : forall a b : St, {a = b} + {a <> b}.

Definition meets (i : In') (a b : St) : bool :=
  if eq_dec a b then false
  else if eq_dec (step a i) (step b i) then true else false.

(** Does the move send two different states to one state? *)
Definition merges (i : In') : bool :=
  existsb (fun a => existsb (meets i a) all) all.

Lemma merges_spec (i : In') :
  merges i = true <-> exists a b, a <> b /\ step a i = step b i.
Proof.
  unfold merges. rewrite existsb_exists. split.
  - intros [a [_ H]]. apply existsb_exists in H. destruct H as [b [_ H]].
    exists a, b. unfold meets in H.
    destruct (eq_dec a b); [discriminate|].
    destruct (eq_dec (step a i) (step b i)); [auto | discriminate].
  - intros [a [b [ne same]]]. exists a. split; [apply finite|].
    apply existsb_exists. exists b. split; [apply finite|].
    unfold meets. destruct (eq_dec a b); [contradiction|].
    destruct (eq_dec (step a i) (step b i)); [reflexivity | contradiction].
Qed.

Lemma merges_false (i : In') :
  merges i = false <-> ax_step_injective X i.
Proof.
  split.
  - intros none a b same. destruct (eq_dec a b) as [e|ne]; [exact e|].
    assert (H : merges i = true) by (apply merges_spec; eauto).
    congruence.
  - intros inj. destruct (merges i) eqn:E; [|reflexivity].
    apply merges_spec in E. destruct E as [a [b [ne same]]].
    exfalso. apply ne. exact (inj a b same).
Qed.

(** The price read off the table. *)
Definition forced_cost (i : In') : nat := if merges i then 1 else 0.

Definition forced : AxSys A P := mk_axsys A P St In' step forced_cost read.

Theorem forced_prices_every_merge : ax_merging_priced forced.
Proof.
  intros i not_inj. simpl. unfold forced_cost.
  destruct (merges i) eqn:E; [lia|].
  exfalso. apply not_inj. apply merges_false. exact E.
Qed.

(** The toll is a theorem about the table's own price. *)
Theorem forced_toll : ax_grows (X:=X) -> ax_a2 (X:=forced).
Proof.
  intros grows.
  exact (ax_a2_from_merge_price (X:=forced) all finite grows
           forced_prices_every_merge).
Qed.

Lemma forced_run (tr : list In') (s : St) :
  ax_run (X:=forced) tr s = ax_run (X:=X) tr s.
Proof. revert s. induction tr as [|i tr IH]; intros s; [reflexivity|]. apply IH. Qed.

(** A reading that stays and somewhere rises makes a finite machine a
    Thiele machine.  No price is supplied. *)
Theorem a_kept_rising_reading_is_enough (starts : St -> Prop) :
  ax_grows (X:=X) -> ax_distinction X starts -> ax_thiele forced starts.
Proof.
  intros grows [s [tr [start up]]]. split; [exact (forced_toll grows)|].
  split; [exact grows|].
  exists s, tr. split; [exact start|]. rewrite forced_run. exact up.
Qed.

(** Any price list covers every merge exactly when it is at least the
    table's price on every move. *)
Theorem forced_is_the_least_price (c : In' -> nat) :
  ax_merging_priced (mk_axsys A P St In' step c read) <->
  forall i, forced_cost i <= c i.
Proof.
  split.
  - intros priced i. unfold forced_cost. destruct (merges i) eqn:E; [|lia].
    apply (priced i). intros inj.
    apply merges_false in inj. congruence.
  - intros above i not_inj. simpl. specialize (above i).
    unfold forced_cost in above. destruct (merges i) eqn:E; [exact above|].
    exfalso. apply not_inj. apply merges_false. exact E.
Qed.

(** Every move the toll must price is a move the table prices. *)
Theorem a_rising_move_is_priced_by_the_table (s : St) (i : In') :
  ax_grows (X:=X) -> ax_exits (X:=X) s i -> forced_cost i = 1.
Proof.
  intros grows up. unfold forced_cost. destruct (merges i) eqn:E; [reflexivity|].
  exfalso. apply (ax_growth_exit_merges all s i finite grows up).
  apply merges_false. exact E.
Qed.

(** So the price on the card of any Thiele machine is at least the
    table's price on every move that raises the reading. *)
Theorem the_card_covers_the_table_on_rises (starts : St -> Prop) (s : St) (i : In') :
  ax_thiele X starts -> ax_exits (X:=X) s i ->
  forced_cost i = 1 /\ ax_cost A P X i >= 1.
Proof.
  intros [toll [grows _]] up. split.
  - exact (a_rising_move_is_priced_by_the_table s i grows up).
  - exact (toll s i up).
Qed.


(** How many tickets a press needs.  A ticket is a number handed out at
    the press.  The tickets cover the move when the new state and the
    ticket together tell which state the press began in. *)

Definition covers (i : In') (k : nat) (g : St -> nat) : Prop :=
  (forall s, g s < k) /\ forall a b, step a i = step b i -> g a = g b -> a = b.

Definition lands (i : In') (y : St) (s : St) : bool :=
  if eq_dec (step s i) y then true else false.

(** The states a move sends to one given state. *)
Definition fiber (i : In') (y : St) : list St := filter (lands i y) all.

(** The most states the move sends to any one state. *)
Definition fan (i : In') : nat :=
  fold_right Nat.max 0 (map (fun y => length (fiber i y)) all).

Lemma fiber_spec (i : In') (y s : St) : In s (fiber i y) <-> step s i = y.
Proof.
  unfold fiber, lands. rewrite filter_In. split.
  - intros [_ H]. destruct (eq_dec (step s i) y); [assumption | discriminate].
  - intros e. split; [apply finite|]. destruct (eq_dec (step s i) y); [reflexivity | contradiction].
Qed.

Lemma fiber_nodup (i : In') (y : St) : NoDup (fiber i y).
Proof. apply NoDup_filter. apply finite. Qed.

Lemma max_above (f : St -> nat) (l : list St) (y : St) :
  In y l -> f y <= fold_right Nat.max 0 (map f l).
Proof.
  induction l as [|x l IH]; simpl; [contradiction|].
  intros [e | inl]; [subst; lia | specialize (IH inl); lia].
Qed.

Lemma max_below (f : St -> nat) (l : list St) (k : nat) :
  (forall y, In y l -> f y <= k) -> fold_right Nat.max 0 (map f l) <= k.
Proof.
  induction l as [|x l IH]; simpl; intros below; [lia|].
  pose proof (below x (or_introl eq_refl)).
  assert (fold_right Nat.max 0 (map f l) <= k) by (apply IH; intros; apply below; now right).
  lia.
Qed.

Lemma map_nodup_on (g : St -> nat) (l : list St) :
  NoDup l -> (forall a b, In a l -> In b l -> g a = g b -> a = b) ->
  NoDup (map g l).
Proof.
  induction 1 as [|x l notin nodup IH]; intros apart; simpl; constructor.
  - intros inmap. apply in_map_iff in inmap. destruct inmap as [z [same inz]].
    apply notin. rewrite <- (apart z x); [exact inz | now right | now left | exact same].
  - apply IH. intros a b ina inb. apply apart; now right.
Qed.

Fixpoint pos (s : St) (l : list St) : nat :=
  match l with
  | [] => 0
  | x :: l => if eq_dec s x then 0 else S (pos s l)
  end.

Lemma pos_small (s : St) (l : list St) : In s l -> pos s l < length l.
Proof.
  induction l as [|x l IH]; simpl; [contradiction|].
  intros inl. destruct (eq_dec s x); [lia|].
  destruct inl as [e | inl]; [congruence|]. specialize (IH inl). lia.
Qed.

Lemma pos_apart (a b : St) (l : list St) :
  In a l -> In b l -> pos a l = pos b l -> a = b.
Proof.
  induction l as [|x l IH]; simpl; [contradiction|].
  intros ina inb. destruct (eq_dec a x) as [ea|na]; destruct (eq_dec b x) as [eb|nb];
    try congruence; try discriminate.
  intros same. injection same as same.
  destruct ina as [e|ina]; [congruence|]. destruct inb as [e|inb]; [congruence|].
  exact (IH ina inb same).
Qed.

(** The least number of tickets that covers a press is the most states
    the move sends to one state. *)
Theorem the_tickets_a_press_needs (i : In') (k : nat) :
  (exists g, covers i k g) <-> fan i <= k.
Proof.
  split.
  - intros [g [small apart]]. unfold fan. apply max_below. intros y _.
    assert (nodup : NoDup (map g (fiber i y))).
    { apply map_nodup_on; [apply fiber_nodup|].
      intros a b ina inb. apply fiber_spec in ina. apply fiber_spec in inb.
      apply apart. congruence. }
    assert (inside : incl (map g (fiber i y)) (seq 0 k)).
    { intros n inn. apply in_map_iff in inn. destruct inn as [s [e _]].
      apply in_seq. specialize (small s). lia. }
    pose proof (NoDup_incl_length nodup inside) as len.
    rewrite map_length, seq_length in len. exact len.
  - intros enough. exists (fun s => pos s (fiber i (step s i))). split.
    + intros s.
      assert (own : In s (fiber i (step s i))) by (now apply fiber_spec).
      pose proof (pos_small s _ own).
      pose proof (max_above (fun y => length (fiber i y)) all (step s i)
                    (proj2 finite (step s i))).
      unfold fan in enough. lia.
    + intros a b same samepos. rewrite same in samepos.
      apply (pos_apart a b (fiber i (step b i))); [| |exact samepos].
      * apply fiber_spec. exact same.
      * now apply fiber_spec.
Qed.

(** A list with no repeats, all of whose members are equal, has at
    most one member. *)
Lemma one_kind_at_most_once (l : list St) :
  NoDup l -> (forall a b, In a l -> In b l -> a = b) -> length l <= 1.
Proof.
  destruct l as [|x [|y l]]; simpl; intros nd same; try lia.
  exfalso. inversion nd as [|? ? notin]; subst.
  apply notin. left. symmetry. apply same; simpl; auto.
Qed.

(** The table's price is 0 exactly when one ticket covers the press. *)
Theorem free_exactly_when_one_ticket_covers (i : In') :
  forced_cost i = 0 <-> fan i <= 1.
Proof.
  rewrite <- the_tickets_a_press_needs. unfold forced_cost. split.
  - destruct (merges i) eqn:E; [discriminate|]. intros _.
    apply merges_false in E. apply the_tickets_a_press_needs.
    apply max_below. intros y _.
    apply one_kind_at_most_once; [apply fiber_nodup|].
    intros a b ina inb. apply fiber_spec in ina. apply fiber_spec in inb.
    apply E. congruence.
  - intros [g [small apart]]. destruct (merges i) eqn:E; [|reflexivity].
    apply merges_spec in E. destruct E as [a [b [ne same]]].
    exfalso. apply ne. apply (apart a b same).
    pose proof (small a). pose proof (small b). lia.
Qed.

(** Setting a machine up.  A move that puts the machine in its start
    state whatever state it was in sends every state to one.  It needs
    a ticket for every state of the room. *)

Lemma filter_short (f : St -> bool) (l : list St) : length (filter f l) <= length l.
Proof. induction l as [|x l IH]; simpl; [lia|]. destruct (f x); simpl; lia. Qed.

Lemma filter_all (f : St -> bool) (l : list St) :
  (forall x, f x = true) -> filter f l = l.
Proof.
  intros yes. induction l as [|x l IH]; simpl; [reflexivity|].
  rewrite yes, IH. reflexivity.
Qed.

Theorem a_fresh_start_sends_the_whole_room_to_one (i : In') (s0 : St) :
  (forall s, step s i = s0) -> fan i = length all.
Proof.
  intros reset. apply Nat.le_antisymm.
  - unfold fan. apply max_below. intros y _. apply filter_short.
  - assert (whole : fiber i s0 = all).
    { unfold fiber. apply filter_all. intros s. unfold lands.
      destruct (eq_dec (step s i) s0) as [|ne]; [reflexivity|].
      exfalso. apply ne. apply reset. }
    pose proof (max_above (fun y => length (fiber i y)) all s0 (proj2 finite s0)) as top.
    simpl in top. rewrite whole in top. exact top.
Qed.

Theorem a_fresh_start_needs_a_ticket_for_every_state (i : In') (s0 : St) (k : nat) :
  (forall s, step s i = s0) ->
  ((exists g, covers i k g) <-> length all <= k).
Proof.
  intros reset. rewrite the_tickets_a_press_needs.
  rewrite (a_fresh_start_sends_the_whole_room_to_one i s0 reset). reflexivity.
Qed.

End Finite.

End Room.

Arguments press {A P} X i n s.
Arguments forced {A P} X all eq_dec.
Arguments forced_cost {A P} X all eq_dec i.
Arguments fan {A P} X all eq_dec i.

(** Questions.  Ask of any reading "is it at least a?".  The answer is
    yes or no.  A machine's reading stays exactly as each such answer
    stays, and it rises exactly when one of them goes from no to yes.
    So a machine is a Thiele machine exactly when it holds one question
    that is answered and stays answered, which is the point. *)

Section Questions.

Variable A : Type.
Variable P : BPre A.
Variable X : AxSys A P.
Variable starts : ax_state A P X -> Prop.

Lemma view_run (a : A) (tr : list (ax_instr A P X)) (s : ax_state A P X) :
  ax_run (X:=ax_view X a) tr s = ax_run (X:=X) tr s.
Proof. revert s. induction tr as [|i tr IH]; intros s; [reflexivity|]. apply IH. Qed.

Theorem a_question_keeps_its_answer (a : A) :
  ax_grows (X:=X) -> ax_grows (X:=ax_view X a).
Proof.
  intros grows s i. apply (proj2 (two_le _ _)). simpl. intros yes.
  eapply bp_le_trans; [exact yes | apply grows].
Qed.

Theorem a_rise_is_a_question_answered (s : ax_state A P X) (i : ax_instr A P X) :
  ax_exits (X:=X) s i -> exists a, ax_exits (X:=ax_view X a) s i.
Proof.
  intros up. exists (ax_rec A P X (ax_step A P X s i)). intros le. apply up.
  exact (proj1 (two_le _ _) le (bp_le_refl P _)).
Qed.

Theorem a_machine_settles_exactly_when_a_question_does :
  ax_distinction X starts <-> exists a, ax_distinction (ax_view X a) starts.
Proof.
  split.
  - intros [s [tr [start up]]].
    exists (ax_rec A P X (ax_run (X:=X) tr s)), s, tr.
    split; [exact start|]. intros le. apply up. rewrite view_run in le.
    exact (proj1 (two_le _ _) le (bp_le_refl P _)).
  - intros [a [s [tr [start up]]]]. exists s, tr. split; [exact start|].
    intros le. apply up. rewrite view_run. apply (proj2 (two_le _ _)).
    simpl. intros yes. eapply bp_le_trans; [exact yes | exact le].
Qed.

Variable all : list (ax_state A P X).
Hypothesis finite : ax_finite X all.
Variable eq_dec : forall a b : ax_state A P X, {a = b} + {a <> b}.

Theorem a_thiele_machine_is_a_machine_that_holds_a_point :
  ax_grows (X:=X) ->
  (ax_thiele (forced X all eq_dec) starts <->
   exists a, ax_thiele (forced (ax_view X a) all eq_dec) starts).
Proof.
  intros grows. split.
  - intros [_ [_ [s [tr [start up]]]]]. rewrite forced_run in up.
    destruct (proj1 a_machine_settles_exactly_when_a_question_does
                (ex_intro _ s (ex_intro _ tr (conj start up)))) as [a settled].
    exists a.
    apply (a_kept_rising_reading_is_enough bool two_pre (ax_view X a) all finite eq_dec).
    + apply a_question_keeps_its_answer. exact grows.
    + exact settled.
  - intros [a [_ [_ [s [tr [start up]]]]]]. rewrite forced_run in up.
    apply (a_kept_rising_reading_is_enough A P X all finite eq_dec starts grows).
    apply a_machine_settles_exactly_when_a_question_does.
    exists a, s, tr. split; assumption.
Qed.

End Questions.

(** The point: one place, one question, no price on the card. *)

Inductive dot := blank | yes | no.
Inductive shut := say_yes | say_no.

Definition settle (d : dot) (c : shut) : dot :=
  match d with
  | blank => match c with say_yes => yes | say_no => no end
  | d => d
  end.

Definition answered (d : dot) : bool :=
  match d with blank => false | _ => true end.

Definition point : AxSys bool two_pre :=
  mk_axsys bool two_pre dot shut settle (fun _ => 0) answered.

Definition dots : list dot := [blank; yes; no].

Definition dot_dec : forall a b : dot, {a = b} + {a <> b}.
Proof. decide equality. Defined.

Lemma dots_finite : ax_finite point dots.
Proof.
  split.
  - repeat constructor; simpl; intuition discriminate.
  - intros []; simpl; auto.
Qed.

Lemma point_grows : ax_grows (X:=point).
Proof. intros [] []; reflexivity. Qed.

Theorem the_table_prices_each_closing_at_one :
  forced_cost point dots dot_dec say_yes = 1 /\
  forced_cost point dots dot_dec say_no = 1.
Proof. split; reflexivity. Qed.

Theorem a_closing_needs_two_tickets :
  fan point dots dot_dec say_yes = 2 /\ fan point dots dot_dec say_no = 2.
Proof. split; reflexivity. Qed.

Theorem the_point_needs_no_price_on_its_card :
  ax_thiele (forced point dots dot_dec) (fun d => d = blank).
Proof.
  apply (a_kept_rising_reading_is_enough bool two_pre point dots dots_finite dot_dec).
  - exact point_grows.
  - exists blank, [say_yes]. split; [reflexivity|].
    unfold bp_le. simpl. discriminate.
Qed.

Theorem with_the_card_as_written_the_point_is_not_one :
  ~ ax_thiele point (fun d => d = blank).
Proof.
  intros [toll _]. specialize (toll blank say_yes).
  assert (up : ax_exits (X:=point) blank say_yes)
    by (unfold ax_exits, bp_le; simpl; discriminate).
  specialize (toll up). simpl in toll. lia.
Qed.

(** A wipe the toll leaves free.  The record is the first bit.  The
    second bit is scratch. *)

Inductive job := keep | wipe.

Definition desk_step (s : bool * bool) (j : job) : bool * bool :=
  match j with
  | keep => (true, snd s)
  | wipe => (fst s, false)
  end.

Definition wiping : AxSys bool two_pre :=
  mk_axsys bool two_pre (bool * bool) job desk_step
    (fun j => match j with keep => 1 | wipe => 0 end) fst.

Definition pairs : list (bool * bool) :=
  [(false, false); (false, true); (true, false); (true, true)].

Definition pair_dec : forall a b : bool * bool, {a = b} + {a <> b}.
Proof. decide equality; apply Bool.bool_dec. Defined.

Theorem the_toll_lets_a_wipe_go_free :
  ax_thiele wiping (fun s => fst s = false) /\
  ~ ax_step_injective wiping wipe /\
  ax_cost bool two_pre wiping wipe = 0.
Proof.
  split; [|split; [|reflexivity]].
  - split; [|split].
    + intros [a b] [] up; simpl; [lia|].
      exfalso. apply up. apply bp_le_refl.
    + intros [[] b] []; reflexivity.
    + exists (false, false), [keep]. split; [reflexivity|].
      unfold bp_le. simpl. discriminate.
  - intros inj. specialize (inj (false, true) (false, false) eq_refl). discriminate.
Qed.

Theorem the_table_prices_the_wipe :
  forced_cost wiping pairs pair_dec wipe = 1 /\
  forced_cost wiping pairs pair_dec keep = 1.
Proof. split; reflexivity. Qed.

(** The three positions of Chapter nineteen: blank, once and twice, with
    the box up at once and twice.  Flip takes blank to once, smooth takes
    once to twice, and each fixes the rest.  Smooth sends once and twice to
    twice and never raises the box, so the toll leaves it free; the table
    charges it 1, as it charges flip. *)

Inductive position := Blank | Once | Twice.
Inductive button := Flip | Smooth.

Definition three_step (s : position) (p : button) : position :=
  match p, s with
  | Flip, Blank => Once
  | Smooth, Once => Twice
  | _, _ => s
  end.

Definition box (s : position) : bool := match s with Blank => false | _ => true end.

Definition three_states : AxSys bool two_pre :=
  mk_axsys bool two_pre position button three_step
    (fun p => match p with Flip => 1 | Smooth => 0 end) box.

Definition threes : list position := [Blank; Once; Twice].

Definition three_dec : forall a b : position, {a = b} + {a <> b}.
Proof. decide equality. Defined.

Theorem smoothing_merges_and_raises_nothing :
  ax_thiele three_states (fun s => s = Blank) /\
  ~ ax_step_injective three_states Smooth /\
  (forall s, ~ ax_exits (X:=three_states) s Smooth) /\
  ax_cost bool two_pre three_states Smooth = 0 /\
  forced_cost three_states threes three_dec Smooth = 1 /\
  forced_cost three_states threes three_dec Flip = 1.
Proof.
  split; [|split; [|split; [|split; [reflexivity | split; reflexivity]]]].
  - split; [|split].
    + intros s [] up; simpl; [lia|].
      exfalso. apply up. destruct s; apply bp_le_refl.
    + intros [] []; reflexivity.
    + exists Blank, [Flip]. split; [reflexivity|].
      unfold bp_le. simpl. discriminate.
  - intros inj. specialize (inj Once Twice eq_refl). discriminate.
  - intros s up. apply up. destruct s; apply bp_le_refl.
Qed.

(** One move that keeps the answer and wipes the scratch bit sends four
    states to one.  The toll asks for 1.  The table asks for four
    tickets, which is two bits. *)

Definition both_step (s : bool * bool) (_ : unit) : bool * bool := (true, false).

Definition both : AxSys bool two_pre :=
  mk_axsys bool two_pre (bool * bool) unit both_step (fun _ => 1) fst.

Theorem keeping_and_wiping_at_once_takes_two_bits :
  ax_thiele both (fun s => fst s = false) /\
  fan both pairs pair_dec tt = 4 /\ Nat.log2_up (fan both pairs pair_dec tt) = 2.
Proof.
  split; [|split; reflexivity]. split; [|split].
  - intros s i _. simpl. lia.
  - intros [[] b] []; reflexivity.
  - exists (false, false), [tt]. split; [reflexivity|].
    unfold bp_le. simpl. discriminate.
Qed.

(** Any machine that stops.  Take any states and moves at all, and any
    yes-or-no test for "stopped" that stays yes once it is yes.  Write
    nothing on the card.  If some permitted start is not stopped and
    some run from it stops, the machine is a Thiele machine at its
    table's price, and one of its moves sends two states to one. *)

Section Stops.

Variables (T J : Type) (go : T -> J -> T) (stopped : T -> bool).
Variable starts : T -> Prop.

Definition stopping : AxSys bool two_pre :=
  mk_axsys bool two_pre T J go (fun _ => 0) stopped.

Variable every : list T.
Hypothesis finite : ax_finite stopping every.
Variable same : forall a b : T, {a = b} + {a <> b}.

Hypothesis stays : forall s i, stopped s = true -> stopped (go s i) = true.
Hypothesis stops : exists s tr,
  starts s /\ stopped s = false /\ stopped (ax_run (X:=stopping) tr s) = true.

Theorem a_machine_that_stops_is_a_thiele_machine :
  ax_thiele (forced stopping every same) starts.
Proof.
  apply (a_kept_rising_reading_is_enough bool two_pre stopping every finite same).
  - intros s i. apply two_le. apply stays.
  - destruct stops as [s [tr [start [before after]]]]. exists s, tr.
    split; [exact start|]. intros le.
    pose proof (proj1 (two_le _ _) le after) as bad. simpl in bad. congruence.
Qed.

Theorem stopping_sends_two_states_to_one :
  exists i a b, a <> b /\ go a i = go b i.
Proof.
  destruct (thiele_has_a_priced_move bool two_pre (forced stopping every same) starts
              a_machine_that_stops_is_a_thiele_machine) as [i priced].
  exists i. simpl in priced. unfold forced_cost in priced.
  destruct (merges bool two_pre stopping every same i) eqn:E; [|lia].
  apply (merges_spec bool two_pre stopping every finite same) in E. exact E.
Qed.

End Stops.

(** Halting in any room.  No bound on the states is used here.  Take
    any states and moves and a test for "halted" whose halted states
    stay where they are.  If a run goes from not halted to halted, the
    move that halts it sends two different states to one: the state it
    halted from, and the halted state itself.  The premise is the
    stay-put convention of ledger rows 5, P14 and P15.  A machine whose
    halted state has no next step, or one that keeps counting after it
    halts, is outside this result. *)

Section Halts.

Variables (T J : Type) (go : T -> J -> T) (halted : T -> bool).
Hypothesis put : forall s i, halted s = true -> go s i = s.

Fixpoint goes (tr : list J) (s : T) : T :=
  match tr with
  | [] => s
  | i :: tr => goes tr (go s i)
  end.

Theorem halting_sends_two_states_to_one_in_any_room (s : T) (tr : list J) :
  halted s = false -> halted (goes tr s) = true ->
  exists i a b, a <> b /\ go a i = go b i.
Proof.
  revert s. induction tr as [|i tr IH]; intros s before after.
  - simpl in after. congruence.
  - simpl in after. destruct (halted (go s i)) eqn:E.
    + exists i, s, (go s i). split.
      * intros same. rewrite <- same in E. congruence.
      * symmetry. apply put. exact E.
    + exact (IH (go s i) E after).
Qed.

End Halts.

(** A clock in endless room: the reading rises at every tick and no two
    states ever merge. *)

Definition clock : AxSys nat nat_pre :=
  mk_axsys nat nat_pre nat unit (fun n _ => S n) (fun _ => 0) (fun n => n).

Theorem the_clock_merges_nothing : ax_step_injective clock tt.
Proof. intros a b same. simpl in same. lia. Qed.

Theorem the_clock_takes_a_new_place_every_tick (n a b : nat) :
  a < b -> press clock tt a n <> press clock tt b n.
Proof.
  apply (a_rise_with_no_merge_takes_a_new_place nat nat_pre clock tt n).
  - intros s i. apply nat_pre_le. simpl. lia.
  - exact the_clock_merges_nothing.
  - unfold ax_exits. rewrite nat_pre_le. simpl. lia.
Qed.

Print Assumptions a_rise_with_no_merge_takes_a_new_place.
Print Assumptions a_kept_rising_reading_is_enough.
Print Assumptions forced_is_the_least_price.
Print Assumptions the_card_covers_the_table_on_rises.
Print Assumptions the_point_needs_no_price_on_its_card.
Print Assumptions with_the_card_as_written_the_point_is_not_one.
Print Assumptions the_toll_lets_a_wipe_go_free.
Print Assumptions the_table_prices_the_wipe.
Print Assumptions smoothing_merges_and_raises_nothing.
Print Assumptions the_clock_takes_a_new_place_every_tick.
Print Assumptions the_tickets_a_press_needs.
Print Assumptions free_exactly_when_one_ticket_covers.
Print Assumptions a_closing_needs_two_tickets.
Print Assumptions keeping_and_wiping_at_once_takes_two_bits.
Print Assumptions a_machine_that_stops_is_a_thiele_machine.
Print Assumptions stopping_sends_two_states_to_one.
Print Assumptions a_fresh_start_sends_the_whole_room_to_one.
Print Assumptions a_fresh_start_needs_a_ticket_for_every_state.
Print Assumptions a_question_keeps_its_answer.
Print Assumptions a_rise_is_a_question_answered.
Print Assumptions a_machine_settles_exactly_when_a_question_does.
Print Assumptions a_thiele_machine_is_a_machine_that_holds_a_point.
Print Assumptions halting_sends_two_states_to_one_in_any_room.
