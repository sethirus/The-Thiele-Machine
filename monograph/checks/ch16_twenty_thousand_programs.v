(* SCOPE NOTE: standalone proof scope.  A short check written beside the book: it
   states the four doors, the programs and the generator that draws them on the Coq
   standard library alone, and does not import the foundation chain. *)
(** The twenty thousand programs.

    Chapter sixteen runs all four doors on the same twenty thousand programs,
    forty moves each, on a number from 0 to 5, with the long way at a
    thousand steps and the shortcut at one, and puts the result in a table.
    The programs are the ones monograph/checks/ch16_reading_the_box.py draws
    with Python's random.Random(2).  This file draws the same programs, with
    the same generator worked out word for word, runs the same doors on them,
    and gets the table by computation.

    A move writes a number, checks whether the number is even, or asks.  An
    ask with the box up takes the shortcut: one step, and wrong when the
    number is odd.  With the box down it takes the long way: a thousand
    steps, and right.

      the_first_five_words      the generator's first five words, the same
                                five random.Random(2).getrandbits(32) hands
                                back.
      the_first_program         the first of the twenty thousand programs,
                                move for move.
      the_twenty_thousand_programs
                                the table: the long way averages 25,992
                                steps; the door whose editions wrap answers
                                wrong 37,564 times and averages 17,027; the
                                door with four editions to spend, the door
                                with one box knocked down by every write and
                                the door with a box for each value checked
                                are never wrong and average 22,529, 20,082
                                and 17,997; editions that never run out are
                                never wrong either; the fourth door never
                                holds more than three boxes; and no draw of a
                                number ran out of tries.
      the_second_door_is_never_wrong
      the_third_door_is_never_wrong
      the_fourth_door_is_never_wrong
                                not only on these programs: on every
                                program, from any start the door's own rule
                                allows.
      the_fourth_door_holds_at_most_three_boxes
                                on every program that writes numbers from 0
                                to 5, since only 0, 2 and 4 pass. *)

From Coq Require Import NArith List Bool Arith Lia.
Import ListNotations.

(** * The generator

    Python's generator is the Mersenne Twister: 624 words of 32 bits, mixed
    into the next 624 every time they're used up, and each word scrambled on
    the way out.  Seeding it with 2 starts from the seed 19650218 and stirs
    the 2 in. *)

Open Scope N_scope.

Definition m32 (x : N) : N := N.land x 4294967295.

Fixpoint init_rest (prev i : N) (n : nat) : list N :=
  match n with
  | O => []
  | S n' => let x := m32 (m32 (1812433253 * N.lxor prev (N.shiftr prev 30)) + i) in
            x :: init_rest x (i + 1) n'
  end.

Definition init_genrand (s : N) : list N := s :: init_rest s 1 623.

(** The two stirring passes.  The key is the one word 2. *)
Definition mix1 (x p : N) : N :=
  m32 (N.lxor x (m32 (N.lxor p (N.shiftr p 30) * 1664525)) + 2).

Definition mix2 (x p i : N) : N :=
  m32 (N.lxor x (m32 (N.lxor p (N.shiftr p 30) * 1566083941)) + 4294967296 - i).

Fixpoint scan1 (p : N) (l : list N) : list N :=
  match l with [] => [] | x :: r => let y := mix1 x p in y :: scan1 y r end.

Fixpoint scan2 (p i : N) (l : list N) : list N :=
  match l with [] => [] | x :: r => let y := mix2 x p i in y :: scan2 y (i + 1) r end.

(** The first pass runs once down the words and once more on the second,
    with the first word set to the last; so does the second pass, which
    then sets the first word to 2 to the 31. *)
Definition seed_two : list N :=
  match init_genrand 19650218 with
  | [] => []
  | m0 :: rest =>
      let s := scan1 m0 rest in
      let s623 := last s 0 in
      match s with
      | [] => []
      | s1 :: srest =>
          let t1 := mix1 s1 s623 in
          let u := scan2 t1 2 srest in
          2147483648 :: mix2 t1 (last u 0) 1 :: u
      end
  end.

Definition gmix (a b : N) : N :=
  let y := N.lor (N.land a 2147483648) (N.land b 2147483647) in
  N.lxor (N.shiftr y 1) (if N.odd y then 2567483615 else 0).

Fixpoint gmixes (l : list N) : list N :=
  match l with
  | a :: ((b :: _) as r) => gmix a b :: gmixes r
  | _ => []
  end.

Fixpoint xors (l1 l2 : list N) : list N :=
  match l1, l2 with
  | a :: r, b :: s => N.lxor a b :: xors r s
  | _, _ => []
  end.

(** The next 624 words.  Word k takes word k + 397 and the mix of words k
    and k + 1; past the end, the words it takes are new ones. *)
Definition twist (old : list N) : list N :=
  let G := gmixes old in
  let A := xors (skipn 397 old) (firstn 227 G) in
  let B := xors A (firstn 227 (skipn 227 G)) in
  let C := xors (firstn 169 B) (skipn 454 G) in
  A ++ B ++ C ++ [N.lxor (nth 169 B 0) (gmix (nth 623 old 0) (hd 0 A))].

Definition temper (y : N) : N :=
  let y1 := N.lxor y (N.shiftr y 11) in
  let y2 := N.lxor y1 (N.land (N.shiftl y1 7) 2636928640) in
  let y3 := N.lxor y2 (N.land (N.shiftl y2 15) 4022730752) in
  N.lxor y3 (N.shiftr y3 18).

Record gen := { left_words : list N; words : list N }.

Definition next (g : gen) : N * gen :=
  match left_words g with
  | x :: r => (temper x, {| left_words := r; words := words g |})
  | [] => let w := twist (words g) in
          match w with
          | x :: r => (temper x, {| left_words := r; words := w |})
          | [] => (0, g)
          end
  end.

Definition start : gen := {| left_words := []; words := seed_two |}.

Fixpoint take (n : nat) (g : gen) : list N :=
  match n with O => [] | S n' => let '(x, g') := next g in x :: take n' g' end.

Theorem the_first_five_words :
  take 5 start = [4106135923; 3707026329; 4070888059; 3646664648; 242886303].
Proof. vm_compute. reflexivity. Qed.

(** Python's random() takes two words a and b and makes the fraction
    (a * 2^26 + b) / 2^53, with a the first word's top 27 bits and b the
    second's top 26.  As fractions, 0.2 is 3602879701896397 / 2^54 and 0.35
    is 3152519739159347 / 2^53, so random() < 0.2 exactly when
    a * 2^26 + b <= 1801439850948198, and random() < 0.35 exactly when
    a * 2^26 + b < 3152519739159347. *)
Definition draw53 (g : gen) : N * gen :=
  let '(x, g1) := next g in
  let '(y, g2) := next g1 in
  (N.shiftr x 5 * 67108864 + N.shiftr y 6, g2).

(** randrange(6): the top three bits of a word, drawn again while they read
    6 or 7.  The flag says the tries didn't run out. *)
Fixpoint below6 (tries : nat) (g : gen) : N * gen * bool :=
  match tries with
  | O => (0, g, false)
  | S f => let '(x, g1) := next g in
           let r := N.shiftr x 29 in
           if N.ltb r 6 then (r, g1, true) else below6 f g1
  end.

(** * The programs *)

Inductive move := WRITE (a : nat) | CHECK | ASK.

(** A move is a write one time in five, a check three times in twenty, and
    an ask the rest: rand_prog in the Python check. *)
Fixpoint rand_prog (n : nat) (g : gen) : list move * gen * bool :=
  match n with
  | O => ([], g, true)
  | S n' =>
      let '(r, g1) := draw53 g in
      if N.leb r 1801439850948198 then
        let '(a, g2, ok) := below6 64 g1 in
        let '(rest, g3, ok') := rand_prog n' g2 in (WRITE (N.to_nat a) :: rest, g3, ok && ok')
      else if N.ltb r 3152519739159347 then
        let '(rest, g2, ok) := rand_prog n' g1 in (CHECK :: rest, g2, ok)
      else
        let '(rest, g2, ok) := rand_prog n' g1 in (ASK :: rest, g2, ok)
  end.

Theorem the_first_program :
  fst (fst (rand_prog 40 start)) =
  [ASK; ASK; WRITE 0; ASK; WRITE 5; ASK; CHECK; CHECK; WRITE 5; WRITE 3;
   ASK; ASK; ASK; ASK; ASK; ASK; ASK; ASK; ASK; ASK;
   ASK; ASK; ASK; ASK; WRITE 1; CHECK; WRITE 2; WRITE 4; ASK; ASK;
   ASK; WRITE 3; ASK; ASK; ASK; ASK; ASK; ASK; ASK; ASK].
Proof. vm_compute. reflexivity. Qed.

(** * The four doors *)

Definition passes (x : nat) : bool := Nat.even x.
Definition has (l : list nat) (a : nat) : bool := existsb (Nat.eqb a) l.
Definition add (a : nat) (l : list nat) : list nat := if has l a then l else a :: l.

(** An ask: with the box up, one step, and one more wrong answer when the
    number fails; with it down, a thousand steps and the right answer. *)
Definition ask (boxed : bool) (x : nat) (steps wrong : N) : N * N :=
  if boxed then (steps + 1, if passes x then wrong else wrong + 1) else (steps + 1000, wrong).

(** The first door: a box for each edition, and editions 0 to 3 that wrap. *)
Fixpoint door1 (p : list move) (x v : nat) (bs : list nat) (st w : N) : N * N :=
  match p with
  | [] => (st, w)
  | WRITE a :: r => door1 r a (Nat.modulo (S v) 4) bs st w
  | CHECK :: r => door1 r x v (if passes x then add v bs else bs) st w
  | ASK :: r => let '(st', w') := ask (has bs v) x st w in door1 r x v bs st' w'
  end.

(** The second door: four editions to spend, never reused; once they're
    gone the machine is spent, and takes the long way from then on. *)
Fixpoint door2 (p : list move) (x v : nat) (spent : bool) (bs : list nat) (st w : N) : N * N :=
  match p with
  | [] => (st, w)
  | WRITE a :: r => if Nat.ltb (S v) 4 && negb spent then door2 r a (S v) spent bs st w
                    else door2 r a v true bs st w
  | CHECK :: r => door2 r x v spent (if passes x && negb spent then add v bs else bs) st w
  | ASK :: r => let '(st', w') := ask (negb spent && has bs v) x st w in door2 r x v spent bs st' w'
  end.

(** The second door with editions that never run out. *)
Fixpoint door2_fresh (p : list move) (x v : nat) (bs : list nat) (st w : N) : N * N :=
  match p with
  | [] => (st, w)
  | WRITE a :: r => door2_fresh r a (S v) bs st w
  | CHECK :: r => door2_fresh r x v (if passes x then add v bs else bs) st w
  | ASK :: r => let '(st', w') := ask (has bs v) x st w in door2_fresh r x v bs st' w'
  end.

(** The third door: one box, knocked down by every write. *)
Fixpoint door3 (p : list move) (x : nat) (box : bool) (st w : N) : N * N :=
  match p with
  | [] => (st, w)
  | WRITE a :: r => door3 r a false st w
  | CHECK :: r => door3 r x (box || passes x) st w
  | ASK :: r => let '(st', w') := ask box x st w in door3 r x box st' w'
  end.

(** The fourth door: a box for each value that passed.  It also hands back
    how many boxes it holds at the end. *)
Fixpoint door4 (p : list move) (x : nat) (bs : list nat) (st w : N) : N * N * nat :=
  match p with
  | [] => (st, w, length bs)
  | WRITE a :: r => door4 r a bs st w
  | CHECK :: r => door4 r x (if passes x then add x bs else bs) st w
  | ASK :: r => let '(st', w') := ask (has bs x) x st w in door4 r x bs st' w'
  end.

(** No shortcut at all: the long way on every ask. *)
Fixpoint plain (p : list move) : N :=
  match p with [] => 0 | ASK :: r => 1000 + plain r | _ :: r => plain r end.

(** * The run *)

Record tally := {
  t_plain : N; t_steps1 : N; t_wrong1 : N; t_steps2 : N; t_wrong2 : N;
  t_steps3 : N; t_wrong3 : N; t_steps4 : N; t_wrong4 : N; t_fresh : N;
  t_most : nat; t_ok : bool }.

Definition tally0 := {| t_plain := 0; t_steps1 := 0; t_wrong1 := 0; t_steps2 := 0;
  t_wrong2 := 0; t_steps3 := 0; t_wrong3 := 0; t_steps4 := 0; t_wrong4 := 0;
  t_fresh := 0; t_most := 0; t_ok := true |}.

Definition count (p : list move) (ok : bool) (t : tally) : tally :=
  let '(s1, w1) := door1 p 0 0 [] 0 0 in
  let '(s2, w2) := door2 p 0 0 false [] 0 0 in
  let '(_, wf) := door2_fresh p 0 0 [] 0 0 in
  let '(s3, w3) := door3 p 0 false 0 0 in
  let '(s4, w4, nb) := door4 p 0 [] 0 0 in
  {| t_plain := t_plain t + plain p;
     t_steps1 := t_steps1 t + s1; t_wrong1 := t_wrong1 t + w1;
     t_steps2 := t_steps2 t + s2; t_wrong2 := t_wrong2 t + w2;
     t_steps3 := t_steps3 t + s3; t_wrong3 := t_wrong3 t + w3;
     t_steps4 := t_steps4 t + s4; t_wrong4 := t_wrong4 t + w4;
     t_fresh := t_fresh t + wf; t_most := Nat.max (t_most t) nb; t_ok := t_ok t && ok |}.

Fixpoint run_all (n : nat) (g : gen) (t : tally) : tally :=
  match n with
  | O => t
  | S n' => let '(p, g', ok) := rand_prog 40 g in run_all n' g' (count p ok t)
  end.

Definition the_run : tally := run_all (N.to_nat 20000) start tally0.

(** The table: average steps with no shortcut; then wrong answers and
    average steps for each door; then wrong answers with editions that
    never run out, the most boxes the fourth door held, and whether every
    draw of a number finished.  Averages are rounded down, as in the
    Python check. *)
Definition table :=
  let t := the_run in
  (t_plain t / 20000,
   (t_wrong1 t, t_steps1 t / 20000), (t_wrong2 t, t_steps2 t / 20000),
   (t_wrong3 t, t_steps3 t / 20000), (t_wrong4 t, t_steps4 t / 20000),
   t_fresh t, t_most t, t_ok t).

Theorem the_twenty_thousand_programs :
  table = (25992, (37564, 17027), (0, 22529), (0, 20082), (0, 17997), 0, 3%nat, true).
Proof. vm_compute. reflexivity. Qed.

Close Scope N_scope.

(** * Never wrong on any program *)

(** An ask that takes the shortcut only on a passing number adds no wrong
    answer. *)
Lemma a_sound_ask_adds_nothing : forall boxed x st w,
  (boxed = true -> passes x = true) -> snd (ask boxed x st w) = w.
Proof.
  intros [] x st w H; simpl; [rewrite (H eq_refl) |]; reflexivity.
Qed.

Lemma has_add : forall a b l, has (add a l) b = true -> b = a \/ has l b = true.
Proof.
  intros a b l. unfold add. destruct (has l a); [auto |].
  simpl. intro H. apply orb_true_iff in H as [H | H]; [left; apply Nat.eqb_eq in H; auto | auto].
Qed.

Lemma has_in : forall l b, has l b = true -> In b l.
Proof.
  intros l b H. unfold has in H. apply existsb_exists in H as [y [Hy Hb]].
  apply Nat.eqb_eq in Hb. subst. exact Hy.
Qed.

(** The second door's rule: every box is for an edition no later than the
    current one, and while the machine isn't spent, a box for the current
    edition means the number passed. *)
Definition door2_rule (x v : nat) (spent : bool) (bs : list nat) : Prop :=
  (forall e, In e bs -> e <= v) /\ (negb spent && has bs v = true -> passes x = true).

Theorem the_second_door_is_never_wrong : forall p x v spent bs st w,
  door2_rule x v spent bs -> snd (door2 p x v spent bs st w) = w.
Proof.
  induction p as [| [a | |] p IH]; intros x v spent bs st w [Hle Hcur]; simpl.
  - reflexivity.
  - destruct (Nat.ltb (S v) 4 && negb spent) eqn:E.
    + apply IH. split.
      * intros e He. specialize (Hle e He). lia.
      * intro H. apply andb_true_iff in H as [_ H]. apply has_in in H.
        specialize (Hle _ H). lia.
    + apply IH. split; [exact Hle | discriminate].
  - destruct (passes x && negb spent) eqn:E.
    + apply IH. apply andb_true_iff in E as [Ep Es]. split.
      * intros e He. unfold add in He. destruct (has bs v); [apply Hle; exact He |].
        destruct He as [<- | He]; [lia | apply Hle; exact He].
      * intros _. exact Ep.
    + apply IH. split; assumption.
  - destruct (ask (negb spent && has bs v) x st w) as [st' w'] eqn:A.
    assert (Hw : w' = w).
    { pose proof (a_sound_ask_adds_nothing (negb spent && has bs v) x st w Hcur) as H.
      rewrite A in H. exact H. }
    subst w'. apply IH. split; assumption.
Qed.

Theorem the_third_door_is_never_wrong : forall p x box st w,
  (box = true -> passes x = true) -> snd (door3 p x box st w) = w.
Proof.
  induction p as [| [a | |] p IH]; intros x box st w H; simpl.
  - reflexivity.
  - apply IH. discriminate.
  - apply IH. intro Hb. apply orb_true_iff in Hb as [Hb | Hb]; [apply H; exact Hb | exact Hb].
  - destruct (ask box x st w) as [st' w'] eqn:A.
    assert (Hw : w' = w).
    { pose proof (a_sound_ask_adds_nothing box x st w H) as E. rewrite A in E. exact E. }
    subst w'. apply IH. exact H.
Qed.

Theorem the_fourth_door_is_never_wrong : forall p x bs st w,
  (forall b, In b bs -> passes b = true) -> snd (fst (door4 p x bs st w)) = w.
Proof.
  induction p as [| [a | |] p IH]; intros x bs st w H; simpl.
  - reflexivity.
  - apply IH. exact H.
  - apply IH. destruct (passes x) eqn:E; [| exact H].
    intros b Hb. unfold add in Hb. destruct (has bs x); [apply H; exact Hb |].
    destruct Hb as [<- | Hb]; [exact E | apply H; exact Hb].
  - destruct (ask (has bs x) x st w) as [st' w'] eqn:A.
    assert (Hw : w' = w).
    { refine (eq_trans _ (a_sound_ask_adds_nothing (has bs x) x st w _)).
      - rewrite A. reflexivity.
      - intro Hh. apply H. apply has_in. exact Hh. }
    subst w'. apply IH. exact H.
Qed.

(** The second door with editions that never run out is never wrong on any
    program either: that's fresh_editions_never_wrong in ch16_four_doors.v,
    where wrap_four_moves_wrong has the first door wrong in four moves. *)

(** * At most three boxes *)

Lemma add_nodup : forall a l, NoDup l -> NoDup (add a l).
Proof.
  intros a l H. unfold add. destruct (has l a) eqn:E; [exact H |].
  constructor; [| exact H]. intro Hin.
  assert (Hh : has l a = true).
  { unfold has. apply existsb_exists. exists a. split; [exact Hin | apply Nat.eqb_refl]. }
  congruence.
Qed.

Lemma a_passing_number_below_six : forall b, b < 6 -> passes b = true -> In b [0; 2; 4].
Proof.
  intros b Hb Hp. do 6 (destruct b as [| b]; [simpl in *; auto; discriminate |]). lia.
Qed.

Definition writes_below_six (p : list move) : Prop :=
  forall a, In (WRITE a) p -> a < 6.

Theorem the_fourth_door_holds_at_most_three_boxes : forall p x bs st w,
  writes_below_six p -> x < 6 -> NoDup bs -> (forall b, In b bs -> passes b = true /\ b < 6) ->
  (snd (door4 p x bs st w) <= 3)%nat.
Proof.
  induction p as [| [a | |] p IH]; intros x bs st w Hw Hx Hnd Hb; simpl.
  - change 3 with (length [0; 2; 4]). apply (NoDup_incl_length Hnd).
    intros b Hin. destruct (Hb b Hin) as [Hp Hl].
    apply a_passing_number_below_six; assumption.
  - apply IH; try assumption.
    + intros a' Ha'. apply Hw. right. exact Ha'.
    + apply Hw. left. reflexivity.
  - apply IH; try assumption.
    + intros a' Ha'. apply Hw. right. exact Ha'.
    + destruct (passes x); [apply add_nodup; exact Hnd | exact Hnd].
    + destruct (passes x) eqn:E; [| exact Hb].
      intros b Hin. unfold add in Hin. destruct (has bs x); [apply Hb; exact Hin |].
      destruct Hin as [<- | Hin]; [split; assumption | apply Hb; exact Hin].
  - destruct (ask (has bs x) x st w) as [st' w'].
    apply IH; try assumption. intros a' Ha'. apply Hw. right. exact Ha'.
Qed.

Print Assumptions the_first_five_words.
Print Assumptions the_first_program.
Print Assumptions the_twenty_thousand_programs.
Print Assumptions a_sound_ask_adds_nothing.
Print Assumptions has_add.
Print Assumptions has_in.
Print Assumptions the_second_door_is_never_wrong.
Print Assumptions the_third_door_is_never_wrong.
Print Assumptions the_fourth_door_is_never_wrong.
Print Assumptions add_nodup.
Print Assumptions a_passing_number_below_six.
Print Assumptions the_fourth_door_holds_at_most_three_boxes.
