(* SCOPE NOTE: standalone proof scope.  A check written beside the book: it
   uses only the Coq standard library and does not import the foundation
   chain.  Its point has two edge states, open and shut, not the book's
   three, and every number in it is an integer. *)
(** Shutting the point for free, tried with a quantum world, where a step
    turns the whole without stretching it (a unitary; here every number is
    real, so it's a rotation).

    Taken as given, and stated below as definitions: the point has two edge
    states here, open and shut ([pt]); the outside has two states, 0 and 1
    ([ot]); a state of the whole is a list of amplitudes ([vec]); the step
    is W / sqrt 2, with W's entries 0, 1 and -1 ([W]); the start is
    v / sqrt 2 with v = |open,0> + |shut,1>, the point and the outside
    linked ([linked]); and a part's own state when the other isn't looked at
    ([point_alone], [outside_alone]).  A part's own state scales with the
    square of the length, so every statement below is the one about the
    state scaled to length one, multiplied through by a known whole
    number.

      W_over_root_two_is_a_rotation
                                W times its mirror is 2 times the identity,
                                so W / sqrt 2 is a rotation.
      the_link_pays_for_both    at the start each part alone is a fair coin;
                                one turn leaves the point shut for sure and
                                the outside at 0 for sure.  Both parts' own
                                uncertainty fell.  The whole was in one
                                definite state before and after, so what
                                got used up is the link between the parts.
      rotation_reopens          the turn sends |shut,0> partly to |open,1>,
                                so it doesn't keep shut shut, and this isn't
                                the book's point.

    Section 1 of ch00_free_breaker_odds.v shows a world of plain
    possibilities can't do the same: with two possible wholes before, the
    outside keeps at least two possibilities when the point ends certain.
    Every result is printed with its assumptions at the end. *)

From Coq Require Import ZArith Lia.
Open Scope Z_scope.

Inductive pt : Type := po | pc.   (* the point: open, shut *)
Inductive ot : Type := oz | ou.   (* the outside: 0, 1 *)

Definition vec := pt -> ot -> Z.

(** W (p, e) (p', e'): the amplitude for (p', e') going to (p, e), times
    sqrt 2.  It is "if the point is shut, flip the outside", then turn the
    point by an eighth of a circle. *)
Definition W (p : pt) (e : ot) (p' : pt) (e' : ot) : Z :=
  match p', e' with
  | po, oz => match p, e with po, oz => 1 | pc, oz => 1 | _, _ => 0 end
  | po, ou => match p, e with po, ou => 1 | pc, ou => 1 | _, _ => 0 end
  | pc, oz => match p, e with po, ou => -1 | pc, ou => 1 | _, _ => 0 end
  | pc, ou => match p, e with po, oz => -1 | pc, oz => 1 | _, _ => 0 end
  end.

Definition apply (M : pt -> ot -> pt -> ot -> Z) (v : vec) : vec :=
  fun p e => M p e po oz * v po oz + M p e po ou * v po ou +
             M p e pc oz * v pc oz + M p e pc ou * v pc ou.

Definition col_dot (p1 : pt) (e1 : ot) (p2 : pt) (e2 : ot) : Z :=
  W po oz p1 e1 * W po oz p2 e2 + W po ou p1 e1 * W po ou p2 e2 +
  W pc oz p1 e1 * W pc oz p2 e2 + W pc ou p1 e1 * W pc ou p2 e2.

Definition same_basis (p1 : pt) (e1 : ot) (p2 : pt) (e2 : ot) : Z :=
  match p1, p2, e1, e2 with
  | po, po, oz, oz => 1 | po, po, ou, ou => 1 | pc, pc, oz, oz => 1 | pc, pc, ou, ou => 1
  | _, _, _, _ => 0
  end.

(** W / sqrt 2 is a rotation: its columns have squared length 2 / 2 = 1
    and are at right angles. *)
Theorem W_over_root_two_is_a_rotation :
  forall p1 e1 p2 e2, col_dot p1 e1 p2 e2 = 2 * same_basis p1 e1 p2 e2.
Proof. intros [] [] [] []; reflexivity. Qed.

(** The linked start, times sqrt 2. *)
Definition linked : vec :=
  fun p e => match p, e with po, oz => 1 | pc, ou => 1 | _, _ => 0 end.

Definition length2 (v : vec) : Z :=
  v po oz * v po oz + v po ou * v po ou + v pc oz * v pc oz + v pc ou * v pc ou.

(** A part's own state when the other part is not looked at. *)
Definition point_alone (v : vec) (p p' : pt) : Z := v p oz * v p' oz + v p ou * v p' ou.
Definition outside_alone (v : vec) (e e' : ot) : Z := v po e * v po e' + v pc e * v pc e'.

(** Before (squared length 2): each part alone is 2 times one half of the
    identity, a fair coin.  After one turn (the new vector is
    W v = 2 |shut,0>, squared length 4): each part alone is 4 times a
    single definite state, certain. *)
Theorem the_link_pays_for_both :
  length2 linked = 2 /\
  point_alone linked po po = 1 /\ point_alone linked pc pc = 1 /\
  point_alone linked po pc = 0 /\ point_alone linked pc po = 0 /\
  outside_alone linked oz oz = 1 /\ outside_alone linked ou ou = 1 /\
  outside_alone linked oz ou = 0 /\ outside_alone linked ou oz = 0 /\
  (forall p e, apply W linked p e = match p, e with pc, oz => 2 | _, _ => 0 end) /\
  length2 (apply W linked) = 4 /\
  point_alone (apply W linked) pc pc = 4 /\ point_alone (apply W linked) po po = 0 /\
  point_alone (apply W linked) po pc = 0 /\ point_alone (apply W linked) pc po = 0 /\
  outside_alone (apply W linked) oz oz = 4 /\ outside_alone (apply W linked) ou ou = 0 /\
  outside_alone (apply W linked) oz ou = 0 /\ outside_alone (apply W linked) ou oz = 0.
Proof.
  repeat split; try reflexivity. intros [] []; reflexivity.
Qed.

(** * The rotation doesn't keep shut shut

    It sends |shut,0> partly to |open,1>: amplitude -1 (over sqrt 2). *)

Theorem rotation_reopens :
  W po ou pc oz = (-1)%Z.
Proof. reflexivity. Qed.

(** * Every result, checked *)
Print Assumptions W_over_root_two_is_a_rotation.
Print Assumptions the_link_pays_for_both.
Print Assumptions rotation_reopens.
