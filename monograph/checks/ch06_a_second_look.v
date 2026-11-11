(* SCOPE NOTE: standalone proof scope.  A short check written beside the book: it
   restates chapter six's two-bit looking machine on the Coq standard library alone
   and does not import the foundation chain. *)
(** A second look hands the page back.

    Chapter six's machine has a hidden bit and a display.  MEASURE writes the
    hidden bit onto the display by exclusive or, so a display that was blank
    before the first MEASURE can be put back to blank by a second MEASURE:
    looking twice is doing nothing, and the page the first look used up is
    handed back.  WIPE sets the display to blank whatever it held. *)
Require Import Bool.

Definition DState : Type := (bool * bool)%type.

Inductive DemonInstr : Type := Measure | Wipe.

Definition dstep (s : DState) (i : DemonInstr) : DState :=
  let (x, d) := s in
  match i with
  | Measure => (x, xorb d x)
  | Wipe => (x, false)
  end.

(** MEASURE twice is the identity on every state. *)
Theorem a_second_look_hands_the_page_back : forall s : DState,
  dstep (dstep s Measure) Measure = s.
Proof. intros [x d]. simpl. destruct x, d; reflexivity. Qed.

(** From a blank display, one MEASURE shows the hidden bit and a second one
    blanks the display again. *)
Theorem one_look_shows_a_second_blanks : forall x : bool,
  dstep (x, false) Measure = (x, x) /\ dstep (dstep (x, false) Measure) Measure = (x, false).
Proof. intro x. destruct x; split; reflexivity. Qed.
