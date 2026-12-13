(* Run, pass, record and clear are different operations. *)
From Coq Require Import List Bool Lia.
Require Import ch00_the_point.
Import ListNotations.

Module CheckAndKeep.
Definition row := list nat.
Inductive button := Write (v : row) | Raise.
Definition press (s : row * bool) (i : button) :=
  match i with Write v => (v,snd s) | Raise => (fst s,true) end.
Definition desk := mk_axsys bool two_pre (row * bool) button press
  (fun i => match i with Write _ => 0 | Raise => 1 end) snd.
Definition fresh (s : row * bool) := snd s = false.

Theorem bare_member : ax_thiele desk fresh.
Proof.
  repeat split.
  - intros [v b] [w|] change.
    + exfalso. apply change. destruct b; reflexivity.
    + simpl. lia.
  - intros [v []] [w|]; reflexivity.
  - exists ([],false), [Raise]. split; [reflexivity|]. discriminate.
Qed.

(* No claim, even one that happens to hold, got tested earlier on this run. *)
Theorem unexamined (v : row) (tested : button -> Prop) :
  fresh (v,false) /\ ax_run (X:=desk) [Raise] (v,false) = (v,true) /\
  ax_total (X:=desk) [Raise] = 1 /\
  ~ exists before after, [Raise] = before ++ Raise :: after /\ Exists tested before.
Proof.
  repeat split. intros [[|a l] [after [E H]]].
  - inversion H.
  - destruct l; discriminate.
Qed.

Definition first_pair (v : row) :=
  match v with a :: b :: _ => Nat.leb a b | _ => true end.
Fixpoint in_order (v : row) : bool :=
  match v with _ :: rest => first_pair v && in_order rest | [] => true end.

Definition checked (test : row -> bool) (s : row * bool) :=
  if test (fst s) then press s Raise else s.

Theorem same_record_opposite_truth :
  let v := [1;4;3] in
  first_pair v = true /\ in_order v = false /\
  checked first_pair (v,false) = (v,true) /\
  checked first_pair (v,true) = (v,true) /\
  in_order [1;3;4] = true /\
  checked in_order ([1;3;4],false) = ([1;3;4],true) /\
  checked in_order ([1;3;4],true) = ([1;3;4],true).
Proof. repeat split. Qed.

(* A square can be turned over either way. The choices stay available. *)
Fixpoint turn (choices slip : list bool) : list bool :=
  match choices,slip with
  | c::cs,b::bs => xorb c b :: turn cs bs
  | _,_ => slip
  end.

Theorem reversible choices slip : turn choices (turn choices slip) = slip.
Proof.
  revert slip. induction choices as [|c cs IH]; intros [|b bs]; try reflexivity.
  destruct c,b; simpl; now rewrite IH.
Qed.
Theorem fresh_copy choices :
  turn choices (repeat false (length choices)) = choices.
Proof.
  induction choices as [|[] cs IH]; simpl; congruence.
Qed.
Theorem recorder_injective a b x y :
  (a,turn a x) = (b,turn b y) -> (a,x) = (b,y).
Proof.
  intros H. inversion H; subst.
  rewrite <- (reversible b x), <- (reversible b y). congruence.
Qed.
End CheckAndKeep.
Print Assumptions CheckAndKeep.bare_member.
Print Assumptions CheckAndKeep.unexamined.
Print Assumptions CheckAndKeep.same_record_opposite_truth.
Print Assumptions CheckAndKeep.reversible.
Print Assumptions CheckAndKeep.fresh_copy.
Print Assumptions CheckAndKeep.recorder_injective.
