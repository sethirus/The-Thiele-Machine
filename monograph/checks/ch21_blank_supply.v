(* SCOPE NOTE: standalone proof scope. The blank count and output comparison use an explicit list of matrix blocks and a schedule of operations on those blocks. *)
From Coq Require Import Reals List Lra Lia Bool.
Import ListNotations.
Local Open Scope R_scope.
Module BlankSupply.
(** Entries are indexed by active row, active column, and real/imaginary
    component. Each operation may use a different finite active basis.
    Unused indices may be padded with zero. *)
Definition key := (nat * nat * bool)%type.
Definition block := key -> R.
Definition zero : block := fun _=>0.
Definition plus (A B:block) : block := fun k=>A k+B k.
Fixpoint reduced (blocks:list block) : block :=
 match blocks with []=>zero | A::xs=>plus A (reduced xs) end.
Definition equiv (A B:block) := forall k,A k=B k.
Definition operator := key -> list (R*key).
Fixpoint entry terms (A:block) := match terms with
 | []=>0 | (w,k)::xs=>w*A k+entry xs A end.
Definition apply_local (L:operator) (A:block):block := fun k=>entry (L k) A.
Lemma entry_zero terms : entry terms zero=0.
Proof. induction terms as [|[w k] xs IH];simpl;[auto|rewrite IH;unfold zero;ring]. Qed.
Lemma entry_plus terms A B : entry terms (plus A B)=entry terms A+entry terms B.
Proof. induction terms as [|[w k] xs IH];simpl;[ring|rewrite IH;unfold plus;ring]. Qed.
Lemma entry_equiv terms A B : equiv A B -> entry terms A=entry terms B.
Proof. intro E;induction terms as [|[w k] xs IH];simpl;auto;rewrite E,IH;auto. Qed.

(** Tensor a bit in |0><0|. In coordinates of the selected bit, a swap
    with a fresh blank interchanges the two bit indices on both sides. *)
Definition with_blank (A:bool->bool->R) oldrow oldcol newrow newcol :=
 if (newrow || newcol)%bool then 0 else A oldrow oldcol.
Definition swapped A live_row live_col retired_row retired_col :=
 with_blank A retired_row retired_col live_row live_col.
Lemma trace_of_swap A r c :
 swapped A r c false false + swapped A r c true true =
 if (r || c)%bool then 0 else A false false+A true true.
Proof. unfold swapped,with_blank;destruct r,c;cbn;ring. Qed.
Definition dephase (p:R) (r c:bool) := if Bool.eqb r c then 1 else 1-2*p.
Lemma hidden_diagonal p r : dephase p r r=1.
Proof. destruct r;reflexivity. Qed.
Lemma blank_fixed p A i j r c : dephase p r c * with_blank A i j r c =
 with_blank A i j r c.
Proof. unfold dephase,with_blank;destruct r,c;cbn;ring. Qed.

(** A reset exposes a chosen live bit. bit_at reads it at either matrix
    index and replace_at installs the old diagonal value in that index.
    Off-diagonal blocks of a retired bit never enter a partial trace. *)
Record location := { bit_at:nat->bool; replace_at:nat->bool->nat }.
Definition slice (q:location) (r:bool) (A:block) :block :=
 fun k=>let '(i,j,b) := k in
 if (bit_at q i || bit_at q j)%bool then 0
 else A (replace_at q i r,replace_at q j r,b).
Definition reset q A:=plus (slice q false A) (slice q true A).
Lemma swap_slice q A i j lane r :
 swapped (fun u v=>A (replace_at q i u,replace_at q j v,lane))
 (bit_at q i) (bit_at q j) r r=slice q r A (i,j,lane).
Proof. reflexivity. Qed.
Definition position k := {| bit_at := fun i=>Nat.testbit i k;
 replace_at := fun i b=>if b then Nat.setbit i k else Nat.clearbit i k |}.
Inductive event := Local (L:operator) | Fresh (read:nat->bool) (drop:nat->nat) | Reset (q:location).
(** Fresh is the local isometry which tensors with the blank. It has
    one coefficient 1 on the zero/zero block and none elsewhere. *)
Definition new_bit (read:nat->bool) (drop:nat->nat) :operator :=
 fun k=>let '(i,j,b):=k in if (read i || read j)%bool then []
 else [(1,(drop i,drop j,b))].
Lemma fresh_entry read drop A i j lane :
 apply_local (new_bit read drop) A (i,j,lane) =
 if (read i || read j)%bool then 0 else A (drop i,drop j,lane).
Proof. unfold apply_local,new_bit;destruct (read i || read j)%bool;simpl;ring. Qed.
Definition physical e A := match e with
 | Local L=>apply_local L A | Fresh read drop=>apply_local (new_bit read drop) A | Reset q=>reset q A end.
Definition expanded e (xs:list block) := match e with
 | Local L=>map (apply_local L) xs | Fresh read drop=>map (apply_local (new_bit read drop)) xs
 | Reset q=>flat_map (fun A=>[slice q false A;slice q true A]) xs end.
Lemma local_reduced L xs :
 equiv (reduced (map (apply_local L) xs)) (apply_local L (reduced xs)).
Proof.
 induction xs as [|A xs IH];intro k;cbn [map reduced].
 - unfold zero,apply_local;rewrite entry_zero;auto.
 - unfold plus at 1;rewrite IH;unfold apply_local;rewrite entry_plus;ring.
Qed.
Lemma reset_reduced q xs :
 equiv (reduced (expanded (Reset q) xs)) (reset q (reduced xs)).
Proof.
 induction xs as [|A xs IH];intros [[i j] lane];cbn [expanded flat_map app reduced].
 - unfold reset,plus,slice,zero;destruct (bit_at q i || bit_at q j)%bool;ring.
 - change (slice q false A (i,j,lane)+(slice q true A (i,j,lane)+
       reduced (expanded (Reset q) xs) (i,j,lane))=reset q (plus A (reduced xs)) (i,j,lane)).
   rewrite IH;unfold reset,plus,slice;destruct (bit_at q i || bit_at q j)%bool;ring.
Qed.
Lemma one_event e xs A : equiv (reduced xs) A ->
 equiv (reduced (expanded e xs)) (physical e A).
Proof.
 intros same;destruct e as [L|read drop|q];intros [[i j] lane].
 - cbn [expanded physical];rewrite local_reduced;apply entry_equiv,same.
 - cbn [expanded physical];rewrite local_reduced;apply entry_equiv,same.
 - rewrite reset_reduced;unfold physical,reset,plus,slice;
   destruct (bit_at q i || bit_at q j)%bool;auto;rewrite !same;auto.
Qed.
Theorem same_output schedule xs A : equiv (reduced xs) A ->
 equiv (reduced (fold_left (fun blocks e=>expanded e blocks) schedule xs))
       (fold_left (fun live e=>physical e live) schedule A).
Proof. revert xs A;induction schedule;intros;cbn;auto;apply IHschedule,one_event;auto. Qed.
Fixpoint blanks schedule : nat := match schedule with
 | []=>O | Local _::xs=>blanks xs | _::xs=>S(blanks xs) end.
Lemma blanks_append a b : blanks (a++b)=(blanks a+blanks b)%nat.
Proof. induction a as [|e xs IH];cbn;auto;destruct e;cbn;rewrite IH;auto. Qed.
Inductive supplied : nat -> list event -> nat -> Prop :=
| done n : supplied n [] n
| local_step n L xs left : supplied n xs left -> supplied n (Local L::xs) left
| hand_step n read drop xs left : supplied n xs left ->
   supplied (S n) (Fresh read drop::xs) left
| reset_step n q xs left : supplied n xs left ->
   supplied (S n) (Reset q::xs) left.
Theorem exact_supply schedule leftover :
 supplied (blanks schedule+leftover)%nat schedule leftover.
Proof. induction schedule as [|e xs IH];cbn;[constructor|destruct e;cbn;constructor;auto]. Qed.
Theorem output_with_blanks schedule A :
 supplied (blanks schedule) schedule O /\
 equiv (reduced (fold_left (fun blocks e=>expanded e blocks) schedule [A]))
       (fold_left (fun live e=>physical e live) schedule A).
Proof.
 split;[replace (blanks schedule) with (blanks schedule+0)%nat at 1 by lia;apply exact_supply|].
 apply same_output;intro k;change (A k+0=A k);ring.
Qed.
Theorem rate a n T gain q2 E initial :
 0<q2 -> gain * INR T * E <= q2*(INR n+INR a+1-initial) ->
 gain * INR T * E /q2 -(INR n+1-initial)<=INR a.
Proof. intros pos budget;apply Rmult_le_reg_r with q2;[lra|].
 replace ((gain*INR T*E/q2-(INR n+1-initial))*q2) with
 (gain*INR T*E-(INR n+1-initial)*q2) by (field;lra);nra.
Qed.
End BlankSupply.
Print Assumptions BlankSupply.output_with_blanks.
Print Assumptions BlankSupply.rate.
