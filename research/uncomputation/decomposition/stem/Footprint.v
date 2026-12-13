(** The return obstruction in the long table. The top nine squares are
    numbered 39 through 47 counting from the bottom. *)
From Coq Require Import List Arith Bool Lia.
Require Import ch22_toll Two.
Import ListNotations TriangleFive.

Fixpoint shed k i room (high:bool) src dst :=
 if high || (i <? 9) then
 match k with
 | 0 => negb (reads i [] src) || reads i [] dst
 | S n => match src with
   | Leaf false => true
   | _ =>
    let down b r := shed n (S i) r (high || (b && (i <? 9)))
       (follow i b src) (follow i (if i <? 47 then false else b) dst) in
    down false room && match room with 0 => true | S m => down true m end
   end
 end else true.

Fixpoint clear i xs := match xs with
| [] => []
| b::ys => (if i <? 47 then false else b)::clear (S i) ys
end.

Fixpoint top i (xs:list bool) :=
 match xs with [] => false | b::ys => (b && (i <? 9)) || top (S i) ys end.

Lemma later xs i : 9<=i -> top i xs=false.
Proof.
 revert i;induction xs as [|b xs I];intros i E;auto.
 cbn [top]. rewrite (proj2 (Nat.ltb_ge i 9) E),andb_false_r;apply I;lia.
Qed.

Lemma shed_ok xs :
 forall i room high src dst, shed (length xs) i room high src dst=true ->
 high || top i xs=true -> occupied xs<=room ->
 reads i xs src=true -> reads i (clear i xs) dst=true.
Proof.
 induction xs as [|b xs IH];intros i room high src dst test hit free R.
 - cbn [top] in hit. rewrite orb_false_r in hit;subst high.
   cbn [length shed] in test. rewrite R in test;exact test.
 - assert (use: high || (i <? 9)=true).
   { destruct (i <? 9) eqn:E;[apply orb_true_r|].
     apply Nat.ltb_ge in E. rewrite later in hit by exact E. exact hit. }
   cbn [length shed] in test. rewrite use in test;cbn [top] in hit.
   assert (hit':high || (b && (i <? 9)) || top (S i) xs=true)
      by (rewrite <-orb_assoc;exact hit).
   destruct src as [[]|j l r];try (rewrite reads_leaf in R;discriminate).
   all: apply andb_true_iff in test as [low hi];destruct b;
        cbn [clear reads occupied length] in *.
   all: try (destruct room as [|room];[lia|];eapply IH;[exact hi|exact hit'|lia|exact R]).
   all: eapply IH;[exact low|exact hit'|exact free|exact R].
Qed.

Lemma foot_test : shed 62 0 7 false two2 two0=true.
Proof. vm_compute. reflexivity. Qed.
