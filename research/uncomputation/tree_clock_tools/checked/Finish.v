(* Old reports survive adding the root and any run of lifts exactly
   through the new final floor. A high on the run of lifts is already
   witnessed by its first load. *)
From Coq Require Import List Arith Lia.
Require Import Weave Hills Match.
Import ListNotations.
Set Implicit Arguments.

Lemma split_high a xs k t :
 high (a::xs) k t <-> high xs k t \/ (t<=a /\ low k (a::xs)).
Proof.
 split.
 - intros (u&P&Q). destruct (lower_peak P) as [U|[-> V]];[left;exists u;auto|auto].
 - intros [H|[A B]];[now apply later|].
   eapply loosen;[apply start;exact B|lia|lia].
Qed.

Lemma join_high x y k t :
 high (x++y) k t <-> high y k t \/ (high x k t /\ low k y).
Proof.
 induction x as [|a x IH].
 - simpl. split;auto. intros [H|[(v&P&U) _]];[auto|destruct (member P)].
 - change ((a::x)++y) with (a::(x++y)).
   rewrite split_high,IH,(split_high a x).
   assert (E:low k (a::(x++y)) <-> low k (a::x) /\ low k y).
   { change (a::(x++y)) with ((a::x)++y). unfold low. setoid_rewrite in_app_iff. firstorder. }
   rewrite E;tauto.
Qed.

Definition lifts top remaining tail :=
   last (top::tail) top=remaining /\ low remaining (top::tail) /\
   ceiling top (top::tail).

Lemma last_here (a:nat) l d : In (last (a::l) d) (a::l).
Proof.
 revert a. induction l as [|b l IH];intro a;[now left|right;apply IH].
Qed.

Lemma last_app (x y:list nat) d : y<>[] -> last (x++y) d=last y d.
Proof.
 intro H;induction x as [|a x IH];auto.
 destruct x as [|b x];[destruct y;[contradiction|reflexivity]|exact IH].
Qed.

Theorem finish_high x top remaining tail k t :
 lifts top remaining tail ->
 (high (x++top::tail) k t <-> k<=remaining /\ (t<=top \/ high x k t)).
Proof.
 intros [E [L C]]. rewrite join_high.
 assert (A:In remaining (top::tail)) by (rewrite <-E;apply last_here).
 assert (B: low k (top::tail) <-> k<=remaining).
 { unfold low in *. split;[auto|intros P u U; specialize (L u U);lia]. }
 rewrite B. split.
 - intros [(u&P&D)|[P H]];[|auto]. split.
   + destruct P as (p&z&J&M&K).
     assert (Z:z<>[]) by (intro G;subst;contradiction).
     rewrite J in E. rewrite last_app in E by exact Z.
     destruct z as [|a z];[contradiction|]. rewrite <-E;apply K,last_here.
   + left;specialize (C u (member P));lia.
 - intros [K [T|H]];[left;apply split_high;right;split;[assumption|now apply B]|auto].
Qed.
Print Assumptions finish_high.

Theorem parent xs ys :
 exists z, walk (0::xs) (0::ys) z /\
 forall top remaining tail, lifts top remaining tail ->
 forall k t, high (z++top::tail) k t <->
 k<=remaining /\ (t<=top \/ bill (0::xs) (0::ys) k t).
Proof.
 destruct (one_walk xs ys) as (z&W&E). exists z;split;auto.
 intros top remaining tail F k t. rewrite (finish_high z k t F), E. reflexivity.
Qed.
Print Assumptions parent.

Theorem parent_mono xs ys x' y' :
 below (0::xs) x' -> below (0::ys) y' ->
 exists z, walk (0::xs) (0::ys) z /\
 forall w top remaining tail top' remaining' tail',
 walk x' y' w -> lifts top remaining tail -> lifts top' remaining' tail' ->
 top<=top' -> remaining<=remaining' ->
 below (z++top::tail) (w++top'::tail').
Proof.
 intros X Y. destruct (parent xs ys) as (z&W&E). exists z;split;auto.
 intros w a b c d e f U L M A B i u P.
 assert (H:high (z++a::c) i u) by (exists u;auto).
 apply (E _ _ _ L) in H as [K [T|R]]; rewrite (finish_high w i u M);split;try lia.
 right. eapply due;[exact U|]. eapply bill_mono;eauto.
Qed.
Print Assumptions parent_mono.

(* The two classes cannot be substituted for each other. Within either
   class compare both what stays and what is waiting to be lifted. *)
Record load := Load { held:nat; kept:nat }.
Definition valid p := kept p<=held p.
Definition stays p := held p=kept p.
Definition smaller p q :=
 (stays p <-> stays q) /\ held p<=held q /\ kept p<=kept q.
Definition top p q := S (held p+held q).
Definition after (keep:bool) p q :=
 let k:=kept p+kept q in
 if keep then Load (S k) (S k) else Load (top p q) k.

Theorem counts keep p q :
 valid p -> valid q ->
 valid (after keep p q) /\
 (stays (after keep p q) <-> keep=true) /\
 held (after keep p q)<=top p q /\
 (keep=true -> top p q-held (after keep p q) =
      (held p-kept p)+(held q-kept q)).
Proof.
 destruct keep;unfold valid, stays, after, top; simpl;intuition lia.
Qed.

Theorem replace_counts keep p q p' q' :
 valid p -> valid q -> valid p' -> valid q' ->
 smaller p p' -> smaller q q' ->
 top p q<=top p' q' /\ smaller (after keep p q) (after keep p' q').
Proof.
 destruct keep;unfold valid,smaller,stays,after,top;simpl;intuition lia.
Qed.
Print Assumptions counts.
Print Assumptions replace_counts.
