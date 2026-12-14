(* Describe the comparison independently of the encoding of a list of highs.
   A report at floor i and height u is allowed to weaken both coordinates. *)
From Coq Require Import List Arith Lia Bool.
Require Import Weave Hills Match Finish.
Import ListNotations.
Set Implicit Arguments.

Record card := Card { count:load; ask:nat -> nat -> Prop }.
Definition describe p xs := Card p (high xs).

Definition joint x y k t :=
 ask x k t \/ ask y k t \/
 exists i u j v, ask x i u /\ ask y j v /\
                 k<=i+j /\ t<=u+j /\ t<=i+v.

Lemma joint_bill p q xs ys k t :
 joint (describe p xs) (describe q ys) k t <-> bill xs ys k t.
Proof.
 unfold joint,describe; simpl. split.
 - intros [(u&P&L)|[(v&Q&R)|(i&u&j&v&(a&P&H)&(b&Q&G)&K&D&E)]].
   + eapply aloneL;[exact P|lia|lia].
   + eapply aloneR;[exact Q|lia|lia].
   + eapply joined;[exact P|exact Q|lia|lia|lia].
 - intros B. destruct B as [i u k t P K U|j v k t Q K V|i u j v k t P Q K U V].
   + left. eapply loosen;[exists u;split;[exact P|reflexivity]|lia|lia].
   + right;left. eapply loosen;[exists v;split;[exact Q|reflexivity]|lia|lia].
   + right;right. exists i,u,j,v. split;[exists u;auto|]. split;[exists v;auto|auto].
Qed.

Definition join keep x y :=
 let a:=after keep (count x) (count y) in
 Card a (fun k t=> k<=held a /\ (t<=top (count x) (count y) \/ joint x y k t)).

Theorem at_parent p q xs ys :
 exists z, walk (0::xs) (0::ys) z /\ forall keep tail,
 lifts (top p q) (held (after keep p q)) tail ->
 forall k t, ask (join keep (describe p (0::xs)) (describe q (0::ys))) k t <->
             high (z++top p q::tail) k t.
Proof.
 destruct (parent xs ys) as (z&W&H). exists z;split;auto.
 intros keep tail L k t. rewrite (H _ _ _ L).
 cbn [join count ask]. rewrite joint_bill. reflexivity.
Qed.
Print Assumptions at_parent.

Definition valid_card x := valid (count x).
Definition cheaper x y := smaller (count x) (count y) /\
                          forall k t, ask x k t -> ask y k t.
Definition fits limit x := forall t, ask x 0 t -> t<=limit.

Lemma same x : cheaper x x.
Proof. unfold cheaper, smaller;intuition. Qed.
Lemma through x y z : cheaper x y -> cheaper y z -> cheaper x z.
Proof.
 unfold cheaper, smaller. intros ((A&B&C)&D) ((F&G&H)&K).
 split;[intuition lia|auto].
Qed.

Lemma joint_less x y a b k t :
 cheaper x a -> cheaper y b -> joint x y k t -> joint a b k t.
Proof.
 intros [_ P] [_ Q] [X|[Y|(i&u&j&v&X&Y&N)]];unfold joint;auto.
 right;right. exists i,u,j,v;auto.
Qed.

Lemma join_less keep x y a b :
 valid_card x -> valid_card y -> valid_card a -> valid_card b ->
 cheaper x a -> cheaper y b -> cheaper (join keep x y) (join keep a b).
Proof.
 intros X Y A B P Q.
 destruct (replace_counts keep X Y A B (proj1 P) (proj1 Q)) as [T M].
 split;[exact M|].
 cbn [join count ask]. intros k t [K [L|R]];split;try lia.
 - destruct M as [_ [J _]];lia.
 - destruct M as [_ [J _]];lia.
 - right;eapply joint_less;eauto.
Qed.

Lemma child_fits k s x y : fits s (join k x y) -> fits s x /\ fits s y.
Proof.
 intros B. split;intros t H;apply B;cbn [join count ask];split;[lia| |lia|];
 right;unfold joint;auto.
Qed.

(* A comparison may miss a saving. It must never discard a row without
   another row of the same class that works at least as well. *)
Section Frontier.
Variable prefer:card -> card -> bool.
Definition safe := forall p q, prefer p q=true -> cheaper p q.

Definition put p table :=
 if existsb (fun q=>prefer q p) table then table
 else p::filter (fun q=>negb (prefer p q)) table.

Fixpoint prune table :=
 match table with
 | []=>[]
 | p::tail=>put p (prune tail)
 end.

Definition covers small big :=
 incl small big /\ forall b,In b big -> exists a, In a small /\ cheaper a b.

Lemma insert p xs : safe -> covers (put p xs) (p::xs).
Proof.
 intros H;unfold put. destruct (existsb (fun q=>prefer q p) xs) eqn:E.
 - split;[intros q Q;now right|].
   intros q [<-|Q].
   + apply existsb_exists in E as (a&A&B). exists a;auto.
   + exists q;auto using same.
 - split.
   + intros q [<-|Q];[now left|]. apply filter_In in Q. now right;apply Q.
   + intros q [<-|Q];[exists p;split;[now left|apply same]|].
     destruct (prefer p q) eqn:F.
     * exists p;split;[now left|auto].
     * exists q;split;[right;apply filter_In;rewrite F;auto|apply same].
Qed.

Theorem frontier xs : safe -> covers (prune xs) xs.
Proof.
 intros H. induction xs as [|p xs [A B]].
 - split;[apply incl_refl|contradiction].
 - destruct (insert p (prune xs) H) as [C D]. simpl prune. split.
   + intros q Q. destruct (C q Q) as [E|E];[now left|right;auto].
   + intros q [<-|Q];[apply D;now left|]. destruct (B q Q) as (a&I&U).
     destruct (D a (in_cons _ _ _ I)) as (b&J&V).
     exists b;split;[auto|eapply through;eauto].
Qed.
End Frontier.
Print Assumptions frontier.

Definition pairs xs :=
 flat_map (fun x=>flat_map (fun y=>[join false x y;join true x y]) xs) xs.
Lemma in_pairs p xs : In p (pairs xs) <->
 exists x y k, In x xs /\ In y xs /\ p=join k x y.
Proof.
 split.
 - intros H. unfold pairs in H. apply in_flat_map in H as (x&X&Y).
   apply in_flat_map in Y as (y&Y&[E|[E|E]]).
   + exists x,y,false;auto.
   + exists x,y,true;auto.
   + contradiction.
 - intros (x&y&k&X&Y&->). apply in_flat_map. exists x;split;auto.
   apply in_flat_map. exists y;split;auto. destruct k;simpl;auto.
Qed.

Definition leaves := [describe (Load 1 0) [0;1];describe (Load 1 1) [0;1]].
Fixpoint all_rows h :=
 match h with 0=>leaves | S m=>pairs (all_rows m) end.
Lemma valid_rows h p : In p (all_rows h) -> valid_card p.
Proof.
 revert p;induction h;intros p P.
 - destruct P as [<-|[<-|[]]];unfold valid_card,valid;simpl;lia.
 - apply in_pairs in P as (x&y&k&X&Y&->).
   exact (proj1 (counts k (IHh x X) (IHh y Y))).
Qed.

Section Bound.
Variable limit:nat.
Variables test:card->bool.
Variable prefer:card->card->bool.
Definition trimmed xs := prune prefer (filter test xs).
Fixpoint rows h := match h with
 | 0=>trimmed leaves | S m=>trimmed (pairs (rows m)) end.

Definition screens := forall p, fits limit p -> test p=true.

Lemma substitute_fit p q : cheaper p q -> fits limit q -> fits limit p.
Proof. intros [_ H] F t T;apply F;auto. Qed.

Theorem replacement h : safe prefer -> screens ->
 incl (rows h) (all_rows h) /\
 forall p, In p (all_rows h) -> fits limit p ->
   exists q,In q (rows h) /\ cheaper q p.
Proof.
 intros H K. induction h as [|h [D E]].
 - exact (conj
      (fun p Q=>proj1 (proj1 (filter_In test p leaves)
        (proj1 (frontier (filter test leaves) H) p Q)))
      (fun p I F=>proj2 (frontier (filter test leaves) H) p
        (proj2 (filter_In test p leaves) (conj I (K p F))))).
 - destruct (frontier (filter test (pairs (rows h))) H) as [A B].
   split.
   + intros p P. apply A in P;apply filter_In in P as [P _].
     apply in_pairs in P as (x&y&k&X&Y&->). apply in_pairs.
     exists x,y,k;auto.
   + intros p P F. apply in_pairs in P as (x&y&k&X&Y&->).
     destruct (child_fits F) as [U V].
     destruct (E x X U) as (a&I&R). destruct (E y Y V) as (b&J&S).
     pose proof (join_less k (@valid_rows h _ (D a I)) (@valid_rows h _ (D b J))
                             (@valid_rows h _ X) (@valid_rows h _ Y) R S) as C.
     assert (L:In (join k a b) (filter test (pairs (rows h)))).
     { apply filter_In;split.
       - apply in_pairs. exists a,b,k;auto.
       - apply K. eapply substitute_fit;eauto. }
     destruct (B _ L) as (d&G&W). exists d;split;[exact G|eapply through;eauto].
Qed.

(* Freeze both child roots. For the clean test one place is unavailable
   during their build. For a visit it must be free only at placement. *)
Definition accepts spare s x y :=
 stays (count x) /\ stays (count y) /\ top (count x) (count y)<=s /\
 forall t, joint x y 0 t -> t+spare<=s.
Definition possible spare s xs :=
 exists x y, In x xs /\ In y xs /\ accepts spare s x y.

Theorem same_tests h spare s :
 safe prefer -> screens -> s<=limit ->
 (possible spare s (rows h) <-> possible spare s (all_rows h)).
Proof.
 intros H K L. destruct (replacement h H K) as [D E].
 split;intros (x&y&X&Y&A).
 - exists x,y;auto.
 - destruct A as (R&S&T&U).
   assert (J:fits limit x /\ fits limit y).
   { split;intros t B;assert (G:joint x y 0 t) by (unfold joint;auto);
     specialize (U _ G);lia. }
   destruct (E x X (proj1 J)) as (a&I&P).
   destruct (E y Y (proj2 J)) as (b&F&Q).
   exists a,b;split;[assumption|]. split;[assumption|].
   destruct (proj1 P) as [C [M _]]. destruct (proj1 Q) as [G [N _]].
   unfold accepts; split;[now apply C|]. split;[now apply G|].
   split;[unfold top in *;lia|]. intros t B. apply U. eapply joint_less;eauto.
Qed.
End Bound.
Print Assumptions replacement.
Print Assumptions same_tests.
