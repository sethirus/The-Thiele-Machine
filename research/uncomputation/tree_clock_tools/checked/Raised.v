(* The extra price can distinguish two real boards with the SAME
   card number. It need only respect actual tree symmetries. *)
From Coq Require Import List Arith Lia Bool PArith.
Require Import ch22_tree_floors TreeView Fold Weave Supply Offers Drawer VisitCards
 Distances BoardSwap VisitPairs VisitCut VisitBranch CheckedPrices.
Import ListNotations.
Module BoardPrice.
Section Route.
Variables h s n:nat.
Variable g:graph.
Variable code:picture->nat.
Variable present:picture->Prop.
Variable rank:picture->nat.
Record projection : Prop := {
 initial : forall i,present (view h i empty);
 size : forall x,present x -> code x<n /\ weight g (code x)=load x;
 step : forall x y,present x -> tick x y -> load y<=s ->
   present y /\ In (code y) (next g (code x));
 closed : forall x y,present x -> alike x y -> present y
}.
Variable proj:projection.
Variables (base:nat->nat->nat) (raise:nat->picture->nat).
Definition value k x := Nat.max (base k (code x)) (raise k x).
Definition stable k := forall x y, alike x y -> value k x=value k y.

Fixpoint sparse stock (cs:cuts) : Prop :=
 let k:=length cs in
 stable k /\
 (forall x,0<raise k x -> exists y,alike x y /\ raise k x=raise k y /\
     forall w,tick y w -> load w<=stock -> raise k y<=S (value k w)) /\
 match cs with
 | [] => True
 | (i,t)::rest => (forall y,present y -> generated rank y -> load y<=i ->
        raise (length rest) y <= value k y) /\ sparse t rest
 end.

Lemma one_move stock cs x y :
 Distances.check (weight g) (next g) n base stock cs=true -> sparse stock cs ->
 stock<=s -> present x -> tick x y -> load x<=stock -> load y<=stock ->
 present y /\ value (length cs) y<=S (value (length cs) x).
Proof.
 intros C I H X T U V.
 destruct (step proj _ _ X T ltac:(lia)) as [Y E].
 destruct (size proj _ X) as [K _]. destruct (size proj _ Y) as [_ W].
 pose proof (Distances.advance _ _ _ _ _ _ _ _ C K E ltac:(lia)) as [_ A].
 assert (B: raise (length cs) y<=S (value (length cs) x)).
 { destruct cs;cbn [sparse] in I; destruct I as [J [M _]];
   eapply all_incoming;[exact J|exact M|exact T|exact U|exact J|exact M|exact T|exact U]. }
 unfold value in *;split;[assumption|lia].
Qed.

Lemma change stock i a rest x :
 Distances.check (weight g) (next g) n base stock ((i,a)::rest)=true ->
 sparse stock ((i,a)::rest) ->
 present x -> load x<=i ->
 value (length rest) x <= value (S (length rest)) x.
Proof.
 intros C [K [_ [D R]]] X L.
 assert (G:stable (length rest)) by (destruct rest;apply R).
 destruct (coverage rank x) as (y&Y&E).
 cbn [length] in K,D.
 rewrite (G _ _ E), (K _ _ E).
 pose proof (closed proj _ _ X E) as F.
 rewrite (loads _ _ E) in L. specialize (D y F Y L).
 destruct (size proj _ F) as [B W].
 cbn [Distances.check] in C. apply andb_true_iff in C as [C _].
 apply forallb_forall with (x:=code y) in C;[|apply in_seq;lia].
 apply andb_true_iff in C as [_ A].
 rewrite orb_true_iff,Nat.ltb_lt,Nat.leb_le in A.
 cbn [length] in A. unfold value in *;lia.
Qed.

Theorem route stock cs l x z t xs :
 Distances.check (weight g) (next g) n base stock cs=true -> sparse stock cs ->
 Supply.ordered l stock cs -> stock<=s -> present x ->
 VisitCut.trip s x z t xs -> stages stock cs xs ->
 present z /\ value 0 z<=t+value (length cs) x.
Proof.
 induction cs as [|[i a] rest IH] in stock,l,x,z,t,xs|-*;
    intros C I O K X T.
 - induction T as [x L|x y z t xs A L V D] in X|-*; intros [B _].
   + split;[exact X|cbn [length];lia].
   + destruct (front _ _ _ _ _ V) as [_ [tail E]].
     destruct (one_move _ _ _ _ C I K X A (B _ (or_introl eq_refl))
       (B (load y) ltac:(rewrite E;simpl;auto))) as [Y J].
     destruct (D Y ltac:(split;[intros u U;apply B;now right|auto])). split;auto;lia.
 - destruct O as [_ [_ [K' O]]].
   induction T as [x L|x y z t xs A L V D] in X|-*;
    intros [B (pre&b&tail&E&small&H)];destruct pre as [|p u].
   + inversion E;subst. pose proof (change _ _ _ _ _ C I X small) as Q.
     cbn [Distances.check] in C. apply andb_true_iff in C as [_ C].
     destruct (IH a i _ _ _ _ C (proj2 (proj2 (proj2 I))) O ltac:(lia) X
        (VisitCut.still s x L) H). cbn [length] in *;split;auto;lia.
   + inversion E. destruct u;discriminate.
   + inversion E;subst. pose proof (change _ _ _ _ _ C I X small) as Q.
     cbn [Distances.check] in C. apply andb_true_iff in C as [_ C].
     destruct (IH a i _ _ _ _ C (proj2 (proj2 (proj2 I))) O ltac:(lia) X
        (VisitCut.go _ _ _ _ _ _ A L V) H). cbn [length] in *;split;auto;lia.
   + destruct (front _ _ _ _ _ V) as [_ [tail2 R]].
     destruct (one_move _ _ _ _ C I K X A (B _ (or_introl eq_refl))
       (B (load y) ltac:(rewrite R;simpl;auto))) as [Y J].
     assert (next_stage:stages stock ((i,a)::rest) xs).
     { split;[intros v G;apply B;now right|].
       exists u,b,tail. inversion E;auto. }
     destruct (D Y next_stage). split;auto;lia.
Qed.

Definition checked (item:ticket) :=
 let cs:=limits (snd item) in
 (forall i,value (length cs) (view h i empty)=0) /\
 Distances.check (weight g) (next g) n base s cs=true /\
 sparse s cs /\
 forall z,present z -> generated rank z -> top z=true -> load z=length (snd item) ->
     fst item<=value 0 z.

Lemma price k p i z t xs :
 checked (k,p) -> legal_limits 0 s (limits p)=true ->
 VisitCut.trip s (view h i empty) z t xs -> top z=true ->
 length p=load z -> obey xs p -> k<=t.
Proof.
 intros [Z [C [R E]]] O T U L A.
 pose proof (ordered_limits _ _ _ O) as B.
 destruct (front _ _ _ _ _ T) as [_ [tail D]].
 pose proof (obeys_supply _ _ _ (within _ _ _ _ _ T) A) as P.
 rewrite (proj2 (proj2 (clear_row h i))) in D. rewrite D in P.
 apply (proj1 (schedule _ _ _ 0 tail B ltac:(lia))) in P.
 rewrite <-D in P.
 cbn [snd fst] in Z,C,R,E.
 destruct (route _ _ _ _ _ _ _ C R B (Nat.le_refl _) (initial proj i) T P) as [X J].
 rewrite Z in J.
 assert (G:stable 0).
 { clear -R. remember (limits p) as cs. clear Heqcs.
   induction cs as [|[l a] rest IH] in s,R|-*;[apply R|apply (IH a);apply R]. }
 destruct (coverage rank z) as (w&Y&Q).
 specialize (E w (closed proj _ _ X Q) Y ltac:(rewrite <-(root_same _ _ Q);auto)
    ltac:(rewrite <-(loads _ _ Q);auto)).
 rewrite <-(G _ _ Q) in E. lia.
Qed.
End Route.
Definition complete h s n g code keep rank (ps:list ticket) :=
 forall item,In item ps ->
   exists base raise,checked h s n g code keep rank base raise item.

Theorem priced h s n g code keep rank cap ps :
 projection h s n g code keep -> menu_ok s ps=true ->
 complete h s n g code keep rank ps -> VisitBranch.lower h s cap ps.
Proof.
 intros P H R i z t xs T A _ _ k p I L B.
 destruct (R _ I) as (base&raise&check).
 unfold menu_ok in H. apply forallb_forall with (x:=(k,p)) in H;[|exact I].
 exact (price h s n g code keep rank P _ _ _ _ _ _ _ _ check H T A L B).
Qed.

Theorem eleven g bound drawers n code keep rank :
 valid 5 11 g ->
 Drawer.check 1 bound 251 11 (weight g) (next g) (VisitBranch.ready 11 g)
   drawers Replay11.offers=true ->
 projection 5 11 n g code keep ->
 complete 5 11 n g code keep rank Replay11.prices ->
 forall ms,legal 127 (heap_kids 127) 11 empty ms -> run empty ms 0=true -> 369<=length ms.
Proof.
 intros V D P H. exact (first11 _ _ _ V D (priced _ _ _ _ _ _ _ _ _ P sorted11 H)).
Qed.

Theorem twelve g bound drawers n code keep rank :
 valid 5 12 g ->
 Drawer.check 1 bound 227 12 (weight g) (next g) (VisitBranch.ready 12 g)
   drawers Replay12.offers=true ->
 projection 5 12 n g code keep ->
 complete 5 12 n g code keep rank Replay12.prices ->
 forall ms,legal 127 (heap_kids 127) 12 empty ms -> run empty ms 0=true -> 344<=length ms.
Proof.
 intros V D P H. exact (first12 _ _ _ V D (priced _ _ _ _ _ _ _ _ _ P sorted12 H)).
Qed.
End BoardPrice.
Print Assumptions BoardPrice.route.
Print Assumptions BoardPrice.eleven.
Print Assumptions BoardPrice.twelve.

(* Nonvacuity control. A count alone merges the lone root with a
   lone leaf. Give every card every exit, so the base can only charge one move.
   A board correction still certifies five moves for the root alone. *)
Module Example.
Definition count_card x:=S (load x).
Definition entry k:=Some (Row k false [1%positive;2%positive;3%positive;4%positive]).
Definition coarse : graph := Node (entry 0)
  (Node (entry 1) (Node (entry 3) End End) End) (Node (entry 2) End End).
Definition known x:=VisitCut.size x=3.
Lemma coarsens : BoardPrice.projection 1 3 5 coarse count_card known.
Proof.
 constructor.
 - intro i. unfold known. rewrite (proj1 (clear_row 1 i)). reflexivity.
 - intros x H. unfold known in H. pose proof (count x). unfold count_card.
   destruct (load x) as [|[|[|[|l]]]];cbn;auto;lia.
 - intros x y X T L. split.
   + unfold known in *. now rewrite <-(proj1 (rise _ _ T)).
   + pose proof (count x). unfold known in X. unfold count_card.
     destruct (load x) as [|[|[|[|l]]]];[ | | | |lia];
     change (In (S (load y)) [1;2;3;4]);simpl;lia.
 - intros x y X T. unfold known in *.
   assert (E:VisitCut.size x=VisitCut.size y).
   { clear X. induction T;cbn;lia. }
   congruence.
Qed.
Lemma score_invariance x y : alike x y -> score x=score y /\ VisitCut.size x=VisitCut.size y.
Proof.
 induction 1;destruct b;cbn [score VisitCut.size load];try solve [auto;lia];
   match goal with
   | A:alike _ _, B:alike _ _ |- _ =>
      pose proof (loads _ _ A);pose proof (loads _ _ B);lia
   end.
Qed.
Definition first_charge (_ i:nat):=Nat.min 1 (i-1).
Definition correction (_:nat):=score.
Definition rank:=score.
Lemma correct k x : BoardPrice.value count_card first_charge correction k x=score x.
Proof.
 assert (A:load x<=score x).
 { induction x as [b|b x X y Y];destruct b;try reflexivity.
   - pose proof (count (TreeView.fork true x y)). cbn [score];lia.
   - cbn [load score one];lia. }
 unfold BoardPrice.value,correction,first_charge,count_card;lia.
Qed.
Example prices_differ :
 let a:=TreeView.fork true (tip false) (tip false) in
 let b:=TreeView.fork false (tip true) (tip false) in
 count_card a=count_card b /\ score a=5 /\ score b=1.
Proof. repeat split. Qed.
Lemma local_checks s cs : BoardPrice.sparse count_card known rank first_charge correction s cs.
Proof.
 induction cs as [|[i b] rest IH] in s|-*;
  cbn [BoardPrice.sparse];split.
 - intros x y A. rewrite !correct. exact (proj1 (score_invariance x y A)).
 - split;[|exact I]. intros x _.
   exists x. split;[induction x;constructor;auto|].
   split;[reflexivity|]. intros w E _. rewrite correct. exact (proj2 (proj2 (rise _ _ (symmetric _ _ E)))).
 - intros x y A. rewrite !correct. exact (proj1 (score_invariance x y A)).
 - split.
   + intros x _. exists x. split;[induction x;constructor;auto|].
     split;[reflexivity|]. intros w E _. rewrite correct. exact (proj2 (proj2 (rise _ _ (symmetric _ _ E)))).
   + split;[intros;rewrite !correct;apply Nat.le_refl|apply IH].
Qed.
Theorem alone i z t xs : VisitCut.trip 3 (view 1 i empty) z t xs ->
 top z=true -> load z=1 -> 5<=t.
Proof.
 intros T U L.
 assert (C:BoardPrice.checked 1 3 5 coarse count_card known rank first_charge correction (5,[3])).
 { split;[intro j;rewrite correct;exact (proj1 (proj2 (clear_row 1 j)))|].
   split;[reflexivity|]. split;[apply local_checks|].
   intros w E _ A B. change (load w=1) in B. rewrite correct. change (5<=score w).
   pose proof (occupied _ A). unfold known in E. lia. }
 assert (O:Supply.ordered 0 3 (limits [3])) by (cbn;repeat split;lia).
 destruct C as [Z [D [R F]]].
 assert (S0:stages 3 (limits [3]) xs).
 { split;[exact (within _ _ _ _ _ T)|].
   destruct (front _ _ _ _ _ T) as [_ [tail E]].
   rewrite (proj2 (proj2 (clear_row 1 i))) in E.
   exists [],0,tail. split;[exact E|]. split;[lia|].
   split;[rewrite <-E;exact (within _ _ _ _ _ T)|exact I]. }
 destruct (BoardPrice.route _ _ _ _ _ _ _ coarsens _ _ _ _ _ _ _ _ _ D R O
    (Nat.le_refl _) (BoardPrice.initial _ _ _ _ _ _ coarsens i) T S0) as [A J].
 specialize (Z i). rewrite Z,correct in J.
 destruct (coverage rank z) as (w&Y&Q).
 specialize (F w (BoardPrice.closed _ _ _ _ _ _ coarsens _ _ A Q) Y
    ltac:(rewrite <-(root_same _ _ Q);auto) ltac:(rewrite <-(loads _ _ Q);auto)).
 rewrite correct in F. change (5<=score w) in F. change (score z<=t+0) in J.
 rewrite <-(proj1 (score_invariance _ _ Q)) in F. lia.
Qed.
End Example.
Print Assumptions Example.alone.
