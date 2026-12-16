(* Pull the last comparison back to the actual branch walk. Only finishes
   leaving room for the other root and the final move need a quote. *)
From Coq Require Import List Arith Lia PArith Bool.
Require Import ch22_tree_floors TreeView Fold Offers Drawer VisitCards VisitPairs VisitCut.
Import ListNotations.

Lemma front s x z t xs :
 trip s x z t xs -> load x<=s /\ exists rest,xs=load x::rest.
Proof. intros H. split; [inversion H;assumption|eapply begins;eauto]. Qed.

Section Replay.
Variables h s:nat.
Variable g:graph.
Let walk:=Offers.trip 1 (Drawer.link (next g)) (weight g).
Theorem follow i z t xs :
 valid h s g -> trip s (view h i empty) z t xs ->
 exists c,walk c t xs /\ weight g c=load z /\ finish g c=top z.
Proof.
 intros [rep [start move]] path.
 assert (go_on:forall x y n ys,trip s x y n ys ->
   forall a time pre,rep x a -> walk (Pos.to_nat a) time (pre++[load x]) ->
   exists c,walk c (time+n) (pre++ys) /\ weight g c=load y /\ finish g c=top y).
 { intros x y n ys H. induction H as [x E|x y z' n ys step E H IH];
     intros a time pre R W;destruct (move _ _ R) as [r [A [[U M] step_ok]]].
   - exists (Pos.to_nat a). rewrite Nat.add_0_r. split;[exact W|].
     unfold weight,finish. rewrite (read_row _ _ _ A). now split.
   - destruct (front _ _ _ _ _ H) as [L [rest ->]].
     destruct (step_ok _ step L) as [d [J B]].
     destruct (move _ _ B) as [u [C [[D _] _]]].
     assert (K:Drawer.link (next g) (Pos.to_nat a) (Pos.to_nat d)).
     { unfold Drawer.link,next. rewrite (read_row _ _ _ A). now apply in_map. }
     pose proof (@Offers.step nat 1 (Drawer.link (next g)) (weight g)
        (Pos.to_nat a) (Pos.to_nat d) time _ W K) as T.
     assert (N:weight g (Pos.to_nat d)=load y).
     { unfold weight. rewrite (read_row _ _ _ C). now symmetry. }
     rewrite N in T. specialize (IH _ _ _ B T). rewrite <- app_assoc in IH.
     rewrite Nat.add_succ_r. exact IH. }
 apply (go_on _ _ _ _ path xH 0 [] (start i)).
 cbn [app]. rewrite (proj2 (proj2 (clear_row h i))). constructor.
Qed.
Definition ready c:=finish g c && (weight g c <=? s-2).
Definition lower cap (prices:list ticket) :=
 forall i z t xs,trip s (view h i empty) z t xs ->
  top z=true -> load z<=s-2 -> t<=cap ->
  forall k p, In (k,p) prices -> length p=load z -> obey xs p -> k<=t.

Lemma listed prices p : VisitPairs.lookup prices p=0 \/
   In (VisitPairs.lookup prices p,p) prices.
Proof.
 induction prices as [|[k u] rest IH];[now left|].
 cbn [VisitPairs.lookup]. destruct (list_eq_dec Nat.eq_dec p u) as [->|ne].
 - right;now left.
 - destruct IH;[now left|right;now right].
Qed.

Theorem branch bound cap drawers offers prices :
 valid h s g ->
 Drawer.check 1 bound cap s (weight g) (next g) ready drawers offers=true ->
 lower cap prices -> covers h s cap offers prices.
Proof.
 intros V C L i z t xs path hit room time. split.
 - intros p count ok. destruct (listed prices p) as [E|E];[rewrite E;lia|].
   exact (L _ _ _ _ path hit room time _ _ E count ok).
 - destruct (follow i _ _ _ V path) as [c [W [A B]]].
   assert (R:ready c=true).
   { unfold ready. rewrite A,B,hit. now apply Nat.leb_le. }
   destruct (@Drawer.quote 1 bound cap s (weight g) (next g) ready drawers offers
     c t xs C W time R) as [_ [p [I [J K]]]].
   exists p. rewrite A in J. split;[exact I|now split].
Qed.
End Replay.
Print Assumptions follow.
Print Assumptions branch.
Theorem first11 g bound drawers :
 valid 5 11 g ->
 Drawer.check 1 bound 251 11 (weight g) (next g) (ready 11 g)
   drawers Replay11.offers=true ->
 lower 5 11 251 Replay11.prices ->
 forall ms,legal 127 (heap_kids 127) 11 empty ms -> run empty ms 0=true -> 369<=length ms.
Proof. intros V C L. apply conditional11. eapply branch;eauto. Qed.
Theorem first12 g bound drawers :
 valid 5 12 g ->
 Drawer.check 1 bound 227 12 (weight g) (next g) (ready 12 g)
   drawers Replay12.offers=true ->
 lower 5 12 227 Replay12.prices ->
 forall ms,legal 127 (heap_kids 127) 12 empty ms -> run empty ms 0=true -> 344<=length ms.
Proof. intros V C L. apply conditional12. eapply branch;eauto. Qed.
Print Assumptions first11.
Print Assumptions first12.
