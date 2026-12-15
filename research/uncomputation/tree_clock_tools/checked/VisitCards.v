(* A real numbered play must have an offer. There is no reverse claim.
   Preserve every intermediate load, even when the card forgets the board. *)
From Coq Require Import List Arith Lia PArith.
Require Import ch22_tree_floors TreeView Fold Offers Drawer.
Import ListNotations.

Definition lookup (g:graph) (i:nat) :=
 match get g (Pos.of_nat i) with Some r => r | None => Row 0 false [] end.
Definition weight g i := used (lookup g i).
Definition next g i := map Pos.to_nat (edges (lookup g i)).
Definition finish g i := marked (lookup g i).
Lemma read_row g a r : get g a = Some r -> lookup g (Pos.to_nat a) = r.
Proof. intro E. unfold lookup. now rewrite Pos2Nat.id, E. Qed.

Fixpoint following n b ms :=
 match ms with
 | [] => []
 | v::vs => let d:=toggle v b in held n d :: following n d vs
 end.

Section Projection.
Variables h s : nat.
Variable g : graph.
Let n := tree_size h.
Let walk := Offers.trip 1 (Drawer.link (next g)) (weight g).
Theorem project ms :
 valid h s g -> legal n (heap_kids n) s empty ms ->
 exists c, walk c (length ms) (0::following n empty ms) /\
   weight g c = held n (run empty ms) /\ finish g c = run empty ms 0.
Proof.
 intros [rep [start move]] L.
 assert (go : forall vs b a t x, held n b <= s ->
   rep (view h 0 b) a -> walk (Pos.to_nat a) t x ->
   legal n (heap_kids n) s b vs ->
   exists c, walk c (t+length vs) (x++following n b vs) /\
     weight g c = held n (run b vs) /\ finish g c = run b vs 0).
 { induction vs as [|v vs IH]; intros b a t x B R W H;
   destruct (move _ _ R) as [r [A [[U M] step]]].
   - exists (Pos.to_nat a). rewrite Nat.add_0_r, app_nil_r.
     split; [exact W|]. unfold weight, finish. rewrite (read_row _ _ _ A).
     rewrite total_view in U. rewrite roots in M. now split.
   - destruct H as [V H]. pose proof (heap_step h s b v V) as T.
     assert (D: held n (toggle v b)<=s) by (destruct (held_step _ _ _ _ _ V);lia).
     destruct (step _ T ltac:(now rewrite total_view)) as [d [E F]].
     destruct (move _ _ F) as [r' [A' [[U' M'] _]]]. rewrite total_view in U'.
     assert (J:Drawer.link (next g) (Pos.to_nat a) (Pos.to_nat d)).
     { unfold Drawer.link,next. rewrite (read_row _ _ _ A). now apply in_map. }
     pose proof (@Offers.step nat 1 (Drawer.link (next g)) (weight g) (Pos.to_nat a) (Pos.to_nat d) t x W J) as P.
     assert (K:weight g (Pos.to_nat d)=held n (toggle v b)).
     { unfold weight. rewrite (read_row _ _ _ A'). now symmetry. }
     rewrite K in P.
     specialize (IH _ _ _ _ D F P H).
     rewrite <- app_assoc in IH. cbn [length following]. rewrite Nat.add_succ_r,run_cons.
     exact IH. }
 specialize (go ms empty xH 0 [0] ltac:(unfold held;rewrite filter_empty;lia)
               (start 0) (@Offers.initial nat 1 (Drawer.link (next g)) (weight g)) L).
 exact go.
Qed.

Theorem real_offer bound limit drawers prices ms :
 valid h s g ->
 Drawer.check 1 bound limit s (weight g) (next g) (finish g) drawers prices = true ->
 legal n (heap_kids n) s empty ms -> length ms <= limit -> run empty ms 0 = true ->
 exists p, In p prices /\ length (snd p) <= held n (run empty ms) /\
           Drawer.fits p (length ms) (0::following n empty ms).
Proof.
 intros V C L T F. destruct (project ms V L) as [c [W [A B]]].
 rewrite F in B. rewrite <- A. exact (proj2 (@Drawer.quote 1 bound limit s (weight g) (next g) (finish g) drawers prices c _ _ C W T B)).
Qed.
End Projection.
Print Assumptions project.
Print Assumptions real_offer.

(* Nonvacuity and a missing destination. The real one-move play is
   checked before invoking the abstract offer comparison. *)
Module Leaf.
Definition tickets i : list Drawer.ticket :=
 match i with 1 => [(0,[])] | 2 => [(1,[1])] | _ => [] end.
Definition price : list Drawer.ticket := [(1,[1])].
Definition test := Drawer.check 1 3 1 1 (weight leaves) (next leaves) (finish leaves).
Example missing : test (fun i => if i =? 2 then [] else tickets i) price = false.
Proof. reflexivity. Qed.
Example reached :
 exists p, In p price /\ length (snd p) <= 1 /\ Drawer.fits p 1 [0;1].
Proof.
 apply (real_offer 0 1 leaves 3 1 tickets price [0]).
 - apply base.
 - reflexivity.
 - cbn. repeat split; intros; try lia; try contradiction; constructor.
 - reflexivity.
 - reflexivity.
Qed.
End Leaf.
Print Assumptions Leaf.missing.
Print Assumptions Leaf.reached.
