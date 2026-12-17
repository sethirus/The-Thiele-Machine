(* Enumerate finishes by the number of occupied places, after ordering
   the children by load. Keep both orders on ties, regardless of rank. *)
From Coq Require Import List Arith Lia Bool.
Require Import ch22_tree_floors TreeView BoardSwap IndexCards.
Import ListNotations.
Module FinishRows.
Fixpoint shape h z : Prop :=
 match h,z with
 | 0,tip _ => True
 | S n,fork _ x y => shape n x /\ shape n y
 | _,_ => False
 end.
Lemma view_shape h i b : shape h (view h i b).
Proof. induction h in i|-*; cbn;auto. Qed.
Lemma step_shape x y : tick x y -> forall h,shape h x -> shape h y.
Proof. induction 1;intros [|h];cbn;intuition. Qed.
Lemma drawn_shape h s x : Encoder.drawn h s x -> shape h x.
Proof. induction 1; [apply view_shape|eapply step_shape;eauto]. Qed.

Definition combine b n (rows:nat->list picture) :=
 flat_map (fun i=> flat_map (fun x=>map (fork b x) (rows (n-i))) (rows i))
  (seq 0 (S (n/2))).
Fixpoint boards h n : list picture :=
 match h with
 | 0 => match n with 0=>[tip false] | 1=>[tip true] | _=>[] end
 | S d => combine false n (boards d) ++
          match n with 0=>[] | S k=>combine true k (boards d) end
 end.
Lemma join b i j x y rows : i<=j -> In x (rows i) -> In y (rows j) ->
 In (fork b x y) (combine b (i+j) rows).
Proof.
 intros A B C. apply in_flat_map. exists i. split.
 - apply in_seq. assert (i<=(i+j)/2) by (apply Nat.div_le_lower_bound;lia). lia.
 - apply in_flat_map. exists x. split;auto.
   apply in_map. replace (i+j-i) with j by lia;auto.
Qed.
Lemma all_boards rank h z : shape h z -> generated rank z ->
  In z (boards h (load z)).
Proof.
 induction h as [|h IH] in z|-*; intros H G;destruct z as [b|b x y];try contradiction.
 - destruct b;cbn;auto.
 - destruct H as [X Y]. inversion G as [|? ? ? P Q O];subst.
   assert (Z:load x<=load y) by (unfold ordered in O;lia).
   apply in_or_app. destruct b.
   + right. apply join;auto.
   + left. apply join;auto.
Qed.
Definition finishes h n := filter top (boards h n).
Theorem coverage h n rank stock z :
 Encoder.drawn h stock z -> generated rank z -> top z=true -> load z=n ->
 In z (finishes h n).
Proof.
 intros A G E <-. apply filter_In. split; [apply (all_boards rank);auto;
 eapply drawn_shape;eauto|exact E].
Qed.
Example controls : length (finishes 5 1)=1 /\ length (finishes 5 0)=0.
Proof. vm_compute. auto. Qed.
End FinishRows.
Print Assumptions FinishRows.coverage.

From Coq Require Import PArith NArith.
Require Import Fold VisitCards GridCode CardDistances LocalRaises Supply CheckedPrices Raised Drawer Distances.
Module Endpoints.
Import CardDistances.CardDistances.
Section Test.
Variable h s:nat.
Variable g:graph.
Variable f:GridCodeProof.encoder.
Variable p:prices.
Variable extra:nat->picture->nat.
Definition score k z :=
 let i:= match f z with Some x=>x | None=>1%positive end in
 Nat.max (N.to_nat (cost g p k i)) (extra k z).
Lemma read_score k z :
 BoardPrice.value (Encoder.number f) (bill g p) extra k z = score k z.
Proof.
 unfold BoardPrice.value,bill,Encoder.number,score.
 destruct (f z);[rewrite Pos2Nat.id|];reflexivity.
Qed.
Definition listed z := match f z with Some _=>true | None=>false end.
Lemma listed_reachable : GridCodeProof.indexed h s g f ->
 forall z,Encoder.drawn h s z -> listed z=true.
Proof.
 intros [B T] z D. induction D as [i|x y D IH M L].
 - unfold listed. now rewrite B.
 - unfold listed in *. destruct (f x) as [a|] eqn:E;try discriminate.
   destruct (T _ _ E) as (r&_&_&A).
   destruct (A _ M L) as (b&_&F). now rewrite F.
Qed.
Definition ends (item:ticket) :=
 (score (length (limits (snd item))) (view h 0 empty) =? 0) &&
 forallb (fun z=>fst item <=? score 0 z)
  (filter listed (FinishRows.finishes h (length (snd item)))).
Theorem certify n rank item :
 GridCodeProof.indexed h s g f ->
 ends item=true ->
 Distances.check (weight g) (next g) n (bill g p) s (limits (snd item))=true ->
 BoardPrice.sparse (Encoder.number f) (Encoder.drawn h s) rank (bill g p)
     extra s (limits (snd item)) ->
 BoardPrice.checked h s n g (Encoder.number f) (Encoder.drawn h s) rank
     (bill g p) extra item.
Proof.
 intro I. unfold ends. rewrite andb_true_iff. intros [A B] C D.
 split.
 - intro i. rewrite (Encoder.blank_index h i 0),read_score.
   now apply Nat.eqb_eq.
 - split;[exact C|]. split;[exact D|].
   intros z P G T L. rewrite read_score. apply Nat.leb_le.
   apply (proj1 (forallb_forall _ _) B z). apply filter_In. split.
   + exact (FinishRows.coverage h _ rank s z P G T L).
   + exact (listed_reachable I z P).
Qed.
End Test.
End Endpoints.
Print Assumptions Endpoints.certify.

(* Reject an overcharge, a nonzero starting price and a wrong final stage. *)
Module EndpointControls.
Import Endpoints CardDistances.CardDistances.
Definition test p := ends 0 leaves GridCodeProof.leaf p (fun _ _=>0).
Definition reverse_stage : prices :=
 fun k=>if k=?0 then PriceControls.pair 0%N 0%N else PriceControls.regular k.
Example checks :
 test PriceControls.regular (1,[1])=true /\
 test PriceControls.regular (2,[1])=false /\
 test PriceControls.jumps (1,[1])=true /\
 test (fun _=>PriceControls.pair 1%N 1%N) (1,[1])=false /\
 test reverse_stage (1,[1])=false /\
 length (FinishRows.finishes 5 3)=65.
Proof. vm_compute. repeat split;reflexivity. Qed.
End EndpointControls.
Print Assumptions EndpointControls.checks.
