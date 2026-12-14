(** Check each distinct remaining decision only once. A node carries
    a bound on how many pennies the earlier tests have already seen.
    Its children may use a weaker bound, never a stronger one. *)
From Coq Require Import List Arith Bool Lia.
Require Import ch22_toll LongBoard.
Import ListNotations TriangleFive.

Lemma fewer rs i n s d : preserves rs i n s d=true ->
 forall m,m<=n -> preserves rs i m s d=true.
Proof.
 revert i n s d. induction rs as [|r rs IH];intros i n s d A m M;
 destruct s as [[]|],d as [[]|];try reflexivity;try exact A.
 all: cbn [preserves] in *;apply andb_true_iff in A as [L H];apply andb_true_iff;split.
 all: try (apply orb_true_iff in L as [L|L];apply orb_true_iff;
     [left;exact L|right;eapply IH;[exact L|exact M]]).
 all: destruct m;[reflexivity|];destruct n;[lia|];
      apply orb_true_iff in H as [H|H];apply orb_true_iff;
      [left;exact H|right;eapply IH;[exact H|lia]].
Qed.

Fixpoint ordered xs :=
 match xs with
 | [] => true
 | x::ys => forallb (fun v=> (negb (x=?v) && negb (memb x (graph v)))) ys && ordered ys
 end.
(** The generator pads a skipped question with two identical answers.
    Thus after checking the numbering we can follow an edge directly.
    Only sides permitted by the move need to be visited. *)
Fixpoint dense i t :=
 match t with Leaf _=>True | Branch j l h=>i=j /\ dense (S i) l /\ dense (S i) h end.
Definition edge b t :=
 match t with Branch _ l h => if b:bool then h else l | _=>t end.
Lemma next i t b : dense i t -> follow i b t=edge b t /\ dense (S i) (edge b t).
Proof.
 destruct t as [|j l h];[auto|]. intros [<- [L R]];cbn [follow edge];rewrite Nat.eqb_refl;destruct b;auto.
Qed.
Fixpoint direct rs room src dst :=
 match src,dst with Leaf false,_ | _,Leaf true => true | _,_ =>
 match rs with
 | [] => negb (reads 0 [] src) || reads 0 [] dst
 | r::tail =>
    let side b n := if permits r b then
       direct tail n (edge b src) (edge (after r b) dst) else true in
    side false room && match room with 0 => true | S n => side true n end
 end end.
Lemma direct_ok rs i room s d : dense i s -> dense i d ->
 direct rs room s d=preserves rs i room s d.
Proof.
 revert i room s d. induction rs as [|r rs IH];intros i n s d A B.
 - destruct s as [[]|],d as [[]|];reflexivity.
 - assert (E:forall b m, (if permits r b then direct rs m (edge b s) (edge (after r b) d) else true)
    =(negb (permits r b) || preserves rs (S i) m (follow i b s) (follow i (after r b) d))).
   { intros b m. destruct (next i s b A) as [L U], (next i d (after r b) B) as [R V].
     rewrite L,R. destruct (permits r b);[apply IH;auto|auto]. }
   destruct s as [[]|],d as [[]|];try reflexivity.
   all: cbn [direct preserves];f_equal;[apply E|destruct n;[reflexivity|apply E]].
Qed.

Module Type Board.
 Parameter field : list nat.
 Parameter slots : nat -> nat.
 Parameter order_ok : ordered field=true.
End Board.

Module Check (B:Board).
Import B.
Lemma first_keep i x ys : skipn i field=x::ys ->
 forall v,In v ys -> forall b,rule_for graph v b x=Keep.
Proof.
 pose proof order_ok as H.
 revert H;generalize field as xs. revert i. induction i as [|i IH];intros [|y zs] H E;
 cbn [skipn] in E;try discriminate.
 - inversion E;subst. apply andb_true_iff in H as [H _].
   intros v V b. rewrite forallb_forall in H. specialize (H v V).
   apply andb_true_iff in H as [K N]. apply negb_true_iff in K,N.
   unfold rule_for;rewrite K,N;reflexivity.
 - apply andb_true_iff in H as [_ H]. exact (IH zs H E).
Qed.

Definition allowance v (b:bool) := if b then slots v-1 else slots v.
Definition here i cost t :=
 match skipn i field with
 | [] => true
 | v::xs => forallb (fun b=>
    (allowance v b <? cost) ||
    direct (rules_for (v::xs) graph v b) (allowance v b-cost) t t) [true;false]
 end.
Definition sound i cost t :=
 forall v,In v (skipn i field) -> forall b room,room+cost<=allowance v b ->
 preserves (rules_for (skipn i field) graph v b) i room t t=true.

Record piece := build {
 value : diagram;
 accepts : nat->nat->bool;
 checked : forall i cost,accepts i cost=true -> dense i value /\ sound i cost value
}.

Definition terminal (b:bool) : piece.
Proof.
 refine (build (Leaf b) (fun _ _=>true) _).
 intros i cost _;split;[exact I|]. intros v V a room H. unfold rules_for.
 destruct (skipn i field) as [|x xs];[contradiction|].
 destruct b;reflexivity.
Defined.

Lemma branch_ok i cost l h :
 here i cost (Branch i (value l) (value h))=true ->
 accepts l (S i) cost=true -> accepts h (S i) (S cost)=true ->
 forall spent,cost<=spent -> dense i (Branch i (value l) (value h)) /\ sound i spent (Branch i (value l) (value h)).
Proof.
 intros H L R spent W.
 pose proof (checked l _ _ L) as [Dl low]. pose proof (checked h _ _ R) as [Dh high].
 assert (D:dense i (Branch i (value l) (value h))) by (split;auto).
 split;[exact D|]. intros v V b room B.
 unfold here in H.
 destruct (skipn i field) as [|x ys] eqn:E;[contradiction|].
 destruct V as [<-|V].
 - rewrite forallb_forall in H. specialize (H b ltac:(destruct b;simpl;auto)).
   apply orb_true_iff in H as [H|H].
   + apply Nat.ltb_lt in H;lia.
   + rewrite (direct_ok _ i _ _ _ D D) in H. eapply fewer;[exact H|lia].
 - assert (tail_eq:forall n xs,skipn (S n) xs=tl (skipn n xs):>list nat).
   { induction n as [|n IH];intros [|x0 xs0];try reflexivity;exact (IH xs0). }
   assert (Y:skipn (S i) field=ys) by (rewrite tail_eq,E;auto).

   unfold sound in low,high;rewrite Y in low,high.
   unfold rules_for;cbn [map]. rewrite (first_keep i x ys E v V b).
   cbn [preserves permits negb orb follow after]. rewrite Nat.eqb_refl.
   apply andb_true_iff;split;[apply low;auto;lia|].
   destruct room;[auto|apply high;auto;lia].
Qed.

Definition join (i cost:nat) (l h:piece) : piece.
Proof.
 set (ok:=here i cost (Branch i (value l) (value h)) &&
       accepts l (S i) cost && accepts h (S i) (S cost)).
 refine (build (Branch i (value l) (value h))
     (fun j n=>ok && (i=?j) && (cost<=?n)) _).
 intros j n G. unfold ok in G. repeat rewrite andb_true_iff in G.
 destruct G as [[[[A B] C] E] N].
 apply Nat.eqb_eq in E;subst j. apply Nat.leb_le in N.
 exact (branch_ok _ _ _ _ A B C n N).
Defined.

End Check.

Module FortySeven <: Board.
Definition field := cells.
Definition slots := supply.
Lemma order_ok : ordered field=true.
Proof. vm_compute;reflexivity. Qed.
End FortySeven.
Module Table := Check FortySeven.
Include Table.

Lemma root_stable p : accepts p 0 0=true -> stable (value p)=true.
Proof.
 intro A. pose proof (checked p _ _ A) as [_ H].
 unfold stable;rewrite forallb_forall. intros v V.
 apply andb_true_iff;split;[apply (H v V true)|apply (H v V false)];unfold allowance,FortySeven.slots;lia.
Qed.

Definition lifts_on xs s t :=
 forallb (fun v=>direct (rules_for xs loose v false) 7 s t) xs.
Lemma transfer xs s t : dense 0 s -> dense 0 t ->
 lifts_on xs s t=true ->
 forallb (fun v=>preserves (rules_for xs loose v false) 0 7 s t) xs=true.
Proof.
 intros A B H. unfold lifts_on in H. rewrite forallb_forall in H.
 apply forallb_forall;intros v V. rewrite <-(direct_ok _ 0 _ _ _ A B).
 exact (H v V).
Qed.
Lemma lifts_ok a b : accepts a 0 0=true -> accepts b 0 0=true ->
 lifts_on cells (value a) (value b)=true -> discard (value a) (value b)=true.
Proof.
 intros A B H. exact (transfer cells (value a) (value b)
    (proj1 (checked a 0 0 A)) (proj1 (checked b 0 0 B)) H).
Qed.
