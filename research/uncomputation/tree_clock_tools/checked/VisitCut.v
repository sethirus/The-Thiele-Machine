(* Every occupied root demands two moves per place minus the load.
   A score on the current picture suffices, with no history counters. *)
From Coq Require Import List Arith Lia.
Require Import ch22_tree_floors TreeView Weave.
Import ListNotations.
Fixpoint size t :=
 match t with tip _=>1 | fork _ x y=>1+size x+size y end.
Fixpoint score t :=
 match t with
 | tip b=>one b
 | fork b x y=>if b then 2*size t - load t else score x + score y
 end.
Lemma count t : load t<=size t.
Proof. induction t;cbn [size load];unfold one;destruct b;lia. Qed.
Lemma occupied t : top t=true -> score t+load t=2*size t.
Proof.
 destruct t as [[|]|[|] x y];try discriminate;[reflexivity|].
 pose proof (count (fork true x y)). change (true=true ->
  2*size (fork true x y)-load (fork true x y)+load (fork true x y)=2*size (fork true x y)).
 lia.
Qed.
Lemma rise x y : tick x y ->
 size x=size y /\ load x<=S (load y) /\ score y<=S (score x).
Proof.
 induction 1.
 - destruct b;repeat split;reflexivity || simpl;lia.
 - pose proof (occupied _ H). pose proof (occupied _ H0).
   destruct b;cbn [size load score one negb];lia.
 - destruct b;cbn [size load score one];lia.
 - destruct b;cbn [size load score one];lia.
Qed.
Lemma clear_row h i :
 size (view h i empty)=tree_size h /\ score (view h i empty)=0 /\ load (view h i empty)=0.
Proof.
 induction h as [|h ih] in i|-*;[repeat split;reflexivity|].
 destruct (ih (2*i+1)) as [a [b c]]. destruct (ih (2*i+2)) as [u [v z]].
 cbn [view empty score size one load]. rewrite a,b,c,u,v,z.
 unfold tree_size. rewrite Nat.add_1_r, Nat.add_1_r.
 pose proof (Nat.pow_nonzero 2 (S h) ltac:(lia)). rewrite (Nat.pow_succ_r 2 (S h)) by lia. lia.
Qed.

Inductive trip (s:nat) : picture->picture->nat->list nat->Prop :=
| still x : load x<=s -> trip s x x 0 [load x]
| go x y z t xs : tick x y -> load x<=s -> trip s y z t xs ->
                   trip s x z (S t) (load x::xs).
Theorem branch_floor h i s z t xs :
 trip s (view h i empty) z t xs -> top z=true -> 2*tree_size h<=t+load z.
Proof.
 intros path high. pose proof (occupied _ high).
 assert (amount:forall u v a l,trip s u v a l -> size u=size v /\ score v<=a+score u).
 { intros u v a l D. induction D;[auto|]. pose proof (rise _ _ H0). lia. }
 destruct (amount _ _ _ _ path). destruct (clear_row h i) as [first [start _]]. lia.
Qed.
Print Assumptions branch_floor.

Lemma picture_path h s b ms :
 legal (tree_size h) (heap_kids (tree_size h)) s b ms ->
 held (tree_size h) b<=s ->
 exists xs,trip s (view h 0 b) (view h 0 (run b ms)) (length ms) xs.
Proof.
 induction ms as [|i ms ih] in b|-*;intros legal_moves capacity.
 - eexists. apply still. now rewrite total_view.
 - destruct legal_moves as [step tail].
   destruct (ih (toggle i b) tail ltac:(destruct (held_step _ _ _ _ _ step);lia)) as [xs path].
   rewrite run_cons. eexists. eapply go;[eapply heap_step;exact step|now rewrite total_view|exact path].
Qed.
Lemma begins s x y t xs : trip s x y t xs -> exists l,xs=load x::l.
Proof. destruct 1;eauto. Qed.

Definition together s x y limit :=
 exists a b t u xs ys, trip s x a t xs /\ trip s y b u ys /\
   top a=true /\ top b=true /\ load a+load b<s /\
   t+u+1<=limit /\ weave s xs ys.

Theorem split_at_root s x y z t xs :
 trip s (fork false x y) z t xs -> top z=true -> together s x y t.
Proof.
 remember (fork false x y) as p eqn:E. intro steps. revert x y E.
 induction steps as [p size|p q z t xs move space rest ih];intros a b eq root.
 - subst. discriminate.
 - subst p. cbn [load one] in space. inversion move;subst.
   + assert (room:load (fork true a b)<=s) by (inversion rest;subst;auto).
     cbn [load one] in room.
     exists a,b,0,0,[load a],[load b]. repeat split;auto;first [apply still;lia|apply Weave.stop;lia|lia].
   + destruct (ih _ _ eq_refl root) as (l&r&v&u&ls&rs&L&R&ha&hb&cap&cost&w).
     destruct (begins _ _ _ _ _ R) as [tail ->].
     exists l,r,(S v),u,(load a::ls),(load b::tail).
     repeat split;auto;[eapply go;eauto;lia|lia|apply Weave.left;auto;lia].
   + destruct (ih _ _ eq_refl root) as (l&r&v&u&ls&rs&L&R&ha&hb&cap&cost&w).
     destruct (begins _ _ _ _ _ L) as [tail ->].
     exists l,r,v,(S u),(load a::tail),(load b::rs).
     repeat split;auto;[eapply go;eauto;lia|lia|apply Weave.right;auto;lia].
Qed.
Print Assumptions split_at_root.

Require Import Drawer VisitPairs Replay11 Replay12.
Definition covers h s cap offers prices :=
  forall i z t xs, trip s (view h i empty) z t xs ->
   top z=true -> load z<=s-2 -> t<=cap ->
   priced (lookup prices) xs (load z) t /\
   exists p, In p offers /\ fits p t xs /\ length (snd p)<=load z.

Lemma nonempty z : top z=true -> 1<=load z.
Proof. destruct z as [[|]|[|] x y];try discriminate;cbn [load one];lia. Qed.
Theorem from_tables h s goal cap offers prices :
  table s prices goal offers=true ->
  covers h s cap offers prices ->
  goal+s<=cap+2*tree_size h+4 ->
  forall ms,legal (tree_size (S h)) (heap_kids (tree_size (S h))) s empty ms ->
    run empty ms 0=true -> goal<=length ms.
Proof.
 intros checked covered cutoff ms legal_moves hit.
 destruct (le_dec goal (length ms));[assumption|].
 destruct (picture_path _ _ _ _ legal_moves ltac:(unfold held;rewrite filter_empty;lia))
   as [w path].
 rewrite <-(roots (S h) 0) in hit.
 destruct (split_at_root s (view h 1 empty) (view h 2 empty) _ _ _ path hit)
   as (l&r&t&u&xs&ys&lx&ry&left&right&room&clock&inter).
 pose proof (branch_floor _ _ _ _ _ _ lx left) as L.
 pose proof (branch_floor _ _ _ _ _ _ ry right) as R.
 pose proof (nonempty _ left). pose proof (nonempty _ right).
 destruct (covered _ _ _ _ lx left ltac:(lia) ltac:(lia)) as [lp [p [ip [fp shortp]]]].
 destruct (covered _ _ _ _ ry right ltac:(lia) ltac:(lia)) as [rp [q [iq [fq shortq]]]].
 pose proof (table_sound _ _ _ _ _ _ _ _ _ _ _ _ checked ip iq inter lp rp fp fq shortp shortq room).
 lia.
Qed.
Theorem conditional11 : covers 5 11 251 Replay11.offers Replay11.prices ->
 forall ms,legal 127 (heap_kids 127) 11 empty ms -> run empty ms 0=true -> 369<=length ms.
Proof. intro rows. apply (from_tables 5 _ _ _ _ _ Replay11.passes rows). cbv;auto. Qed.
Theorem conditional12 : covers 5 12 227 Replay12.offers Replay12.prices ->
 forall ms,legal 127 (heap_kids 127) 12 empty ms -> run empty ms 0=true -> 344<=length ms.
Proof. intro rows. apply (from_tables 5 _ _ _ _ _ Replay12.passes rows). cbv;auto. Qed.
Print Assumptions conditional11.
Print Assumptions conditional12.
