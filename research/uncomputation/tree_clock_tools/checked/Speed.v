(* A fused fold over child pairs. Short-circuit the comparisons in the
   bytecode evaluator and keep only the live frontier during the fold. *)
From Coq Require Import Arith Lia List Bool.
Require Import Finish Corners Packed Totals.
Import ListNotations.
Fixpoint any {A} (f:A->bool) l :=
 match l with []=>false | x::xs=>if f x then true else any f xs end.
Fixpoint every {A} (f:A->bool) l :=
 match l with []=>true | x::xs=>if f x then every f xs else false end.
Lemma any_ok {A} (f:A->bool) l : any f l=existsb f l.
Proof. induction l;simpl;[auto|]. rewrite IHl. destruct (f a);auto. Qed.
Lemma every_ok {A} (f:A->bool) l : every f l=forallb f l.
Proof. induction l;simpl;[auto|]. rewrite IHl. destruct (f a);auto. Qed.

Definition beats a b :=
 let p:=load_now a in let q:=load_now b in
 if held p <=? held q then
 if kept p <=? kept q then
 if Bool.eqb (same_kind p) (same_kind q) then
 every (fun d=>any (covers_dot d) (highs b)) (highs a)
 else false else false else false.
Lemma beats_ok a b : beats a b=prefer_row a b.
Proof.
 unfold beats,prefer_row,included. rewrite every_ok.
 cut (forall l,forallb (fun d=>any (covers_dot d) (highs b)) l =
               forallb (fun d=>existsb (covers_dot d) (highs b)) l).
 - intro H;rewrite H. destruct (held (load_now a) <=? held (load_now b)), (kept (load_now a) <=? kept (load_now b)), (Bool.eqb (same_kind (load_now a)) (same_kind (load_now b)));auto.
 - induction l;[auto|]. simpl;rewrite any_ok,IHl;auto.
Qed.

Definition insert cap a l :=
 if under cap (highs a) then
 if any (fun b=>beats b a) l then l else a::filter (fun b=>negb (beats a b)) l
 else l.
Lemma insert_ok cap a l : insert cap a l=if under cap (highs a) then place a l else l.
Proof.
 unfold insert,place. rewrite any_ok.
 assert (E:forall xs,existsb (fun b=>beats b a) xs=existsb (fun b=>prefer_row b a) xs).
 { induction xs;[auto|]. simpl;rewrite beats_ok,IHxs;auto. }
 assert (F:forall xs,filter (fun b=>negb (beats a b)) xs=filter (fun b=>negb (prefer_row a b)) xs).
 { induction xs;[auto|]. simpl;rewrite beats_ok,IHxs;auto. }
 rewrite E,F;auto.
Qed.
Definition batch cap l :=
 fold_right (fun a rest=>fold_right (fun b acc=>
   insert cap (put_top false a b) (insert cap (put_top true a b) acc)) rest l) [] l.
Lemma batch_ok cap l : batch cap l=reduce (filter (fun r=>under cap (highs r)) (candidates l)).
Proof.
 unfold batch,reduce,candidates.
 assert (E:forall a xs rest,
  fold_right (fun b acc=>insert cap (put_top false a b) (insert cap (put_top true a b) acc)) rest xs =
  fold_right place rest (filter (fun r=>under cap (highs r))
     (flat_map (fun b=>[put_top false a b;put_top true a b]) xs))).
 { intros a xs rest;induction xs as [|b xs IH];[auto|].
   cbn [fold_right flat_map app filter]. rewrite !insert_ok,IH.
   destruct (under cap (highs (put_top false a b))), (under cap (highs (put_top true a b)));auto. }
 generalize l at 2 4. intro xs. induction xs as [|a xs IH];[auto|].
 cbn [fold_right flat_map]. rewrite filter_app,fold_right_app,E,IH. reflexivity.
Qed.
Fixpoint build cap h :=
 match h with 0=>[leaf_row 0;leaf_row 1]|S m=>batch cap (build cap m) end.
Lemma build_ok cap h : build cap h=packed cap h.
Proof. induction h;[auto|]. cbn [build packed];rewrite IHh,batch_ok;auto. Qed.

Definition fits spare s a b :=
 if same_kind (load_now a) then
 if same_kind (load_now b) then
 if top (load_now a) (load_now b)<=?s then
 every (fun p=>snd p+spare<=?s) (interleave a b)
 else false else false else false.
Lemma fits_ok spare s a b : fits spare s a b=try_pair spare s a b.
Proof.
 unfold fits,try_pair. rewrite every_ok.
 destruct (same_kind (load_now a)), (same_kind (load_now b)),
          (top (load_now a) (load_now b)<=?s);auto.
Qed.
Definition test l spare s := any (fun a=>any (fits spare s a) l) l.
Lemma test_ok l spare s :
 test l spare s=existsb (fun a=>existsb (try_pair spare s a) l) l.
Proof.
 unfold test. rewrite any_ok.
 assert (E:forall a xs,any (fits spare s a) xs=existsb (try_pair spare s a) xs).
 { intros a xs;rewrite any_ok. induction xs;[auto|]. simpl;rewrite fits_ok,IHxs;auto. }
 generalize l at 2 4. intro xs. induction xs;[auto|];simpl;rewrite E,IHxs;auto.
Qed.
Definition quick cap h r c :=
 let l:=build cap h in
 (test l 0 r && negb (test l 0 (pred r))) &&
 (test l 1 c && negb (test l 1 (pred c))).
Theorem quick_ok cap h r c : quick cap h r c=both cap h r c.
Proof. unfold quick,both,boundary. rewrite build_ok,!test_ok;auto. Qed.
Print Assumptions quick_ok.
