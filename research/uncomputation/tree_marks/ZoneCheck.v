(* Check a proposed list of group lower bounds without trusting the
   program that made the list. Every possible pairing must be covered. *)
From Coq Require Import Arith Lia List Bool.
Require Import Zones Gap ch22_toll.
Import ListNotations.
Record cell := row { marks:nat; size_up:nat; cost:nat }.
Definition table := list cell.
Section Review.
Variables s budget:nat.
Definition dominates (l:table) a k x :=
 exists y, In y l /\ marks y=a /\ size_up y=k /\ cost y<=x.
Definition check (l:table) a k x :=
 if budget <? a then true else
 existsb (fun y=> (marks y =? a) && (size_up y =? k) && (cost y <=? x)) l.
Definition below d (l:table) :=
 forall a k x, menu s d a k x -> a<=budget -> dominates l a k x.

Lemma checked l a k x : check l a k x=true -> a<=budget -> dominates l a k x.
Proof.
 unfold check. destruct (budget <? a) eqn:E.
 - apply Nat.ltb_lt in E;lia.
 - rewrite existsb_exists. intros (y&I&H) _.
   rewrite !andb_true_iff,!Nat.eqb_eq,Nat.leb_le in H. exists y;tauto.
Qed.

Definition pair (l:table) p q :=
 let a:=marks p+marks q in let k:=1+size_up p+size_up q in
 let x:=cost p+cost q in
 check l a k x && check l (1+a) 1 (x+(k-s)).
Definition both (l:table) f :=
 forallb (fun p=>forallb (f p) l) l.
Lemma all_pairs l f : both l f=true ->
 forall p q, In p l -> In q l -> f p q=true.
Proof.
 unfold both. rewrite forallb_forall.
 intros A p q P Q. specialize (A p P). rewrite forallb_forall in A. auto.
Qed.

Lemma next d l r : below d l -> both l (pair r)=true -> below (S d) r.
Proof.
 intros L C a k x M W.
 assert (A:forall i j u v b c, menu s d i u b -> menu s d j v c -> i+j<=budget ->
   dominates r (i+j) (1+u+v) (b+c) /\
   (1+i+j<=budget -> dominates r (1+i+j) 1 (b+c+(1+u+v-s)))).
 { intros i j u v b c P Q D.
   destruct (L _ _ _ P ltac:(lia)) as [p [I [J [K U]]]].
   destruct (L _ _ _ Q ltac:(lia)) as [q [F [G [H V]]]].
   pose proof (all_pairs _ _ C p q I F) as T.
   unfold pair in T. rewrite andb_true_iff,J,K,G,H in T.
   destruct T as [X Y]. split.
   - destruct (checked _ _ _ _ X D) as (z&B&E&W1&W2).
     exists z;repeat split;auto;lia.
   - intro O. destruct (checked _ _ _ _ Y ltac:(lia)) as (z&B&E&W1&W2).
     exists z;repeat split;auto;lia. }
 inversion M;subst.
 - apply A;auto.
 - eapply A;eauto;lia.
Qed.

Definition layers (ls:list table) : table :=
 match ls with [] => [row 0 1 0] | l::_=>l end.
Fixpoint verified ls :=
 match ls with []=>true | l::tail=>verified tail && both (layers tail) (pair l) end.
Lemma verified_ok ls : verified ls=true -> below (length ls) (layers ls).
Proof.
 induction ls as [|l tail IH].
 - intros _ a k x M B. inversion M;subst. exists (row 0 1 0);simpl;auto.
 - cbn [verified]. rewrite andb_true_iff. intros [T V]. apply next with (l:=layers tail);auto.
Qed.

Definition final (xs:list nat) p q :=
 let a:=marks p+marks q in
 if budget <? a then true else
 nth a xs 0 <=? cost p+cost q+(1+size_up p+size_up q-s).
Definition valid ls xs := verified ls && both (layers ls) (final xs).
Theorem valid_ok ls xs : 1<=s -> valid ls xs=true ->
 forall m z, m<=budget ->
 (forall a,a<=m -> z<=nth a xs 0) -> bound s (S (length ls)) m z.
Proof.
 unfold valid. rewrite andb_true_iff. intros R [V B] m z M Z.
 apply combine;[auto|]. intros a b i j x y P Q D.
 destruct (verified_ok _ V _ _ _ P ltac:(lia)) as (p&I&J&K&U).
 destruct (verified_ok _ V _ _ _ Q ltac:(lia)) as (q&F&G&H&W).
 pose proof (all_pairs _ _ B p q I F) as T.
 unfold final in T. rewrite J,K,G,H in T.
 destruct (budget <? a+b) eqn:E;[apply Nat.ltb_lt in E;lia|].
 apply Nat.leb_le in T. specialize (Z _ D). lia.
Qed.
End Review.
Print Assumptions valid_ok.

Fixpoint descending (xs:list nat) :=
 match xs with
 | []=>true
 | b::ys=>forallb (fun y=>y<=?b) ys && descending ys
 end.
Lemma compare xs m a : descending xs=true -> a<=m -> nth m xs 0<=nth a xs 0.
Proof.
 revert m a. induction xs as [|b ys IH]; intros m a D A.
 - destruct m,a;simpl;lia.
 - cbn [descending] in D. rewrite andb_true_iff,forallb_forall in D.
   destruct D as [F G]. destruct m,a;try lia;cbn [nth];try lia.
   + destruct (lt_dec m (length ys)).
     * apply Nat.leb_le. apply F. apply nth_In;auto.
     * rewrite nth_overflow;lia.
   + apply IH;auto;lia.
Qed.

Definition certified h s budget ls xs :=
 (length xs=?S budget) && (S (length ls)=?h) && (1<=?s) &&
 descending xs && valid s budget ls xs.

Theorem result h s budget ls xs : certified h s budget ls xs=true ->
 forall m w, m<=budget -> gplay (tpreds h) s [] w m [1] ->
 2*(2^(S h)-1)-1 + 2*nth m xs 0 <= length w.
Proof.
 unfold certified. rewrite !andb_true_iff,!Nat.eqb_eq,Nat.leb_le.
 intros [[[[_ H] R] D] V] m w M P. subst h. apply (tree_gap _ _ _ _ P).
 apply (valid_ok _ _ _ _ R V m _ M). intros. apply compare;auto.
Qed.
Print Assumptions result.
