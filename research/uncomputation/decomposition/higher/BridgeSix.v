(** Just before the last allowance is used, the upper seventeen places
    are blank. Try both outcomes of folding the last lift. *)
From Coq Require Import List Arith Bool Lia.
Require Import ch22_toll Shared StepProof SixStrip SixLaw SixForward StripLock Footprint Carry Rule Two Double.
Import ListNotations TriangleFive.

Lemma same a xs : change a xs xs.
Proof. induction xs;constructor;auto. Qed.
Lemma drops C v xs : NoDup xs -> In v C ->
 change true (flags C xs) (flags (del v C) xs).
Proof.
 intros N V;induction N as [|x xs no N IH];[constructor|].
 cbn [flags map]. destruct (Nat.eq_dec x v) as [->|other].
 - rewrite (proj2 (memb_spec _ _) V).
   assert (X:memb v (del v C)=false) by (apply memb_false;intro A;apply in_del in A;tauto).
   rewrite X. change (change true (true::flags C xs) (false::flags (del v C) xs)).
   rewrite (outside_on xs _ _ v no (lift_member C v)). apply drop,same.
 - rewrite (lift_member C v x other);apply unchanged;exact IH.
Qed.

Lemma read_blanks n j t : dense j t ->
 dense (n+j) (Nat.iter n (edge false) t) /\
 forall bs, reads j (repeat false n++bs) t=reads (n+j) bs (Nat.iter n (edge false) t).
Proof.
 revert j t;induction n as [|n IH];intros j t H;[split;auto|].
 destruct (next _ _ false H) as [J D].
 assert (advance:forall n t,Nat.iter (S n) (edge false) t=Nat.iter n (edge false) (edge false t))
  by (intros k;induction k;intro x;[auto|exact (f_equal (edge false) (IHk x))]).
 rewrite advance;replace (S n+j) with (n+S j) by lia.
 destruct (IH (S j) _ D) as [K L]. split;auto.
 intros bs;cbn [repeat app reads];rewrite J;apply L.
Qed.
Lemma blanks17 C : bounded 147 C ->
 flags C line=repeat false 17++firstn 47 (flags C cells).
Proof.
 intro B. change (flags C (rev (seq 147 17)++rev (seq 100 47))=repeat false 17++firstn 47 (flags C cells)).
 unfold flags. rewrite map_app. f_equal.
 - remember (rev (seq 147 17)) as xs. replace 17 with (length xs) at 1 by (subst;rewrite rev_length,seq_length;auto).
   assert (A:forall x, In x xs -> 147<=x).
   { subst xs;intros x;rewrite <-in_rev,in_seq;lia. }
   clear Heqxs;induction xs as [|x xs IH];[reflexivity|].
   cbn [map length repeat];assert (M:memb x C=false) by
    (apply memb_false;intro I;pose proof (B _ I);pose proof (A x (or_introl eq_refl));lia).
   rewrite M,IH;[auto|intros y Y;apply A;right;auto].
Qed.
Lemma clear_foot C : erase_head 47 (flags C cells)=flags (bottom C) cells.
Proof. rewrite footprint_flags;reflexivity. Qed.

Lemma cells_len : length cells=62. Proof. reflexivity. Qed.
Lemma d6 : dense 0 two6. Proof. unfold two6;exact (proj1 (Six.checked _ _ _ six_ok)). Qed.
Lemma d0 : dense 0 two0. Proof. unfold two0;exact (proj1 (checked _ _ _ ok0)). Qed.
Local Opaque cells line two6 two0.
Lemma combine C D t : dense 0 t -> admits t C -> length C<=7 ->
 bounded 147 D -> change true (flags C cells) (flags D cells) ->
 inspect 62 47 7 true t (Nat.iter 17 (edge false) two6) two0=true ->
 fits D \/ SixForward.safe D.
Proof.
 intros A H size U G test.
 assert (density:dense 0 two6) by exact d6.
 destruct (read_blanks 17 0 two6 density) as [K L].
 unfold fits,SixForward.safe,admits in *.
 rewrite (blanks17 D U). rewrite (L (firstn 47 (flags D cells))). rewrite <- (clear_foot D).
 pose proof (flags_space _ distinct C).
 assert (Z:dense 0 two0) by exact d0.
 apply (inspect_ok _ _ _ G 47 0 (17+0) 7 _ _ _ A K Z ltac:(lia));[|exact H].
 unfold flags;rewrite map_length,cells_len;exact test.
Qed.
