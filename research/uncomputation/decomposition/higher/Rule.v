From Coq Require Import List Arith Bool Lia.
Require Import ch22_toll Shared SixStrip Carry.
Import ListNotations TriangleFive.
Lemma descend w n budget fresh s t f x y r a :
 inspect (S w) n budget fresh s t f=true ->
 (x=true -> S r=budget) -> (x=false -> r=budget) ->
 ((x=y /\ fresh=a) \/ (x=true /\ y=false /\ fresh=true /\ a=false)) ->
 inspect w (Nat.pred n) r a (edge x s) (if n then t else edge y t) (edge (if n then y else false) f)=true.
Proof.
 destruct s as [[]|],t as [[]|],f as [[]|];try (intros;destruct n,x,y,w;cbn [edge];repeat match goal with |- context [inspect _ _ _ _ ?s ?t ?f] => first [is_var s;destruct s as [[]|]|is_var t;destruct t as [[]|]|is_var f;destruct f as [[]|]] end;reflexivity).
 all:intros A P L K;cbn [inspect] in A;apply andb_true_iff in A as [lo hi].
 all:destruct K as [[<- <-]|[-> [-> [-> ->]]]].
 all:try (destruct x;[rewrite <- (P eq_refl) in hi;apply andb_true_iff in hi;tauto|rewrite L by auto;exact lo]).
 all:rewrite <- (P eq_refl) in hi;apply andb_true_iff in hi;exact (proj2 hi).
Qed.
Lemma inspect_ok a xs ys : change a xs ys -> forall n i j r s t f,
 dense i s -> dense j t -> dense i f -> occupied xs<=r ->
 inspect (length xs) n r a s t f=true -> reads i xs s=true ->
 reads j (firstn n ys) t=true \/ reads i (erase_head n ys) f=true.
Proof.
 induction 1 as [a|a x u v P IH|u v P IH];intros n i j r s t f S0 T F size test accept.
 - destruct n,s as [[]|],t as [[]|],f as [[]|];cbn in *;intuition discriminate.
 - destruct (next _ _ x S0) as [A B].
   cbn [reads] in accept;rewrite A in accept.
   assert (K:x=true -> S (r-1)=r) by (intros ->;cbn in size;lia).
   destruct n as [|n].
   + destruct (next _ _ x F) as [C D].
     cbn [erase_head reads];rewrite C.
     eapply (IH 0 (S i) j (if x then r-1 else r));[exact B|exact T|exact D|destruct x;cbn in size;lia| |exact accept].
     exact (descend _ _ _ _ _ _ _ x x (if x then r-1 else r) a test ltac:(intros ->;auto) ltac:(intros ->;auto) (or_introl (conj eq_refl eq_refl))).
   + destruct (next _ _ false F) as [C D], (next _ _ x T) as [E G].
     cbn [firstn erase_head reads];rewrite C,E.
     eapply (IH n (S i) (S j) (if x then r-1 else r));[exact B|exact G|exact D|destruct x;cbn in size;lia| |exact accept].
     exact (descend _ _ _ _ _ _ _ x x (if x then r-1 else r) a test ltac:(intros ->;auto) ltac:(intros ->;auto) (or_introl (conj eq_refl eq_refl))).
 - destruct (next _ _ true S0) as [A B], (next _ _ false F) as [C D].
   cbn [reads] in accept;rewrite A in accept. cbn [occupied] in size.
   pose proof (descend _ _ _ _ _ _ _ true false (r-1) false test ltac:(lia) ltac:(discriminate) ltac:(tauto || right;auto)) as down.
   destruct n as [|n].
   + cbn [erase_head reads];rewrite C.
     eapply (IH 0 (S i) j (r-1));[exact B|exact T|exact D|lia|exact down|exact accept].
   + destruct (next _ _ false T) as [E G].
     cbn [firstn erase_head reads];rewrite C,E.
     eapply (IH n (S i) (S j) (r-1));[exact B|exact G|exact D|lia|exact down|exact accept].
Qed.
