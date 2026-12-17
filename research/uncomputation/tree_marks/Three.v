(* Two marks still leave a group as large as an entire child.
   At sufficiently large stocks this is an exact time bound. *)
From Coq Require Import Arith Lia List.
Require Import ch22_toll Gap Zones.
Import ListNotations.
Module Three.
Lemma whole s d m k x : menu s d m k x -> m=0 -> k+1=2^S d.
Proof.
 induction 1;intro E;[auto| |lia].
 specialize (IHmenu1 ltac:(lia)). specialize (IHmenu2 ltac:(lia)).
 rewrite Nat.pow_succ_r by lia;lia.
Qed.

Lemma once s d m k x : menu s d m k x -> m<=1 ->
 2^S d<=x+s+1 \/ 2^d<=k.
Proof.
 intro R;destruct R;intro E.
 - right;auto.
 - right. destruct (Nat.eq_dec a 0) as [Y|N].
   + pose proof (whole _ _ _ _ _ R1 Y);lia.
   + pose proof (whole _ _ _ _ _ R2 ltac:(lia));lia.
 - left. pose proof (whole _ _ _ _ _ R1 ltac:(lia)).
   pose proof (whole _ _ _ _ _ R2 ltac:(lia)).
   rewrite Nat.pow_succ_r by lia;lia.
Qed.
Lemma two s d : 1<=s -> bound s (S d) 2 (2^(S d)-1-s).
Proof.
 intro A;apply combine;[auto|].
 intros a b i j x y L R B.
 destruct (Nat.eq_dec a 0) as [P|P];[pose proof (whole _ _ _ _ _ L P);lia|].
 destruct (Nat.eq_dec b 0) as [Q|Q];[pose proof (whole _ _ _ _ _ R Q);lia|].
 destruct (once _ _ _ _ _ L ltac:(lia));[lia|].
 destruct (once _ _ _ _ _ R ltac:(lia));[lia|].
 rewrite Nat.pow_succ_r by lia;lia.
Qed.
Theorem two_marks s d w m : 1<=s -> m<=2 ->
 gplay (tpreds (S d)) s [] w m [1] ->
 2*(2^(S (S d))-1)-1+2*(2^(S d)-1-s)<=length w.
Proof.
 intros A B P. apply (tree_gap _ _ _ _ P).
 intros a k x R Q;exact (two _ _ A _ _ _ R ltac:(lia)).
Qed.

(* A one-mark child either closed a whole subtree or leaves
   its own root, one cut and an untouched half at the turn. *)
Lemma shell s d m k x : menu s (S d) m k x -> m<=1 ->
 2^S (S d)<=x+s+1 \/ 2^S d+1<=k.
Proof.
 intros R E; inversion R as [|? a b i j u v H H0|? a b i j u v H H0];subst.
 - right. assert (P:forall a i x,menu s d a i x -> 1<=i).
   { intros a' i' x' G; inversion G;lia. }
   destruct (Nat.eq_dec a 0) as [Y|N].
   + pose proof (whole _ _ _ _ _ H Y). pose proof (P _ _ _ H0);lia.
   + pose proof (whole _ _ _ _ _ H0 ltac:(lia)). pose proof (P _ _ _ H);lia.
 - left. pose proof (whole _ _ _ _ _ H ltac:(lia)).
   pose proof (whole _ _ _ _ _ H0 ltac:(lia)).
   rewrite Nat.pow_succ_r by lia;lia.
Qed.

Lemma third s d : 4<=2^S d -> 1<=s ->
 bound s (S (S d)) 3 (2^S d+3-s).
Proof.
 intros K A;apply combine;[auto|].
 intros a b i j x y L R B.
 assert (P:forall a i x,menu s (S d) a i x -> 1<=i).
 { intros a' i' x' G; inversion G;lia. }
 pose proof (P _ _ _ L);pose proof (P _ _ _ R).
 destruct (le_gt_dec a 1).
 - destruct (shell _ _ _ _ _ L ltac:(lia));[repeat rewrite Nat.pow_succ_r in * by lia;lia|lia].
 - destruct (shell _ _ _ _ _ R ltac:(lia));[repeat rewrite Nat.pow_succ_r in * by lia;lia|lia].
Qed.

Lemma both s d : 4<=2^S d -> 2^S d+1<=s ->
 bound s (S (S d)) 2 ((2^S (S d)-1-s)+(2^S d+3-s)).
Proof.
 intros K A;apply combine;[lia|].
 intros a b i j x y L R B.
 assert (P:forall a i x,menu s (S d) a i x -> 1<=i).
 { intros a' i' x' G; inversion G;lia. }
 pose proof (P _ _ _ L);pose proof (P _ _ _ R).
 destruct (Nat.eq_dec a 0) as [U|U].
 - pose proof (whole _ _ _ _ _ L U);repeat rewrite Nat.pow_succ_r in * by lia;lia.
 - destruct (Nat.eq_dec b 0) as [V|V].
   + pose proof (whole _ _ _ _ _ R V);repeat rewrite Nat.pow_succ_r in * by lia;lia.
   + destruct (shell _ _ _ _ _ L ltac:(lia)),(shell _ _ _ _ _ R ltac:(lia));
     repeat rewrite Nat.pow_succ_r in * by lia;lia.
Qed.

Definition extra b s e :=
 match e with
 | 0 => 4*b-1-s
 | 1 => Nat.max (4*b-2*s) (2*b+1-s)
 | 2 => (2*b-1-s)+(b+3-s)
 | 3 => b+3-s
 | _ => 0
 end.
Lemma zero s h : bound s h 0 (2^S h-1-s).
Proof. intros a k x R E. pose proof (whole _ _ _ _ _ R ltac:(lia));lia. Qed.
Theorem lower d s w m e : 4<=2^S d -> 2^S d+1<=s -> m<=e ->
 gplay (tpreds (S (S d))) s [] w m [1] ->
 2*(2^(S (S (S d)))-1)-1+2*extra (2^S d) s e <=length w.
Proof.
 intros B A M P. destruct e as [|[|[|[|e]]]];cbn [extra].
 - replace m with 0 in * by lia. pose proof (tree_gap _ _ _ _ P _ (zero s (S (S d)))).
   repeat rewrite Nat.pow_succ_r in * by lia;lia.
 - pose proof (complete_tree (S d) s w m P M) as Q. cbv zeta in Q.
   repeat rewrite Nat.pow_succ_r in * by lia;lia.
 - apply (tree_gap _ _ _ _ P). intros a k x R C.
   pose proof (both s d B A a k x R ltac:(lia)).
   repeat rewrite Nat.pow_succ_r in * by lia;lia.
 - apply (tree_gap _ _ _ _ P). intros a k x R C.
   exact (third s d B ltac:(lia) a k x R ltac:(lia)).
 - apply (tree_gap _ _ _ _ P);intros a k x R C;lia.
Qed.

Theorem diminishing b s e : 4<=b -> b+1<=s ->
 extra b s (S e)+extra b s (S e)<=extra b s e + extra b s (S (S e)).
Proof. intros;destruct e as [|[|[|[|e]]]];cbn [extra];lia. Qed.
End Three.
Print Assumptions Three.two_marks.
Print Assumptions Three.lower.
Print Assumptions Three.diminishing.
