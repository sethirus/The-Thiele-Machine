(* Compare two offers without identifying either quoted final count with
   the true one. A price for a limit list applies only at its own length. *)
From Coq Require Import List Arith Bool Lia.
Require Import Weave Supply Offers Drawer.
Import ListNotations.

Section Pair.
Variable s:nat.
Definition high (xs:list nat) i := entry xs (S i).
Definition obey (xs p:list nat) :=
  forall i,i<length p -> high xs i<=nth i p 0.
Fixpoint limit (p:list nat) start j :=
  match p with
  | []=>s
  | x::rest=>min (if s <? x+j then s-start else s) (limit rest (S start) j)
  end.
Definition caps p n:=map (limit p 1) (seq 1 n).

Lemma side xs ys : weave s xs ys -> forall i,high xs i<=s.
Proof.
  intros w i. unfold high,entry.
  pose proof (largest xs (S i)) as m. destruct (seen xs (S i));[|lia].
  destruct (proj1 (covered w) _ (member (proj1 m))) as [z [_ h]]. lia.
Qed.
Lemma partner xs ys p start j : weave s xs ys -> S j<=s -> 0<start ->
  (forall i,nth i p 0<=entry ys (start+i)) ->
  high xs j<=limit p start (S j).
Proof.
  intros w room. pose proof (side _ _ w j) as cap.
  induction p as [|x u ih] in start|-*;intros begin fits;[exact cap|].
  cbn [limit]. apply Nat.min_glb.
  - destruct (s <? x+S j) eqn:b;[apply Nat.ltb_lt in b|auto].
    specialize (fits 0). rewrite Nat.add_0_r in fits. cbn [nth] in fits.
    pose proof (largest ys start) as my. unfold entry in fits.
    destruct (seen ys start) as [v|];[|lia].
    unfold high,entry. pose proof (largest xs (S j)) as mx.
    destruct (seen xs (S j)) as [a|];[|lia].
    pose proof (forward w (proj1 mx) (proj1 my)). lia.
  - apply ih;[lia|]. intros i. replace (S start+i) with (start+S i) by lia.
    apply (fits (S i)).
Qed.
Lemma cap_ok xs ys q n t :
  weave s xs ys -> n<=s -> fits q t ys -> obey xs (caps (snd q) n).
Proof.
  intros w room [_ fit] j less. unfold caps in *.
  rewrite map_length,seq_length in less.
  rewrite nth_indep with (d':=limit (snd q) 1 0) by (rewrite map_length,seq_length;auto).
  rewrite map_nth,seq_nth by auto. apply (partner xs ys);auto;lia.
Qed.
Lemma cap_count p n : length (caps p n)=n.
Proof. unfold caps;now rewrite map_length,seq_length. Qed.
Definition cheaper (p q:ticket) :=
  forallb (fun i=>nth i (snd p) 0 <=? nth i (caps (snd q) (length (snd p))) 0)
    (seq 0 (length (snd p))).
Theorem filter_ok xs ys p q t u :
  weave s xs ys -> fits p t xs -> fits q u ys -> length (snd p)<=s ->
  cheaper p q=true.
Proof.
  intros w [_ a] b count. unfold cheaper. apply forallb_forall.
  intros i hi. apply in_seq in hi. apply Nat.leb_le. eapply Nat.le_trans;[apply a|].
  apply (cap_ok xs ys q _ u w count b). rewrite cap_count. lia.
Qed.

Definition trim p i n :=
  map (fun a=>if i<=?a then min (nth a p 0) n else nth a p 0) (seq 0 (length p)).
Lemma trim_count p i n : length (trim p i n)=length p.
Proof. unfold trim;now rewrite map_length,seq_length. Qed.
Lemma trim_cap xs p i n :
  obey xs p -> cap_from (S i) n xs -> obey xs (trim p i n).
Proof.
  intros pay bound j h. rewrite trim_count in h. unfold trim.
  set (f:=fun a=>if i<=?a then min (nth a p 0) n else nth a p 0).
  rewrite nth_indep with (d':=f 0) by (rewrite map_length,seq_length;auto).
  rewrite map_nth,seq_nth by auto. unfold f. specialize (pay _ h).
  destruct (i<=?0+j) eqn:cmp;[|exact pay].
  apply Nat.min_glb;[exact pay|]. apply Nat.leb_le in cmp.
  unfold high,entry. pose proof (largest xs (S j)) as e.
  destruct (seen xs (S j)) as [a|];[exact (bound (S j) a ltac:(lia) (proj1 e))|lia].
Qed.

(* Price includes any independently proved floor, including zero.
   A rejected quote is never used to build a walk. *)
Variable price:list nat->nat.
Inductive proof :=
| quote
| fork (i j:nat) (left right:proof).
Fixpoint test target tree p q t u :=
  let a:=max t (price p) in
  let b:=max u (price q) in
  match tree with
  | quote=>target<=?a+b+1
  | fork i j l r=>test target l (trim p i (s-S j)) q a b &&
                     test target r p (trim q j (s-S i)) a b
  end.
Definition priced xs n t := forall p, length p=n -> obey xs p -> price p<=t.
Theorem split_sound target xs ys x y n m tree :
  weave s xs ys -> priced xs n x -> priced ys m y ->
  forall p q t u, length p=n -> length q=m -> obey xs p -> obey ys q ->
  t<=x -> u<=y -> test target tree p q t u=true -> target<=x+y+1.
Proof.
  intros w l r. induction tree as [|i j a ia b ib];
    intros p q t u nx my px qy tx uy checked;
    pose proof (l _ nx px);pose proof (r _ my qy);cbn [test] in checked.
  - apply Nat.leb_le in checked;lia.
  - apply andb_true_iff in checked as [left right].
    destruct (two_choices s xs ys (S i) (S j) w) as [lean|lean].
    + apply (ia (trim p i (s-S j)) q (max t (price p)) (max u (price q)));[rewrite trim_count;exact nx|exact my|apply trim_cap;auto|exact qy| | |exact left];lia.
    + apply (ib p (trim q j (s-S i)) (max t (price p)) (max u (price q)));[exact nx|rewrite trim_count;exact my|exact px|apply trim_cap;auto| | |exact right];lia.
Qed.

Definition compare target (tree:nat->nat->proof) (p q:ticket) :=
  let t:=fst p in let u:=fst q in
  (target<=?t+u+1) || negb (cheaper p q) ||
  forallb (fun n=>forallb (fun m=>
    if s<=?n+m then true else test target (tree n m) (caps (snd q) n) (caps (snd p) m) t u)
      (seq (length (snd q)) (s-length (snd q))))
    (seq (length (snd p)) (s-length (snd p))).
Theorem pair_sound target xs ys x y n m tree p q :
  weave s xs ys -> priced xs n x -> priced ys m y ->
  fits p x xs -> fits q y ys -> length (snd p)<=n -> length (snd q)<=m ->
  n+m<s -> compare target tree p q=true -> target<=x+y+1.
Proof.
  intros w l r left right nx my total c. unfold compare in c.
  rewrite (filter_ok _ _ _ _ _ _ w left right ltac:(lia)) in c.
  pose proof (proj1 left). pose proof (proj1 right).
  apply orb_true_iff in c as [short|both].
  - apply orb_true_iff in short as [h|h];[apply Nat.leb_le in h;lia|discriminate].
  - apply forallb_forall with (x:=n) in both;[|apply in_seq;lia].
    apply forallb_forall with (x:=m) in both;[|apply in_seq;lia].
    destruct (s<=?n+m) eqn:big;[apply Nat.leb_le in big;lia|rename both into pair].
    eapply (split_sound _ _ _ _ _ _ _ (tree n m) w l r);
      [apply cap_count|apply cap_count|eapply cap_ok;[exact w|lia|exact right]|
       eapply cap_ok;[apply swap;exact w|lia|exact left]|exact (proj1 left)|exact (proj1 right)|exact pair].
Qed.
End Pair.
Print Assumptions filter_ok.
Print Assumptions split_sound.
Print Assumptions pair_sound.

(* Only the tree builder uses this greedy rule. The proof checker
   accepts any two branches whose terminal prices actually suffice. *)
Definition conflict s (p q:list nat) :=
  find (fun ij=>let '(i,j):=ij in
    (s <? nth i p 0 + S j) && (s <? nth j q 0 + S i))
    (list_prod (seq 0 (length p)) (seq 0 (length q))).
Fixpoint lookup (a:list ticket) (p:list nat) :=
  match a with
  | []=>0
  | (t,u)::r=>if list_eq_dec Nat.eq_dec p u then t else lookup r p
  end.
Fixpoint plan s a target t u (fuel:nat) p q :=
  let x:=max t (lookup a p) in let y:=max u (lookup a q) in
  if target<=?x+y+1 then quote else
  match fuel with
  | 0 => quote
  | S k => match conflict s p q with
           | None=>quote
           | Some (i,j)=>fork i j (plan s a target x y k (trim p i (s-S j)) q)
                                   (plan s a target x y k p (trim q j (s-S i)))
           end
  end.
Definition accepts s a target (p q:ticket) :=
  if s<=?length (snd p)+length (snd q) then true
  else if target<=?fst p+fst q+1 then true
  else if cheaper s p q then
    compare s (lookup a) target
      (fun n m=>plan s a target (fst p) (fst q) 12 (caps s (snd q) n) (caps s (snd p) m)) p q
  else true.
Definition table s a target offers :=
  forallb (fun p=>forallb (accepts s a target p) offers) offers.
Theorem table_sound s a target offers xs ys x y n m p q :
  table s a target offers=true -> In p offers -> In q offers ->
  weave s xs ys -> priced (lookup a) xs n x -> priced (lookup a) ys m y ->
  fits p x xs -> fits q y ys -> length (snd p)<=n -> length (snd q)<=m ->
  n+m<s -> target<=x+y+1.
Proof.
  intros replay in_p in_q w fx fy left right nx my ends.
  unfold table in replay.
  apply forallb_forall with (x:=p) in replay;auto.
  apply forallb_forall with (x:=q) in replay;auto.
  unfold accepts in replay.
  rewrite (proj2 (Nat.leb_gt s (length (snd p)+length (snd q))) ltac:(lia)) in replay.
  destruct (target<=?fst p+fst q+1) eqn:early.
  - apply Nat.leb_le in early. destruct left,right. lia.
  - rewrite (filter_ok s _ _ _ _ _ _ w left right ltac:(lia)) in replay.
    exact (pair_sound s _ _ _ _ _ _ _ _ _ _ _ w fx fy left right nx my ends replay).
Qed.
Print Assumptions table_sound.
