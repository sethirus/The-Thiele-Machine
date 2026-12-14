(* A price certificate branches on necessary alternatives in the fit test.
   A row carries the offers for BOTH trips together all the way to a leaf. *)
From Coq Require Import List Arith Lia PArith Bool.
Require Import Fold Crossing Join.
Import ListNotations.

Inductive question :=
| Space (k:nat)
| Peak (back:bool) (i j:nat).
Inductive proof_tree :=
| Done
| Ask (q:question) (left right:proof_tree).

Definition select_offer back x z := if back : bool then z else x : ticket.
Definition accept s right (q:question) n x z :=
  match q with
  | Space k => if right : bool then S (S k + n) <=? s else n <=? k
  | Peak back i j =>
      let p:=loads (select_offer back x z) in
      let a:=if right then j else i in
      let b:=if right then i else j in
      (length p <=? a) || (nth a p 0 + S b <=? (if back then s-1 else s))
  end.
Lemma alternative s q n m x y z w :
  S (n+m)<=s -> fit s (loads x) (loads y) -> fit (s-1) (loads z) (loads w) ->
  accept s false q n x z=true \/ accept s true q m y w=true.
Proof.
  intros N F G. destruct q as [k|b i j].
  - cbn [accept]. rewrite !Nat.leb_le. lia.
  - destruct b;cbn [accept select_offer];rewrite !orb_true_iff,!Nat.leb_le;
      [specialize (G i j)|specialize (F i j)];lia.
Qed.

Definition cut_row s right q (r:rates) :=
  let test:=accept s right q (used_here r) in
  match q with
  | Space _ => if test (T 0 []) (T 0 []) then [r] else []
  | Peak false _ _ =>
      [Rate (used_here r) (filter (fun x=>test x (T 0 [])) (outward r)) (home r) 0 0]
  | Peak true _ _ =>
      [Rate (used_here r) (outward r) (filter (fun z=>test (T 0 []) z) (home r)) 0 0]
  end.
Definition restrict s right q := flat_map (cut_row s right q).
Definition has (rs:list rates) n x z := exists r, In r rs /\ used_here r=n /\
    In x (outward r) /\ In z (home r).
Lemma retained s right q rs n x z :
  has rs n x z -> accept s right q n x z=true ->
  has (restrict s right q rs) n x z.
Proof.
  intros (r&I&<-&X&Z) H.
  assert (forall u, In u (cut_row s right q r) -> In u (restrict s right q rs))
    as M by (intros u A;apply in_flat_map;exists r;auto).
  destruct q as [k|[] i j];cbn [cut_row] in M.
  - unfold accept in H,M. rewrite H in M. exists r;split;[apply M;now left|auto].
  - specialize (M _ (or_introl eq_refl)). eexists. split; [exact M|]. simpl.
    repeat split;auto. apply filter_In. auto.
  - specialize (M _ (or_introl eq_refl)). eexists. split; [exact M|]. simpl.
    repeat split;auto. apply filter_In. auto.
Qed.

Fixpoint floor_price bound (rs:list rates) :=
  match rs with
  | []=>bound
  | r::tail=> min (least bound (outward r) + least bound (home r)) (floor_price bound tail)
  end.
Lemma price_ok bound rs n x z :
  has rs n x z -> floor_price bound rs <= cost x + cost z.
Proof.
  intros (r&I&N&X&Z). induction rs as [|a rs IH]; [contradiction|].
  cbn [floor_price]. destruct I as [<-|I].
  - eapply Nat.le_trans;[apply Nat.le_min_l|]. apply Nat.add_le_mono;
      eapply least_ok;eassumption.
  - eapply Nat.le_trans;[apply Nat.le_min_r|]. auto.
Qed.

Fixpoint check s bound tree left right :=
  match tree with
  | Done => bound <=? S (floor_price bound left + floor_price bound right)
  | Ask q a b =>
      if check s bound a (restrict s false q left) right
      then check s bound b left (restrict s true q right) else false
  end.
Theorem tree_ok s bound tree left right n m x y z w :
  check s bound tree left right=true ->
  has left n x z -> has right m y w -> S (n+m)<=s ->
  fit s (loads x) (loads y) -> fit (s-1) (loads z) (loads w) ->
  bound <= S (cost x + cost y) + (cost z + cost w).
Proof.
  revert left right. induction tree as [|q a A b B];intros l r H X Y N F G;cbn [check] in H.
  - apply Nat.leb_le in H. pose proof (price_ok bound _ _ _ _ X).
    pose proof (price_ok bound _ _ _ _ Y). lia.
  - destruct (check s bound a _ _) eqn:D;[|discriminate].
    destruct (alternative s q _ _ _ _ _ _ N F G) as [U|U].
    + exact (A _ _ D (retained _ _ _ _ _ _ _ X U) Y N F G).
    + exact (B _ _ H X (retained _ _ _ _ _ _ _ Y U) N F G).
Qed.

Definition zero := T 0 [].
Definition singles (rs:list rates) :=
  map (fun r=> Rate (used_here r) (outward r) [zero] 0 0) rs.
Lemma present g l s cut i r x z :
  get g i=Some r -> marked r=true ->
  offers l i x -> room s (loads x) -> offers l i z -> room (s-1) (loads z) ->
  has (catalogue s cut g l) (used r) x z.
Proof.
  intros G M (xs&A&B) R (ys&C&D) P.
  rewrite A in C. inversion C;subst ys.
  exists (quote s cut (used r) xs). split.
  - unfold catalogue. eapply listed;[exact G|]. rewrite M,A. now left.
  - cbn [quote used_here outward home]. repeat split;apply chosen;auto.
Qed.
Lemma single g l s cut i r x :
  get g i=Some r -> marked r=true ->
  offers l i x -> room s (loads x) ->
  has (singles (catalogue s cut g l)) (used r) x zero.
Proof.
  intros G M (xs&A&B) R. unfold singles.
  pose (a:=quote s cut (used r) xs).
  assert (In a (catalogue s cut g l)) as I.
  { unfold catalogue. eapply listed;[exact G|]. rewrite M,A. now left. }
  exists (Rate (used_here a) (outward a) [zero] 0 0). split.
  - apply in_map_iff. exists a. auto.
  - split;[reflexivity|]. split; [apply chosen;auto|now left].
Qed.
Definition tests g l s visit clean v c :=
  let all:=catalogue s clean g l in
  let one:=singles all in
  check s visit v one one && check s clean c all all.
Theorem certified g l s visit clean v c :
  tests g l s visit clean v c=true -> meet g l s visit clean.
Proof.
  unfold tests. rewrite andb_true_iff. intros [V C] i j a b t I J M N U
    (x&y&X&Y&K&R&S'&F). split.
  - assert (fit (s-1) (loads zero) (loads zero)) as D.
    { intros u v' H. simpl in H. lia. }
    pose proof (tree_ok _ _ _ _ _ _ _ _ _ _ _ V (single _ _ _ _ _ _ _ I M X R)
      (single _ _ _ _ _ _ _ J N Y S') U F D) as W.
    cbn [zero cost] in W. lia.
  - intros d (z&w&Z&W&P&Q&L&H).
    pose proof (tree_ok _ _ _ _ _ _ _ _ _ _ _ C (present _ _ _ _ _ _ _ _ I M X R Z Q)
      (present _ _ _ _ _ _ _ _ J N Y S' W L) U F H). lia.
Qed.
Print Assumptions certified.
