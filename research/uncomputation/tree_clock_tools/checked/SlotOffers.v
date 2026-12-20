(* The tickets generated at every card, read as a Crossing sheet, and a
   test of Rounding.checked on them. Each ticket keeps its live clipped
   peaks; zeros fill the rest of its length, which Rounding never reads. *)
From Coq Require Import List Arith Bool PArith NArith Lia.
Require Import ch22_tree_floors TreeView Fold Crossing Ranks Pairs Rounding SlotGen SlotJoin.
Import ListNotations.

Definition filler n (w:list nat) := repeat 0 (n - length w).
Definition ticket_of n (o:offer) := T (N.to_nat (fst o)) (snd o ++ filler n (snd o)).
Definition load_at (g:graph) i := match get g i with Some r => used r | None => 0 end.
Definition sheet_of (g:graph) (c:table (list offer)) : sheet :=
  tmap (fun i os => map (ticket_of (load_at g i)) os) c.

Lemma offers_sheet g c i x : offers (sheet_of g c) i x <->
  exists os o, get c i = Some os /\ In o os /\ x = ticket_of (load_at g i) o.
Proof.
  unfold offers,sheet_of. rewrite get_tmap. split.
  - intros (ps&G&I). destruct (get c i) as [os|]; [|discriminate].
    injection G as <-. apply in_map_iff in I as (o&<-&I). exists os,o. auto.
  - intros (os&o&G&I&->). rewrite G. eexists. split; [reflexivity|]. now apply in_map.
Qed.

Lemma nth_filled w m i : nth i (w ++ repeat 0 m) 0 = nth i w 0.
Proof.
  destruct (lt_dec i (length w)).
  - now rewrite app_nth1.
  - rewrite app_nth2 by lia. rewrite (nth_overflow w) by lia.
    apply nth_repeat.
Qed.
Lemma filled_length n w : length w <= n -> length (w ++ filler n w) = n.
Proof. intro L. unfold filler. rewrite app_length, repeat_length. lia. Qed.

(* ---------- one step of a ticket ---------- *)
Fixpoint wle (k n d:nat) (py px:list nat) : bool :=
  match k, py with
  | O, _ => true
  | _, [] => true
  | S k, a::py => ((a <=? d) || (a <=? n) || (a <=? hd 0 px)) && wle k n d py (tl px)
  end.
Lemma wle_ok k n d py px : wle k n d py px = true ->
  forall i, i < k -> i < length py -> nth i py 0 <= Nat.max d (Nat.max n (nth i px 0)).
Proof.
  revert py px. induction k as [|k IH]; intros py px W i I L; [lia|].
  destruct py as [|a py]; [cbn in L;lia|]. cbn [wle] in W.
  rewrite andb_true_iff, !orb_true_iff, !Nat.leb_le in W. destruct W as [A W].
  destruct i as [|i]; cbn [nth].
  - destruct px as [|b px]; cbn [hd nth] in *; lia.
  - specialize (IH _ _ W i ltac:(lia) ltac:(cbn in L;lia)).
    destruct px as [|b px]; cbn [tl] in IH; [destruct i|]; cbn [nth] in *; lia.
Qed.
Definition covb k d n (x y:offer) := N.leb (fst y) (N.succ (fst x)) && wle k n d (snd y) (snd x).

Lemma covb_ok k d m n x y : length (snd y) <= n -> covb k d n x y = true ->
  covers k d (ticket_of m x) (ticket_of n y).
Proof.
  intros L C. unfold covb in C. rewrite andb_true_iff in C. destruct C as [A W].
  split.
  - cbn [cost ticket_of]. apply N.leb_le in A. lia.
  - cbn [loads ticket_of]. rewrite filled_length by exact L. intros i I K.
    unfold written, filler. rewrite (proj2 (Nat.ltb_lt _ _) K), !nth_filled.
    destruct (lt_dec i (length (snd y))).
    + apply (wle_ok k);assumption.
    + rewrite nth_overflow by lia. lia.
Qed.

(* Sweep the offers of a card in their order. Every remembered target
   comes from the neighbour's list; costs are checked again each time. *)
Fixpoint admit (lim:N) (rest E:list offer) : list offer * list offer :=
  match rest with
  | [] => ([], E)
  | y::rest' => if N.leb (fst y) lim
                then admit lim rest' (y :: filter (fun e => negb (dom (snd y) (snd e))) E)
                else (rest, E)
  end.
Fixpoint swp k d n (xs rest E:list offer) : bool :=
  match xs with
  | [] => true
  | x::xs' => let (rest', E') := admit (N.succ (fst x)) rest E in
              existsb (covb k d n x) E' && swp k d n xs' rest' E'
  end.
Lemma admit_in lim rest E r' E' : admit lim rest E = (r', E') ->
  forall y, In y r' \/ In y E' -> In y rest \/ In y E.
Proof.
  revert E. induction rest as [|z rest IH]; intros E A y H; cbn [admit] in A.
  - injection A as <- <-. destruct H as [[]|H]; now right.
  - destruct (N.leb (fst z) lim).
    + destruct (IH _ A y H) as [I|I]; [left;now right|].
      destruct I as [<-|I]; [left;now left|right]. apply filter_In in I. tauto.
    + injection A as <- <-. exact H.
Qed.
Lemma swp_ok k d n xs : forall (L rest E:list offer),
  (forall y, In y rest \/ In y E -> In y L) -> swp k d n xs rest E = true ->
  forall x, In x xs -> exists y, In y L /\ covb k d n x y = true.
Proof.
  induction xs as [|x xs IH]; intros L rest E H S z Z; [contradiction|].
  cbn [swp] in S. destruct (admit (N.succ (fst x)) rest E) as [r' E'] eqn:A.
  rewrite andb_true_iff in S. destruct S as [F S].
  assert (H':forall y, In y r' \/ In y E' -> In y L)
    by (intros y I; apply H; exact (admit_in _ _ _ _ _ A y I)).
  destruct Z as [<-|Z].
  - apply existsb_exists in F as (y&I&C). exists y. split; [apply H'; now right|exact C].
  - exact (IH L r' E' H' S z Z).
Qed.

Definition start_ok (g:graph) (c:table (list offer)) :=
  (match get g xH with Some r => used r =? 0 | None => false end) &&
  match get c xH with
  | Some os => existsb (fun o => N.eqb (fst o) 0 && match snd o with [] => true | _ => false end) os
  | None => false
  end.
Definition check_offers k d (g:graph) (c:table (list offer)) :=
  let es := esets g in
  start_ok g c &&
  every (fun i r => (negb (used r =? 0) || Pos.eqb i xH) &&
     let xs := getd c i [] in
     forallb (fun o => length (snd o) <=? used r) xs &&
     forallb (fun j => reach es j i && match get g j with
         | Some rj => swp k d (used rj) xs (getd c j []) []
         | None => false end) (edges r)) g.

Lemma getd_in {A} (t:table (list A)) i x : In x (getd t i []) ->
  exists l, get t i = Some l /\ In x l.
Proof. unfold getd. destruct (get t i); [eauto|contradiction]. Qed.

Lemma route_from k d g c i r j rj : get g i = Some r -> get g j = Some rj ->
  swp k d (used rj) (getd c i []) (getd c j []) [] = true ->
  forallb (fun o => length (snd o) <=? used rj) (getd c j []) = true ->
  route k d (sheet_of g c) i j.
Proof.
  intros Gi Gj S F x X. apply offers_sheet in X as (os&o&G&I&->).
  assert (O:In o (getd c i [])) by (unfold getd; now rewrite G).
  destruct (swp_ok k d (used rj) _ (getd c j []) (getd c j []) [] ltac:(intros y [Y|[]];exact Y)
    S o O) as (y&Y&C).
  rewrite forallb_forall in F. specialize (F y Y). apply Nat.leb_le in F.
  exists (ticket_of (load_at g j) y). split.
  - apply offers_sheet. destruct (getd_in _ _ _ Y) as (l&Gl&Il). exists l,y. auto.
  - unfold load_at. rewrite Gj. apply covb_ok;assumption.
Qed.

Theorem check_offers_ok k d g c : check_offers k d g c = true -> checked k d g (sheet_of g c).
Proof.
  unfold check_offers. rewrite andb_true_iff. intros [S E].
  assert (L:forall i r, get g i = Some r ->
     forallb (fun o => length (snd o) <=? used r) (getd c i []) = true).
  { intros i r G. pose proof (every_get _ _ _ _ E G) as F. cbn beta zeta in F.
    rewrite !andb_true_iff in F. tauto. }
  split.
  - unfold start_ok in S. rewrite andb_true_iff in S. destruct S as [R S].
    destruct (get g xH) as [r|] eqn:G; [|discriminate]. apply Nat.eqb_eq in R.
    destruct (get c xH) as [os|] eqn:C; [|discriminate].
    apply existsb_exists in S as ([t w]&I&Z). cbn [fst snd] in Z.
    rewrite andb_true_iff in Z. destruct Z as [Z W]. apply N.eqb_eq in Z. subst t.
    destruct w; [|discriminate]. apply offers_sheet. exists os,(0%N,[]). split;[exact C|].
    split;[exact I|]. unfold load_at. rewrite G, R. reflexivity.
  - intros i r G. pose proof (every_get _ _ _ _ E G) as F. cbn beta zeta in F.
    rewrite !andb_true_iff in F. destruct F as [Z [Ln A]].
    split; [|split].
    + intro U. rewrite U in Z. cbn in Z. now apply Pos.eqb_eq.
    + intros x X. apply offers_sheet in X as (os&o&C&I&->). unfold load_at. rewrite G.
      cbn [loads ticket_of]. apply filled_length.
      apply forallb_forall with (x:=o) in Ln; [now apply Nat.leb_le|unfold getd;now rewrite C].
    + intros j J. rewrite forallb_forall in A. pose proof (A j J) as A'. clear A. rename A' into A.
      rewrite andb_true_iff in A. destruct A as [R A].
      destruct (get g j) as [rj|] eqn:Gj; [|discriminate].
      split; [exact (route_from _ _ _ _ _ _ _ _ G Gj A (L _ _ Gj))|].
      pose proof (reach_ok _ _ _ _ R Gj) as Back.
      pose proof (every_get _ _ _ _ E Gj) as F. cbn beta zeta in F.
      rewrite !andb_true_iff in F. destruct F as [_ [_ B]].
      rewrite forallb_forall in B. specialize (B i Back). rewrite andb_true_iff in B. destruct B as [_ B].
      rewrite G in B. exact (route_from _ _ _ _ _ _ _ _ Gj G B (L _ _ G)).
Qed.
Print Assumptions check_offers_ok.

(* The first half of Rounding.rounded_bound, kept as a lemma. *)
Lemma checked_ready k d g l : checked k d g l -> ready g (expand k d l).
Proof.
  intros [B H]. split.
  - apply read_offers. exists (T 0 []). auto.
  - intros i r G. destruct (H i r G) as (E&L&F).
    split;auto. split.
    + intros x X. apply read_offers in X. destruct X as (y&Y&<-).
      simpl. rewrite count. now apply L.
    + intros j J. destruct (F j J);split;now apply read_route.
Qed.
Print Assumptions checked_ready.
