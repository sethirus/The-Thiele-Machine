(* The final pairing of slot_bound.cpp in clipped words. For every card
   with its root, the cheapest outward and return price for each pair of
   clipped words; for every smaller board, the cheapest compatible price
   on the other branch through prefix minima. *)
From Coq Require Import List Arith Bool PArith NArith Lia.
Require Import ch22_tree_floors TreeView Fold Crossing Ranks Pairs Rounding SlotGen SlotJoin SlotOffers.
Import ListNotations.

(* ---------- an injective code for words ---------- *)
Fixpoint ones (a:nat) (p:positive) := match a with O => p | S a => xI (ones a p) end.
Fixpoint enc (w:list nat) : positive :=
  match w with [] => xH | a::w => ones a (xO (enc w)) end.
Lemma ones_inj a b p q : ones a (xO p) = ones b (xO q) -> a = b /\ p = q.
Proof.
  revert b. induction a as [|a IH]; intros [|b] E; cbn [ones] in E; try discriminate.
  - now injection E.
  - injection E as E. destruct (IH b E). auto.
Qed.
Lemma enc_inj v w : enc v = enc w -> v = w.
Proof.
  revert w. induction v as [|a v IH]; intros [|b w] E; cbn [enc] in E.
  - reflexivity.
  - destruct b; discriminate.
  - destruct a; discriminate.
  - destruct (ones_inj _ _ _ _ E) as [-> F]. now rewrite (IH w F).
Qed.

(* ---------- clipped words of a ticket ---------- *)
Fixpoint rlive (d n:nat) (w:list nat) (cnt:nat) : list nat :=
  match cnt with
  | O => []
  | S c => let a := hd 0 w in (if a <=? d then n else a) :: rlive d n (tl w) c
  end.
Lemma rlive_length d n w cnt : length (rlive d n w cnt) = cnt.
Proof. revert w. induction cnt; intros w; cbn; auto. Qed.
Lemma rlive_nth d n w cnt i : i < cnt ->
  nth i (rlive d n w cnt) 0 = if nth i w 0 <=? d then n else nth i w 0.
Proof.
  revert w i. induction cnt as [|c IH]; intros w i I; [lia|].
  destruct i as [|i]; cbn [rlive nth].
  - destruct w; reflexivity.
  - rewrite IH by lia. destruct w as [|a w]; [destruct i|]; reflexivity.
Qed.
Definition clip (c:nat) (rv:list nat) := map (fun a => a - c) rv.
Fixpoint nonincr (u:list nat) : bool :=
  match u with
  | a::((b::_) as t) => (b <=? a) && nonincr t
  | _ => true
  end.
Definition guard (D:nat) (u:list nat) := nonincr u && forallb (fun a => a <=? D) u.
Fixpoint lew (v L:list nat) : bool :=
  match v, L with
  | [], _ => true
  | a::v, b::L => (a <=? b) && lew v L
  | _::_, [] => false
  end.

(* The restored entries of a filled ticket, read where Rounding reads them. *)
Lemma restored_nth k d n w i : length w <= n -> i < Nat.min k n ->
  nth i (restore k d (w ++ filler n w)) 0 = nth i (rlive d n w (Nat.min k n)) 0.
Proof.
  intros L I. rewrite read_here by (rewrite filled_length;lia).
  rewrite rlive_nth by exact I. unfold read_peak. rewrite filled_length by exact L.
  unfold written. rewrite (proj2 (Nat.ltb_lt i k)) by lia. unfold filler. rewrite nth_filled.
  reflexivity.
Qed.

(* ---------- cheapest prices per pair of words ---------- *)
Definition insmin (t:table (list nat * N)) (u:list nat) (p:N) :=
  tupd t (enc u) (fun o => match o with
    | Some (_, q) => (u, if N.ltb p q then p else q)
    | None => (u, p)
    end).
Definition hasX (t:table (list nat * N)) u (p:N) := exists q, get t (enc u) = Some (u, q) /\ (q <= p)%N.
Lemma insmin_here t u p : hasX (insmin t u p) u p.
Proof.
  unfold hasX,insmin. rewrite get_tupd, Pos.eqb_refl. destruct (get t (enc u)) as [[w q]|].
  - eexists. split;[reflexivity|]. destruct (N.ltb p q) eqn:E; [lia|apply N.ltb_ge in E;lia].
  - eexists. split;[reflexivity|lia].
Qed.
Lemma insmin_keep t u p v q : hasX t v q -> hasX (insmin t u p) v q.
Proof.
  unfold hasX,insmin. intros (r&G&L). rewrite get_tupd.
  destruct (Pos.eqb (enc u) (enc v)) eqn:E; [|eauto].
  apply Pos.eqb_eq,enc_inj in E. subst v. rewrite G.
  eexists. split;[reflexivity|]. destruct (N.ltb p r) eqn:F; [apply N.ltb_lt in F|]; lia.
Qed.


Definition sides := (table (list nat * N) * table (list nat * N))%type.
Definition out_word s k d n w := clip (s - Nat.min k (s-1-n)) (rlive d n w (Nat.min k n)).
Definition back_word s k d n w := clip (s - 1 - Nat.min k (s-1-n)) (rlive d n w (Nat.min k n)).
Definition side_step s k d n (acc:option sides) (o:offer) : option sides :=
  match acc with
  | None => None
  | Some (X, Y) =>
    let D := Nat.min k (s-1-n) in
    let rv := rlive d n (snd o) (Nat.min k n) in
    let X' := if forallb (fun a => a <=? s) rv
              then let u := clip (s - D) rv in
                   if guard D u then Some (insmin X u (fst o)) else None
              else Some X in
    let Y' := if forallb (fun a => a <=? s-1) rv
              then let v := clip (s - 1 - D) rv in
                   if guard D v then Some (insmin Y v (fst o)) else None
              else Some Y in
    match X', Y' with Some X', Some Y' => Some (X', Y') | _, _ => None end
  end.
Definition card_sides s k d n (os:list offer) : option sides :=
  fold_left (side_step s k d n) os (Some (End, End)).

Lemma side_step_ok s k d n X Y o X' Y' : side_step s k d n (Some (X, Y)) o = Some (X', Y') ->
  (forall v p, hasX X v p -> hasX X' v p) /\ (forall v p, hasX Y v p -> hasX Y' v p) /\
  (forallb (fun a => a <=? s) (rlive d n (snd o) (Nat.min k n)) = true ->
     guard (Nat.min k (s-1-n)) (out_word s k d n (snd o)) = true /\
     hasX X' (out_word s k d n (snd o)) (fst o)) /\
  (forallb (fun a => a <=? s-1) (rlive d n (snd o) (Nat.min k n)) = true ->
     guard (Nat.min k (s-1-n)) (back_word s k d n (snd o)) = true /\
     hasX Y' (back_word s k d n (snd o)) (fst o)).
Proof.
  unfold side_step, out_word, back_word. cbv zeta.
  destruct (forallb (fun a => a <=? s) _) eqn:A1;
    [destruct (guard _ (clip (s - _) _)) eqn:B1|];
  destruct (forallb (fun a => a <=? s-1) _) eqn:A2;
    try (destruct (guard _ (clip (s - 1 - _) _)) eqn:B2);
  intro F; try discriminate; injection F as <- <-;
  repeat split; intros; try discriminate; auto using insmin_keep, insmin_here.
Qed.

Lemma card_sides_ok s k d n os X Y : card_sides s k d n os = Some (X, Y) ->
  forall o, In o os ->
   (forallb (fun a => a <=? s) (rlive d n (snd o) (Nat.min k n)) = true ->
      guard (Nat.min k (s-1-n)) (out_word s k d n (snd o)) = true /\
      hasX X (out_word s k d n (snd o)) (fst o)) /\
   (forallb (fun a => a <=? s-1) (rlive d n (snd o) (Nat.min k n)) = true ->
      guard (Nat.min k (s-1-n)) (back_word s k d n (snd o)) = true /\
      hasX Y (back_word s k d n (snd o)) (fst o)).
Proof.
  unfold card_sides.
  assert (none: forall l, fold_left (side_step s k d n) l None = None) by (induction l; cbn; auto).
  assert (keep: forall l X Y X' Y', fold_left (side_step s k d n) l (Some (X, Y)) = Some (X', Y') ->
     (forall v p, hasX X v p -> hasX X' v p) /\ (forall v p, hasX Y v p -> hasX Y' v p)).
  { induction l as [|o l IH]; intros X0 Y0 X' Y' F; cbn [fold_left] in F.
    - injection F as <- <-. auto.
    - destruct (side_step s k d n (Some (X0, Y0)) o) as [[X1 Y1]|] eqn:S;
        [|rewrite none in F;discriminate].
      destruct (side_step_ok _ _ _ _ _ _ _ _ _ S) as (P&Q&_).
      destruct (IH _ _ _ _ F) as [P' Q']. auto. }
  intro F0. revert F0. generalize (Some (@End (list nat * N), @End (list nat * N))).
  intros [[X0 Y0]|]; [|rewrite none; discriminate].
  revert X0 Y0. induction os as [|o os IH]; intros X0 Y0 F z Z; [contradiction|].
  cbn [fold_left] in F.
  destruct (side_step s k d n (Some (X0, Y0)) o) as [[X1 Y1]|] eqn:S;
    [|rewrite none in F;discriminate].
  destruct Z as [<-|Z]; [|exact (IH _ _ F z Z)].
  destruct (side_step_ok _ _ _ _ _ _ _ _ _ S) as (_&_&U&V).
  destruct (keep _ _ _ _ _ F) as [P Q].
  split; intro H; [destruct (U H)|destruct (V H)]; auto.
Qed.

(* ---------- cheapest price for each pair of words, per load ---------- *)
Definition entry := (list nat * table (list nat * N))%type.
Definition fill_inner (pu:N) (Y:table (list nat * N)) (inner:table (list nat * N)) :=
  tfold (fun _ (yv:list nat * N) inner => insmin inner (fst yv) (pu + snd yv)%N) Y inner.
Definition row_step (Y:table (list nat * N)) (row:table entry) (xu:list nat * N) :=
  tupd row (enc (fst xu)) (fun o =>
    (fst xu, fill_inner (snd xu) Y (match o with Some e => snd e | None => End end))).
Definition add_card (W:table (table entry)) n (X Y:table (list nat * N)) :=
  let key := Pos.of_succ_nat n in
  tset W key (tfold (fun _ xu row => row_step Y row xu) X (getd W key End)).
Definition card_step s k d (c:table (list offer)) (i:positive) (r:row)
    (acc:option (table (table entry))) :=
  match acc with
  | None => None
  | Some W =>
    if marked r && (used r <=? s - 1) then
      match card_sides s k d (used r) (getd c i []) with
      | Some (X, Y) => Some (add_card W (used r) X Y)
      | None => None
      end
    else Some W
  end.
Definition build_T s k d (g:graph) (c:table (list offer)) : option (table (table entry)) :=
  tfold (card_step s k d c) g (Some End).

Definition hasR (row:table entry) u v p :=
  exists t, get row (enc u) = Some (u, t) /\ hasX t v p.
Definition hasT (W:table (table entry)) n u v p := hasR (getd W (Pos.of_succ_nat n) End) u v p.

Lemma fill_keep pu Y t v p : hasX t v p -> hasX (fill_inner pu Y t) v p.
Proof.
  unfold fill_inner. intro H. apply (tfold_ind (fun t => hasX t v p)); auto.
  intros. now apply insmin_keep.
Qed.
Lemma fill_new pu Y t v pv : hasX Y v pv -> hasX (fill_inner pu Y t) v (pu + pv)%N.
Proof.
  intros (q&G&L). unfold fill_inner.
  apply (tfold_keep (fun t => hasX t v (pu + pv)%N) _ _ _ _ _ G).
  - intro b. cbn [fst snd]. destruct (insmin_here b v (pu + q)%N) as (r&E&F).
    exists r. split;[exact E|lia].
  - intros. now apply insmin_keep.
Qed.
Lemma row_step_keep Y row xu u v p : hasR row u v p -> hasR (row_step Y row xu) u v p.
Proof.
  intros (t&G&H). unfold row_step, hasR. rewrite get_tupd.
  destruct (Pos.eqb (enc (fst xu)) (enc u)) eqn:E; [|eauto].
  apply Pos.eqb_eq, enc_inj in E. rewrite E, G. cbn [snd].
  eexists. split; [reflexivity|]. now apply fill_keep.
Qed.
Lemma add_card_keep W n X Y n' u v p : hasT W n' u v p -> hasT (add_card W n X Y) n' u v p.
Proof.
  unfold hasT, add_card. cbv zeta. intro H. unfold getd at 1. rewrite get_tset.
  destruct (Pos.eqb (Pos.of_succ_nat n) (Pos.of_succ_nat n')) eqn:E.
  - apply Pos.eqb_eq in E. rewrite <- E in H.
    apply (tfold_ind (fun row => hasR row u v p)); [exact H|].
    intros. now apply row_step_keep.
  - exact H.
Qed.
Lemma add_card_new W n X Y u v pu pv : hasX X u pu -> hasX Y v pv ->
  hasT (add_card W n X Y) n u v (pu + pv)%N.
Proof.
  intros (q&G&L) HY. unfold hasT, add_card. cbv zeta. unfold getd at 1. rewrite get_tset, Pos.eqb_refl.
  apply (tfold_keep (fun row => hasR row u v (pu + pv)%N) _ _ _ _ _ G).
  - intro b. unfold row_step, hasR. cbn [fst snd]. rewrite get_tupd, Pos.eqb_refl.
    eexists. split; [reflexivity|]. destruct (fill_new q Y (match get b (enc u) with
      | Some e => snd e | None => End end) v pv HY) as (r&E&F).
    exists r. split; [exact E|lia].
  - intros. now apply row_step_keep.
Qed.

Lemma build_T_ok s k d g c W : build_T s k d g c = Some W ->
  forall i r, get g i = Some r -> marked r = true -> used r <= s - 1 ->
  exists X Y, card_sides s k d (used r) (getd c i []) = Some (X, Y) /\
    forall u v pu pv, hasX X u pu -> hasX Y v pv -> hasT W (used r) u v (pu + pv)%N.
Proof.
  intros B i r G M U. revert W B.
  apply (tfold_keep (fun acc => forall W, acc = Some W -> exists X Y,
     card_sides s k d (used r) (getd c i []) = Some (X, Y) /\
     forall u v pu pv, hasX X u pu -> hasX Y v pv -> hasT W (used r) u v (pu + pv)%N)
     _ _ _ _ _ G).
  - intros [T0|] W E; cbn [card_step] in E; [|discriminate].
    rewrite M, (proj2 (Nat.leb_le _ _) U) in E. cbn [andb] in E.
    destruct (card_sides s k d (used r) (getd c i [])) as [[X Y]|]; [|discriminate].
    injection E as <-. exists X, Y. split; [reflexivity|]. apply add_card_new.
  - intros q rq [T0|] G' H W E; cbn [card_step] in E; [|discriminate].
    destruct (marked rq && (used rq <=? s - 1)); [|exact (H W E)].
    destruct (card_sides s k d (used rq) (getd c q [])) as [[X Y]|]; [|discriminate].
    injection E as <-. destruct (H T0 eq_refl) as (X0&Y0&C&F).
    exists X0, Y0. split; [exact C|]. intros. apply add_card_keep. auto.
Qed.
Print Assumptions build_T_ok.

(* ---------- prefix minima over the words of one load ---------- *)
Definition omin2 (a b:option N) :=
  match a, b with
  | Some x, Some y => Some (N.min x y)
  | None, _ => b
  | _, None => a
  end.
Definition lowin (t:table (list nat * N)) LB (r:option N) :=
  forall key v q, get t key = Some (v, q) -> lew v LB = true -> exists b, r = Some b /\ (b <= q)%N.
Lemma lowin_l t LB a b : lowin t LB a -> lowin t LB (omin2 a b).
Proof.
  intros H key v q G L. destruct (H key v q G L) as (x&->&X).
  destruct b as [y|]; cbn; eexists; split; try reflexivity; lia.
Qed.
Lemma lowin_r t LB a b : lowin t LB b -> lowin t LB (omin2 a b).
Proof.
  intros H key v q G L. destruct (H key v q G L) as (x&->&X).
  destruct a as [y|]; cbn; eexists; split; try reflexivity; lia.
Qed.
Definition rowmin (t:table (list nat * N)) LB : option N :=
  tfold (fun _ e acc => if lew (fst e) LB then omin2 acc (Some (snd e)) else acc) t None.
Lemma rowmin_ok t LB : lowin t LB (rowmin t LB).
Proof.
  intros key v q G L. unfold rowmin.
  apply (tfold_keep (fun r => exists b, r = Some b /\ (b <= q)%N) _ _ _ _ _ G).
  - intro b. cbn [fst snd]. rewrite L. destruct b; cbn; eexists; split; try reflexivity; lia.
  - intros key' c b _ (x&->&X). destruct (lew (fst c) LB); [|eauto].
    cbn. eexists. split; [reflexivity|lia].
Qed.
Definition labelled := list (list nat * option N).
Definition rb (t:table (list nat * N)) (LBs:list (list nat)) : labelled :=
  map (fun LB => (LB, rowmin t LB)) LBs.
Fixpoint zipmin (xs ys:labelled) : labelled :=
  match xs, ys with
  | (L, a)::xs', (_, b)::ys' => (L, omin2 a b) :: zipmin xs' ys'
  | _, [] => xs
  | [], _ => ys
  end.
Lemma zipmin_fst xs ys : map fst xs = map fst ys -> map fst (zipmin xs ys) = map fst xs.
Proof.
  revert ys. induction xs as [|[L a] xs IH]; intros [|[L' b] ys] E; cbn in *; try discriminate; auto.
  injection E as -> E. now rewrite IH.
Qed.
Lemma zipmin_in xs ys L r : map fst xs = map fst ys -> In (L, r) (zipmin xs ys) ->
  exists a b, In (L, a) xs /\ In (L, b) ys /\ r = omin2 a b.
Proof.
  revert ys. induction xs as [|[L0 a] xs IH]; intros [|[L1 b] ys] E I; cbn in *; try discriminate.
  - contradiction.
  - injection E as <- E. destruct I as [I|I].
    + injection I as <- <-. exists a, b. auto.
    + destruct (IH _ E I) as (a'&b'&A&B&->). exists a', b'. auto.
Qed.
Definition rbs (Tm:table entry) LBs :=
  tfold (fun _ (e:entry) acc => (fst e, rb (snd e) LBs) :: acc) Tm [].
Lemma rbs_shape Tm LBs x : In x (rbs Tm LBs) ->
  exists key v t, get Tm key = Some (v, t) /\ x = (v, rb t LBs).
Proof.
  unfold rbs. apply (tfold_ind (fun acc => In x acc -> exists key v t, get Tm key = Some (v, t) /\ x = (v, rb t LBs))).
  - intros [].
  - intros key [v t] b G H [<-|I]; [|auto]. exists key, v, t. auto.
Qed.
Lemma rbs_has Tm LBs key v t : get Tm key = Some (v, t) -> In (v, rb t LBs) (rbs Tm LBs).
Proof.
  intro G. unfold rbs. apply (tfold_keep (fun acc => In (v, rb t LBs) acc) _ _ _ _ _ G).
  - intro b. now left.
  - intros. now right.
Qed.
Definition best LA (R:list (list nat * labelled)) LBs : labelled :=
  fold_left (fun acc e => if lew (fst e) LA then zipmin acc (snd e) else acc) R
    (map (fun L => (L, None)) LBs).
Lemma fold_pres {A B} (Q P:B -> Prop) (f:B -> A -> B) l b0 :
  (forall b x, In x l -> Q b -> Q (f b x)) -> (forall b x, In x l -> Q b -> P b -> P (f b x)) ->
  Q b0 -> P b0 -> Q (fold_left f l b0) /\ P (fold_left f l b0).
Proof.
  revert b0. induction l as [|x l IH]; intros b0 HQ HP Q0 P0; cbn [fold_left]; [auto|].
  apply IH.
  - intros. apply HQ; auto; now right.
  - intros. apply HP; auto; now right.
  - apply HQ; auto; now left.
  - apply HP; auto; now left.
Qed.
Lemma fold_inv {A B} (Q P:B -> Prop) (f:B -> A -> B) l b0 e :
  Q b0 -> (forall b x, In x l -> Q b -> Q (f b x)) -> In e l ->
  (forall b, Q b -> P (f b e)) -> (forall b x, In x l -> Q b -> P b -> P (f b x)) ->
  P (fold_left f l b0).
Proof.
  revert b0. induction l as [|x l IH]; intros b0 Q0 HQ I H HP; [contradiction|].
  cbn [fold_left]. destruct I as [<-|I].
  - refine (proj2 (fold_pres Q P f l _ _ _ _ _)).
    + intros. apply HQ; auto; now right.
    + intros. apply HP; auto; now right.
    + apply HQ; auto; now left.
    + apply H. exact Q0.
  - apply IH; auto.
    + apply HQ; auto; now left.
    + intros. apply HQ; auto; now right.
    + intros. apply HP; auto; now right.
Qed.
Definition lowb (Tm:table entry) LA LB r :=
  forall key v t, get Tm key = Some (v, t) -> lew v LA = true -> lowin t LB r.
Lemma best_ok Tm LA LBs L r : In (L, r) (best LA (rbs Tm LBs) LBs) -> lowb Tm LA L r.
Proof.
  intros I key v t G V. revert L r I.
  set (Q := fun acc:labelled => map fst acc = LBs).
  assert (QR: forall x, In x (rbs Tm LBs) -> map fst (snd x) = LBs).
  { intros x X. destruct (rbs_shape _ _ _ X) as (k0&v0&t0&_&->). cbn [snd]. unfold rb.
    rewrite map_map. cbn. apply map_id. }
  apply (fold_inv Q (fun acc => forall L r, In (L, r) acc -> lowin t L r) _ _ _ (v, rb t LBs)).
  - unfold Q. rewrite map_map. apply map_id.
  - intros b x X QB. unfold Q in *. destruct (lew (fst x) LA); [|exact QB].
    rewrite zipmin_fst; [exact QB|]. rewrite QB. symmetry. now apply QR.
  - now apply rbs_has with (key:=key).
  - intros b QB L r. cbn [fst snd]. rewrite V. intro I.
    assert (E:map fst b = map fst (rb t LBs))
      by (unfold Q in QB; rewrite QB; unfold rb; rewrite map_map; cbn; symmetry; apply map_id).
    destruct (zipmin_in _ _ _ _ E I) as (a&c&_&C&->). apply lowin_r.
    unfold rb in C. apply in_map_iff in C as (LB&F&_). injection F as -> <-. apply rowmin_ok.
  - intros b x X QB H L r. destruct (lew (fst x) LA); [|exact (H L r)].
    intro I. assert (E:map fst b = map fst (snd x)) by (unfold Q in QB; rewrite QB, (QR _ X); reflexivity).
    destruct (zipmin_in _ _ _ _ E I) as (a&c&A&_&->). apply lowin_l. exact (H _ _ A).
Qed.

(* All nonincreasing words of a given length and top. Unverified: a
   query word missing from the list fails the check. *)
Fixpoint words (len top:nat) : list (list nat) :=
  match len with
  | O => [[]]
  | S l => flat_map (fun a => map (cons a) (words l a)) (seq 0 (S top))
  end.
Definition depth_of s k n := Nat.min k (s - 1 - n).
Definition btable := table (list nat * table (list nat * option N)).
Definition mk (l:labelled) : table (list nat * option N) :=
  fold_left (fun acc pr => tset acc (enc (fst pr)) pr) l End.
Definition best_table s k (W:table (table entry)) m : btable :=
  let Tm := getd W (Pos.of_succ_nat m) End in
  let LBs := words (Nat.min k m) (depth_of s k m) in
  let R := rbs Tm LBs in
  fold_left (fun acc LA => tset acc (enc LA) (LA, mk (best LA R LBs))) LBs End.
Fixpoint leq (a b:list nat) : bool :=
  match a, b with
  | [], [] => true
  | x::a, y::b => Nat.eqb x y && leq a b
  | _, _ => false
  end.
Lemma leq_ok a b : leq a b = true -> a = b.
Proof.
  revert b. induction a as [|x a IH]; intros [|y b] E; cbn in E; try discriminate; auto.
  rewrite andb_true_iff, Nat.eqb_eq in E. destruct E as [-> E]. now rewrite (IH b E).
Qed.
Definition blook (bt:btable) Q Q' : option (option N) :=
  match get bt (enc Q) with
  | Some (LA, tb) => if leq LA Q then
      match get tb (enc Q') with
      | Some (LB, r) => if leq LB Q' then Some r else None
      | None => None
      end else None
  | None => None
  end.
Lemma fold_tset_map {A B} (h:A -> positive) (f:A -> B) l t key x :
  get (fold_left (fun acc a => tset acc (h a) (f a)) l t) key = Some x ->
  get t key = Some x \/ exists a, In a l /\ x = f a.
Proof.
  revert t. induction l as [|a l IH]; intros t G; [now left|]. cbn [fold_left] in G.
  destruct (IH _ G) as [E|(b&I&->)]; [|right; exists b; split; [now right|reflexivity]].
  rewrite get_tset in E. destruct (Pos.eqb (h a) key); [|now left].
  injection E as <-. right. exists a. split; [now left|reflexivity].
Qed.
Lemma blook_ok s k W m Q Q' r : blook (best_table s k W m) Q Q' = Some r ->
  lowb (getd W (Pos.of_succ_nat m) End) Q Q' r.
Proof.
  unfold blook, best_table. cbv zeta.
  destruct (get _ (enc Q)) as [[LA tb]|] eqn:G; [|discriminate].
  destruct (fold_tset_map _ _ _ _ _ _ G) as [E|(LA'&_&F)]; [now rewrite get_end in E|].
  injection F as -> ->. destruct (leq LA' Q) eqn:EQ; [|discriminate]. apply leq_ok in EQ. subst LA'.
  destruct (get (mk _) (enc Q')) as [[LB r']|] eqn:H; [|discriminate].
  destruct (leq LB Q') eqn:EQ; [|discriminate]. apply leq_ok in EQ. subst LB.
  intro E. injection E as <-. unfold mk in H.
  destruct (fold_tset_map (fun pr => enc (fst pr)) (fun pr => pr) _ _ _ _ H) as [E|(pr&I&E)];
    [now rewrite get_end in E|].
  rewrite <- E in I. exact (best_ok _ _ _ _ _ I).
Qed.
Print Assumptions blook_ok.

(* ---------- the largest partner word ---------- *)
Fixpoint lim (Dn Dm j:nat) (u:list nat) (i0:nat) : option nat :=
  match u with
  | [] => Some Dm
  | a::u' => if Dn <? a + S j then
               (if S i0 <=? Dm then
                  match lim Dn Dm j u' (S i0) with
                  | Some L => Some (Nat.min (Dm - S i0) L)
                  | None => None
                  end
                else None)
             else lim Dn Dm j u' (S i0)
  end.
Lemma lim_complete Dn Dm j u : forall i0 x, x <= Dm ->
  (forall i, i < length u -> nth i u 0 + S j <= Dn \/ S (i0 + i) + x <= Dm) ->
  exists L, lim Dn Dm j u i0 = Some L /\ x <= L.
Proof.
  induction u as [|a u IH]; intros i0 x X H; cbn [lim]; [eauto|].
  assert (H':forall i, i < length u -> nth i u 0 + S j <= Dn \/ S (S i0 + i) + x <= Dm)
    by (intros i I; specialize (H (S i) ltac:(cbn;lia)); cbn [nth] in H; lia).
  destruct (IH (S i0) x X H') as (L&E&F).
  destruct (Dn <? a + S j) eqn:B; [|eauto].
  apply Nat.ltb_lt in B. specialize (H 0 ltac:(cbn;lia)). cbn [nth] in H.
  rewrite (proj2 (Nat.leb_le _ _)) by lia. rewrite E. eexists. split; [reflexivity|lia].
Qed.
Fixpoint qword Dn Dm u j cnt : option (list nat) :=
  match cnt with
  | O => Some []
  | S c => match lim Dn Dm j u 0, qword Dn Dm u (S j) c with
           | Some L, Some Q => Some (L :: Q)
           | _, _ => None
           end
  end.
Lemma qword_complete Dn Dm u cnt : forall j0 v, length v = cnt ->
  forallb (fun a => a <=? Dm) v = true ->
  (forall i j, i < length u -> j < cnt -> nth i u 0 + S (j0 + j) <= Dn \/ S i + nth j v 0 <= Dm) ->
  exists Q, qword Dn Dm u j0 cnt = Some Q /\ lew v Q = true.
Proof.
  induction cnt as [|c IH]; intros j0 v L B H; cbn [qword].
  - destruct v; [|discriminate]. eauto.
  - destruct v as [|a v]; [discriminate|]. cbn [forallb] in B. rewrite andb_true_iff, Nat.leb_le in B.
    destruct B as [A B]. injection L as L.
    destruct (lim_complete Dn Dm j0 u 0 a A) as (M&E&F).
    { intros i I. specialize (H i 0 I ltac:(lia)). rewrite Nat.add_0_r in H. cbn [nth] in H. lia. }
    destruct (IH (S j0) v L B) as (Q&EQ&LQ).
    { intros i j I J. specialize (H i (S j) I ltac:(lia)). cbn [nth] in H.
      lia. }
    rewrite E, EQ. eexists. split; [reflexivity|]. cbn [lew]. rewrite LQ, andb_true_r.
    now apply Nat.leb_le.
Qed.

(* ---------- the pairing test ---------- *)
Definition partner s k (bound:N) (bts:list btable) n u u' (p:N) m :=
  let Dn := depth_of s k n in
  let Dm := depth_of s k m in
  let cnt := Nat.min k m in
  match qword Dn Dm u 0 cnt, qword Dn Dm u' 0 cnt with
  | Some Q, Some Q' =>
      match blook (nth m bts End) Q Q' with
      | Some (Some b) => N.leb bound (1 + p + b)
      | Some None => true
      | None => false
      end
  | _, _ => true
  end.
Definition pair_ok s k bound (W:table (table entry)) :=
  let bts := map (best_table s k W) (seq 0 s) in
  forallb (fun n =>
    every (fun _ (e:entry) =>
      every (fun _ (e':list nat * N) =>
        forallb (partner s k bound bts n (fst e) (fst e') (snd e')) (seq 0 (s - n)))
        (snd e))
      (getd W (Pos.of_succ_nat n) End))
    (seq 0 s).

Definition compat Dn Dm (u v:list nat) cnt :=
  forall i j, i < length u -> j < cnt -> nth i u 0 + S j <= Dn \/ S i + nth j v 0 <= Dm.

Lemma pair_ok_sound s k bound W n m U U' V V' p q :
  pair_ok s k bound W = true -> S (n + m) <= s ->
  hasT W n U U' p -> hasT W m V V' q ->
  length V = Nat.min k m -> length V' = Nat.min k m ->
  forallb (fun a => a <=? depth_of s k m) V = true ->
  forallb (fun a => a <=? depth_of s k m) V' = true ->
  compat (depth_of s k n) (depth_of s k m) U V (Nat.min k m) ->
  compat (depth_of s k n) (depth_of s k m) U' V' (Nat.min k m) ->
  (bound <= 1 + p + q)%N.
Proof.
  intros P C (t&G&q0&Gt&Lp) (t'&G'&q1&Gt'&Lq) LV LV' BV BV' CV CV'.
  unfold pair_ok in P. rewrite forallb_forall in P.
  specialize (P n ltac:(apply in_seq;lia)).
  pose proof (every_get _ _ _ _ P G) as P1. cbn beta in P1.
  pose proof (every_get _ _ _ _ P1 Gt) as P2. cbn beta in P2. cbn [fst snd] in P2.
  rewrite forallb_forall in P2. specialize (P2 m ltac:(apply in_seq;lia)).
  unfold partner in P2. cbv zeta in P2.
  destruct (qword_complete _ _ U _ 0 V LV BV CV) as (Q&EQ&LQ).
  destruct (qword_complete _ _ U' _ 0 V' LV' BV' CV') as (Q'&EQ'&LQ').
  rewrite EQ, EQ' in P2.
  rewrite (nth_indep _ End (best_table s k W 0)) in P2 by (rewrite map_length, seq_length; lia).
  rewrite map_nth, seq_nth in P2 by lia. cbn [plus] in P2.
  destruct (blook (best_table s k W m) Q Q') as [r|] eqn:B; [|discriminate].
  pose proof (blook_ok _ _ _ _ _ _ _ B (enc V) V t' G' LQ _ _ _ Gt' LQ') as (b&->&Lb).
  apply N.leb_le in P2. lia.
Qed.
Print Assumptions pair_ok_sound.
