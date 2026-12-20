(* One boolean test that rebuilds the clipped-peak calculation of
   slot_bound.cpp and checks every step of it, and its soundness:
   a passing test gives Fold.bounds on the whole tree. *)
From Coq Require Import List Arith Bool PArith NArith Lia.
Require Import ch22_tree_floors TreeView Fold Crossing Ranks Pairs Rounding.
Require Import SlotGen SlotJoin SlotOffers SlotPairs.
Import ListNotations.

Definition certify s k (bound:N) (ps:list plan) : bool :=
  if k <? s then
    match chain s ps leaves with
    | None => false
    | Some g =>
        let c := gen_offers s k g in
        if check_offers k (s - 1 - k) g c then
          match build_T s k (s - 1 - k) g c with
          | Some W => pair_ok s k bound W
          | None => false
          end
        else false
    end
  else false.

Lemma nth_clip c l i : nth i (clip c l) 0 = nth i l 0 - c.
Proof. revert i. induction l as [|a l IH]; intros [|i]; cbn; auto. Qed.
Lemma clip_length c l : length (clip c l) = length l.
Proof. apply map_length. Qed.
Lemma forallb_nth l s : (forall i, i < length l -> nth i l 0 <= s) ->
  forallb (fun a => a <=? s) l = true.
Proof.
  intro H. apply forallb_forall. intros a I. apply Nat.leb_le.
  destruct (In_nth l a 0 I) as (i&L&<-). auto.
Qed.
Lemma filled_short n w : length (w ++ filler n w) = n -> length w <= n.
Proof. unfold filler. rewrite app_length, repeat_length. lia. Qed.

Lemma avail_entry s k g c W x :
  let d := s - 1 - k in
  check_offers k d g c = true -> build_T s k d g c = Some W ->
  available g (expand k d (sheet_of g c)) s k x -> size x <= s - 1 ->
  let n := size x in let D := depth_of s k n in
  exists U U' p, hasT W n U U' p /\ N.to_nat p = price x /\
    length U = Nat.min k n /\ length U' = Nat.min k n /\
    forallb (fun a => a <=? D) U = true /\ forallb (fun a => a <=? D) U' = true /\
    length (way x) = n /\ length (back x) = n /\
    (forall i, i < Nat.min k n -> nth i U 0 = excess s D (way x) i) /\
    (forall i, i < Nat.min k n -> nth i U' 0 = excess (s - 1) D (back x) i).
Proof.
  intros d CO BT X Sz n D.
  pose proof (check_offers_ok _ _ _ _ CO) as [_ CH].
  destruct X as (i&r&G&M&Us&Ox&Oz&Lb&Rs&Rb&_&_).
  apply read_offers in Ox as (y0&Y0&Ey0).
  pose proof Y0 as Y0'. apply offers_sheet in Y0 as (os&o&Gc&Io&Eo).
  apply read_offers in Oz as (z0&Z0&Ez0).
  pose proof Z0 as Z0'. apply offers_sheet in Z0 as (os'&z&Gc'&Iz&Ez).
  rewrite Gc in Gc'. injection Gc' as <-.
  unfold load_at in Eo, Ez. rewrite G in Eo, Ez. subst y0 z0.
  destruct (CH i r G) as (_&LL&_).
  pose proof (filled_short _ _ (LL _ Y0')) as Lo.
  pose proof (filled_short _ _ (LL _ Z0')) as Lz.
  fold n in Us. rewrite Us in Lo, Lz, Ey0, Ez0.
  destruct (build_T_ok _ _ _ _ _ _ BT i r G M ltac:(lia)) as (X0&Y1&CS&HT).
  assert (Io':In o (getd c i [])) by (unfold getd; rewrite Gc; exact Io).
  assert (Iz':In z (getd c i [])) by (unfold getd; rewrite Gc; exact Iz).
  rewrite Us in CS, HT.
  destruct (card_sides_ok _ _ _ _ _ _ _ CS o Io') as [Out _].
  destruct (card_sides_ok _ _ _ _ _ _ _ CS z Iz') as [_ Back].
  assert (Wx:way x = restore k d (snd o ++ filler n (snd o)))
    by (unfold way; rewrite <- Ey0; reflexivity).
  assert (Bx:back x = restore k d (snd z ++ filler n (snd z)))
    by (unfold back; rewrite <- Ez0; reflexivity).
  assert (LWx:length (way x) = n) by (rewrite Wx, count; apply filled_length; exact Lo).
  assert (Ro:forall j, j < Nat.min k n ->
            nth j (rlive d n (snd o) (Nat.min k n)) 0 = nth j (way x) 0)
    by (intros j J; rewrite Wx; symmetry; apply restored_nth; assumption).
  assert (Rz:forall j, j < Nat.min k n ->
            nth j (rlive d n (snd z) (Nat.min k n)) 0 = nth j (back x) 0)
    by (intros j J; rewrite Bx; symmetry; apply restored_nth; assumption).
  destruct Out as (Go&Ho).
  { apply forallb_nth. rewrite rlive_length. intros j J. rewrite Ro by exact J. apply Rs. }
  destruct Back as (Gz&Hz).
  { apply forallb_nth. rewrite rlive_length. intros j J. rewrite Rz by exact J. apply Rb. }
  exists (out_word s k d n (snd o)), (back_word s k d n (snd z)), (fst o + fst z)%N.
  unfold guard in Go, Gz. rewrite andb_true_iff in Go, Gz.
  split; [exact (HT _ _ _ _ Ho Hz)|].
  split; [unfold price; rewrite <- Ey0, <- Ez0; cbn; lia|].
  split; [unfold out_word; now rewrite clip_length, rlive_length|].
  split; [unfold back_word; now rewrite clip_length, rlive_length|].
  split; [exact (proj2 Go)|]. split; [exact (proj2 Gz)|].
  split; [exact LWx|]. split; [exact Lb|].
  split; intros j J; unfold excess, out_word, back_word, D, depth_of;
    rewrite nth_clip; [rewrite Ro|rewrite Rz]; auto.
Qed.

Theorem certify_ok s k bound ps : certify s k bound ps = true ->
  bounds (S (length ps)) s 0 (Some (N.to_nat bound)).
Proof.
  unfold certify. destruct (k <? s) eqn:K; [apply Nat.ltb_lt in K|discriminate].
  destruct (chain s ps leaves) as [g|] eqn:Ch; [|discriminate]. cbv zeta.
  destruct (check_offers k (s - 1 - k) g (gen_offers s k g)) eqn:CO; [|discriminate].
  destruct (build_T s k (s - 1 - k) g (gen_offers s k g)) as [W|] eqn:BT; [|discriminate].
  intro P. pose proof (chain_ok s ps 0 leaves g (base s) Ch) as V. cbn [plus] in V.
  set (c := gen_offers s k g) in *.
  apply (rounded_bound (length ps) s k g (sheet_of g c)
           (available g (expand k (s - 1 - k) (sheet_of g c)) s k) (N.to_nat bound)
           K V (check_offers_ok _ _ _ _ CO)).
  - intros x X. exists x. split; [exact X|]. split; [exact X|].
    split; [|lia]. split; [reflexivity|]. split; reflexivity.
  - intros x y X Y Pa.
    destruct (proj1 (checked_bargain _ _ _ _ _ _ K X Y) Pa) as (Sz&Ro&Rb).
    unfold size in Sz.
    destruct (avail_entry s k g c W x CO BT X ltac:(unfold size;lia))
      as (U&U'&p&HU&Pp&LU&LU'&BU&BU'&LWx&LBx&EU&EU').
    destruct (avail_entry s k g c W y CO BT Y ltac:(unfold size;lia))
      as (Vw&V'&q&HV&Pq&LV&LV'&BV&BV'&LWy&LBy&EV&EV').
    unfold size in *.
    assert (DX:depth s k (way x) = depth_of s k (length (way x))) by reflexivity.
    assert (DY:depth s k (way y) = depth_of s k (length (way y))) by reflexivity.
    assert (DX':depth s k (back x) = depth_of s k (length (way x))) by (unfold depth; rewrite LBx; reflexivity).
    assert (DY':depth s k (back y) = depth_of s k (length (way y))) by (unfold depth; rewrite LBy; reflexivity).
    pose proof (pair_ok_sound s k bound W (length (way x)) (length (way y)) U U' Vw V' p q P
      ltac:(lia) HU HV LV LV' BV BV') as Bd.
    assert (L:(bound <= 1 + p + q)%N).
    { apply Bd.
      - intros i j I J. rewrite LU in I. rewrite EU by exact I. rewrite EV by exact J.
        unfold rectangle in Ro. rewrite <- DX, <- DY. apply Ro; [exact I|exact J].
      - intros i j I J. rewrite LU' in I. rewrite EU' by exact I. rewrite EV' by exact J.
        unfold rectangle in Rb. rewrite <- DX', <- DY'. apply Rb; [rewrite LBx; exact I|rewrite LBy; exact J]. }
    lia.
Qed.
Print Assumptions certify_ok.

(* The levels of slot_bound.cpp without its refined or audit-ten
   columns: combine(g, first, h) for h = 1 .. height-1. *)
Definition slot_plans cap height : list plan :=
  map (fun h =>
    if 13 <=? cap then
      if h =? 5 then Plan 5 [Spec 9 6 3; Spec 10 7 3; Spec 11 8 4]
      else if h =? 4 then Plan 2 [Spec 0 10 1; Spec 0 9 1; Spec 0 11 1]
      else Plan 2 []
    else
      if h =? 5 then Plan 7 (if 9 <=? cap then [Spec 9 6 3] else [])
      else if h =? 4 then Plan 4 [Spec 0 10 1]
      else Plan 4 [])
    (seq 1 (height - 1)).
Lemma slot_plans_length cap height : length (slot_plans cap height) = height - 1.
Proof. unfold slot_plans. now rewrite map_length, seq_length. Qed.
