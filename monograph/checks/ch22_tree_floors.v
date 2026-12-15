(* Chapter twenty-two: two floors for the tree clock.

   A board is the set of nodes that hold a penny.  A move toggles one node.
   A node can be placed or lifted only while every one of its children holds
   a penny, so a leaf can always be toggled.  A placement needs a free slot:
   with room for S pennies the board holds fewer than S before it.  Every
   board of a legal play from the empty board therefore holds at most S.

   The nodes are 0, ..., n - 1 and [kids v] lists the children of v.  The
   complete binary tree of height h is the heap-numbered case: N = 2^(h+1) - 1
   nodes, root 0, and the children of i are 2i + 1 and 2i + 2.

   Reach.  A play from the empty board that ends with the root held takes at
   least 2N - S moves.  Every node had to be placed, because the root needed
   its children, and so on down.  A node toggled once is held at the end, and
   at most S are; every other node that was toggled was toggled twice.  (A
   play that holds the root earlier and goes on is cut there; the floor holds
   for the part up to that time.)

   Clean.  A play from the empty board that ends with the root held alone
   takes at least 4N - 1 - 2S moves.  Cut it at the last placement of the
   root.  Before it every other node was placed and at most S - 1 are held,
   so that part takes at least 2N - 1 - S moves.  After it the root stays put,
   both children are lifted and everything below them is touched and cleared,
   with the board holding at most S at the start and one at the end, so that
   part takes at least 2N - 1 - S moves as well.  The root move makes one more.

     reach_floor                        the reach floor on any graph
     clean_floor                        the clean floor on any graph whose
                                        root is nobody's child
     tree_reach_floor                   2N - S on the complete binary tree
     tree_clean_floor                   4N - 1 - 2S on the complete binary tree
     tree_reach_two_four_is_ten         height 2 in 4 slots: the least is 10
     tree_clean_one_three_is_five       height 1 in 3 slots: the least is 5
     tree_clean_two_five_is_seventeen   height 2 in 5 slots: the least is 17 *)

From Coq Require Import List Arith Lia Bool PeanoNat.
Import ListNotations.

(* ------------------------------------------------------------------ *)
(* Boards, toggles and how often a node is touched.                    *)
(* ------------------------------------------------------------------ *)

Definition board := nat -> bool.

Definition empty : board := fun _ => false.

Definition toggle (v : nat) (b : board) : board :=
  fun u => if u =? v then negb (b u) else b u.

(* The board after a list of moves. *)
Definition run (b : board) (ms : list nat) : board :=
  fold_left (fun c v => toggle v c) ms b.

Definition one (x : bool) : nat := if x then 1 else 0.

(* How many of the moves toggle u. *)
Fixpoint occ (ms : list nat) (u : nat) : nat :=
  match ms with
  | [] => 0
  | x :: r => one (x =? u) + occ r u
  end.

Fixpoint total (f : nat -> nat) (l : list nat) : nat :=
  match l with
  | [] => 0
  | u :: r => f u + total f r
  end.

(* A node is active in a play if the play touches it or it is held at the end. *)
Definition active (b : board) (ms : list nat) (u : nat) : bool :=
  (0 <? occ ms u) || run b ms u.

Lemma run_cons : forall b v ms, run b (v :: ms) = run (toggle v b) ms.
Proof. reflexivity. Qed.

Lemma run_app : forall b ms1 ms2, run b (ms1 ++ ms2) = run (run b ms1) ms2.
Proof. intros b ms1 ms2; unfold run; apply fold_left_app. Qed.

Lemma occ_In : forall ms u, In u ms <-> 0 < occ ms u.
Proof.
  induction ms as [|x r IH]; intros u; cbn [occ In].
  - split; [intros []|lia].
  - destruct (Nat.eqb_spec x u) as [->|E]; cbn [one].
    + split; [lia|intros _; left; reflexivity].
    + rewrite Nat.add_0_l, <- IH.
      split; [intros [H|H]; [congruence|exact H]|intros H; right; exact H].
Qed.

(* A node ends held exactly when it started held or was toggled an odd
   number of times. *)
Lemma run_parity : forall ms b u, run b ms u = xorb (b u) (Nat.odd (occ ms u)).
Proof.
  induction ms as [|x r IH]; intros b u.
  - cbn. destruct (b u); reflexivity.
  - rewrite run_cons, IH. cbn [occ]. unfold toggle.
    destruct (Nat.eqb_spec u x) as [->|E].
    + rewrite Nat.eqb_refl. change (one true + occ r x) with (S (occ r x)).
      rewrite Nat.odd_succ, <- Nat.negb_odd.
      destruct (b x), (Nat.odd (occ r x)); reflexivity.
    + rewrite (proj2 (Nat.eqb_neq x u) (not_eq_sym E)). reflexivity.
Qed.

Lemma run_untouched : forall ms b u, ~ In u ms -> run b ms u = b u.
Proof.
  intros ms b u H. rewrite run_parity.
  assert (E : occ ms u = 0).
  { destruct (occ ms u) eqn:E; [reflexivity|]. exfalso; apply H, occ_In; lia. }
  rewrite E. destruct (b u); reflexivity.
Qed.

Lemma run_changed : forall ms b u, run b ms u <> b u -> In u ms.
Proof.
  intros ms b u H. destruct (in_dec Nat.eq_dec u ms) as [I|I]; [exact I|].
  exfalso; apply H, run_untouched, I.
Qed.

Lemma last_split : forall (x : nat) l, In x l -> exists l1 l2, l = l1 ++ x :: l2 /\ ~ In x l2.
Proof.
  intros x l; induction l as [|a t IH]; intros H; [destruct H|].
  destruct (in_dec Nat.eq_dec x t) as [I|I].
  - destruct (IH I) as [l1 [l2 [-> N]]]. exists (a :: l1), l2. split; [reflexivity|exact N].
  - destruct H as [->|H]; [|contradiction]. exists [], t. split; [reflexivity|exact I].
Qed.

(* ------------------------------------------------------------------ *)
(* The count.  For every node, its touches plus whether it is held at  *)
(* the start and at the end make at least two if it is active.  This   *)
(* needs no rule of the game.                                          *)
(* ------------------------------------------------------------------ *)

Lemma pointwise : forall ms b u,
  2 * one (active b ms u) <= occ ms u + one (b u) + one (run b ms u).
Proof.
  intros ms b u. unfold active. rewrite run_parity.
  destruct (occ ms u) as [|[|k]]; destruct (b u); cbn; lia.
Qed.

Lemma length_filter_cons : forall (f : nat -> bool) a l,
  length (filter f (a :: l)) = one (f a) + length (filter f l).
Proof. intros f a l; cbn; destruct (f a); reflexivity. Qed.

Lemma counting_on : forall b ms dom,
  2 * length (filter (active b ms) dom)
    <= total (occ ms) dom + length (filter b dom) + length (filter (run b ms) dom).
Proof.
  intros b ms dom; induction dom as [|a d IH]; [cbn; lia|].
  rewrite !length_filter_cons. cbn [total]. pose proof (pointwise ms b a). lia.
Qed.

Lemma total_eqb_absent : forall x l, ~ In x l -> total (fun u => one (x =? u)) l = 0.
Proof.
  intros x l H; induction l as [|a d IH]; [reflexivity|]. cbn [total].
  destruct (Nat.eqb_spec x a) as [->|E]; [exfalso; apply H; left; reflexivity|].
  cbn [one]. apply IH. intros I; apply H; right; exact I.
Qed.

Lemma total_eqb_le_one : forall x l, NoDup l -> total (fun u => one (x =? u)) l <= 1.
Proof.
  intros x l H; induction H as [|a d Ha Hd IH]; [cbn; lia|]. cbn [total].
  destruct (Nat.eqb_spec x a) as [->|E]; cbn [one].
  - rewrite total_eqb_absent by exact Ha. lia.
  - lia.
Qed.

(* Over distinct nodes, the touches add up to at most the number of moves. *)
Lemma total_occ : forall dom ms, NoDup dom -> total (occ ms) dom <= length ms.
Proof.
  intros dom ms Hd; induction ms as [|x r IH].
  - cbn. clear Hd. induction dom as [|a d IHd]; cbn; [lia|exact IHd].
  - change (total (fun u => one (x =? u) + occ r u) dom <= S (length r)).
    assert (A : forall l, total (fun u => one (x =? u) + occ r u) l
                          = total (fun u => one (x =? u)) l + total (occ r) l).
    { induction l as [|a d IHd]; cbn; [reflexivity|]. rewrite IHd. lia. }
    rewrite A. pose proof (total_eqb_le_one x dom Hd). lia.
Qed.

Lemma filter_full : forall (f : nat -> bool) l,
  (forall u, In u l -> f u = true) -> length (filter f l) = length l.
Proof.
  intros f l H; induction l as [|a d IH]; [reflexivity|].
  rewrite length_filter_cons, (H a (or_introl eq_refl)), IH; [reflexivity|].
  intros u I; apply H; right; exact I.
Qed.

Lemma filter_or_le : forall (f g : nat -> bool) l,
  length (filter (fun u => f u || g u) l) <= length (filter f l) + length (filter g l).
Proof.
  intros f g l; induction l as [|a d IH]; [cbn; lia|].
  rewrite !length_filter_cons. destruct (f a), (g a); cbn [one orb]; lia.
Qed.

Lemma filter_single : forall (f : nat -> bool) r l,
  NoDup l -> (forall u, In u l -> f u = true -> u = r) -> length (filter f l) <= 1.
Proof.
  intros f r l Hd H.
  change 1 with (length [r]). apply NoDup_incl_length.
  - apply NoDup_filter, Hd.
  - intros u I. apply filter_In in I as [I F]. left; symmetry; exact (H u I F).
Qed.

Lemma filter_empty : forall l, length (filter empty l) = 0.
Proof. intros l; induction l as [|a d IH]; [reflexivity|exact IH]. Qed.

(* ------------------------------------------------------------------ *)
(* The game on a graph given by child lists.                           *)
(* ------------------------------------------------------------------ *)

Section Game.

  Variable n : nat.                    (* the nodes are 0, ..., n - 1 *)
  Variable kids : nat -> list nat.     (* the children of each node *)

  (* How many of the nodes the board holds. *)
  Definition held (b : board) : nat := length (filter b (seq 0 n)).

  (* A node can be toggled while all its children are held; a placement
     needs a free slot. *)
  Definition can_toggle (room : nat) (b : board) (v : nat) : Prop :=
    v < n /\ (forall k, In k (kids v) -> b k = true) /\ (b v = false -> held b < room).

  Fixpoint legal (room : nat) (b : board) (ms : list nat) : Prop :=
    match ms with
    | [] => True
    | v :: rest => can_toggle room b v /\ legal room (toggle v b) rest
    end.

  (* w is v itself or lies below it: toggling v needed w first. *)
  Inductive needs : nat -> nat -> Prop :=
  | needs_here : forall v, needs v v
  | needs_kid : forall v k w, In k (kids v) -> needs k w -> needs v w.

  Lemma legal_app : forall room b ms1 ms2,
    legal room b (ms1 ++ ms2) <-> legal room b ms1 /\ legal room (run b ms1) ms2.
  Proof.
    intros room b ms1 ms2; revert b; induction ms1 as [|v r IH]; intros b.
    - cbn. tauto.
    - cbn [app legal]. rewrite IH, run_cons. tauto.
  Qed.

  Lemma legal_lt : forall room b ms v, legal room b ms -> In v ms -> v < n.
  Proof.
    intros room b ms v; revert b; induction ms as [|x r IH]; intros b L I; [destruct I|].
    destruct L as [[Hx _] L]. destruct I as [->|I]; [exact Hx|exact (IH _ L I)].
  Qed.

  (* A child of a node the play toggles, if the play never touches it,
     was held from the start. *)
  Lemma kid_held : forall room b ms v k,
    legal room b ms -> In v ms -> In k (kids v) -> ~ In k ms -> b k = true.
  Proof.
    intros room b ms v k; revert b; induction ms as [|x r IH]; intros b L I Hk N; [destruct I|].
    destruct L as [[_ [Hkids _]] L].
    assert (Hkx : k <> x) by (intros ->; apply N; left; reflexivity).
    destruct I as [->|I]; [exact (Hkids k Hk)|].
    assert (T : toggle x b k = true).
    { apply (IH _ L I Hk). intros I'; apply N; right; exact I'. }
    unfold toggle in T. rewrite (proj2 (Nat.eqb_neq k x) Hkx) in T. exact T.
  Qed.

  (* What a touched node needs is touched, unless a child is held at both
     the start and the end. *)
  Lemma closure : forall room b ms v w,
    legal room b ms ->
    (forall x k, In k (kids x) -> b k = true -> run b ms k = true -> False) ->
    In v ms -> needs v w -> In w ms.
  Proof.
    intros room b ms v w L Hno Hv Hn. revert Hv.
    induction Hn as [v|v k w Hk Hn IH]; intros Hv; [exact Hv|].
    apply IH. destruct (in_dec Nat.eq_dec k ms) as [I|I]; [exact I|exfalso].
    apply (Hno v k Hk).
    - exact (kid_held room b ms v k L Hv Hk I).
    - rewrite (run_untouched ms b k I). exact (kid_held room b ms v k L Hv Hk I).
  Qed.

  Lemma held_toggle : forall b v,
    held (toggle v b) <= S (held b) /\ (b v = true -> held (toggle v b) <= held b).
  Proof.
    intros b v. unfold held. split.
    - change (S (length (filter b (seq 0 n)))) with (length (v :: filter b (seq 0 n))).
      apply NoDup_incl_length; [apply NoDup_filter, seq_NoDup|].
      intros u I. apply filter_In in I as [I T]. unfold toggle in T.
      destruct (Nat.eqb_spec u v) as [->|E]; [left; reflexivity|].
      right; apply filter_In; split; assumption.
    - intros Hv. apply NoDup_incl_length; [apply NoDup_filter, seq_NoDup|].
      intros u I. apply filter_In in I as [I T]. unfold toggle in T.
      destruct (Nat.eqb_spec u v) as [->|E]; [rewrite Hv in T; discriminate|].
      apply filter_In; split; assumption.
  Qed.

  Lemma held_step : forall room b v, can_toggle room b v -> held (toggle v b) <= room \/ held b > room.
  Proof.
    intros room b v [_ [_ Hroom]]. destruct (held_toggle b v) as [H1 H2].
    destruct (b v) eqn:E.
    - destruct (le_gt_dec (held b) room); [left; specialize (H2 eq_refl); lia|right; lia].
    - left. specialize (Hroom eq_refl). lia.
  Qed.

  (* At most S pennies are down at every time. *)
  Lemma capacity : forall room b ms, legal room b ms -> held b <= room -> held (run b ms) <= room.
  Proof.
    intros room b ms; revert b; induction ms as [|v r IH]; intros b L H; [exact H|].
    destruct L as [C L]. rewrite run_cons. apply (IH _ L).
    destruct (held_step room b v C); [assumption|lia].
  Qed.

  Lemma counting : forall b ms,
    2 * length (filter (active b ms) (seq 0 n)) <= length ms + held b + held (run b ms).
  Proof.
    intros b ms. unfold held.
    pose proof (counting_on b ms (seq 0 n)).
    pose proof (total_occ (seq 0 n) ms (seq_NoDup n 0)). lia.
  Qed.

  Lemma held_from_empty : forall room ms u, legal room empty ms -> run empty ms u = true -> u < n.
  Proof.
    intros room ms u L R. apply (legal_lt room empty ms u L), (run_changed ms empty u).
    rewrite R; discriminate.
  Qed.

  Lemma touched_active : forall b ms u, In u ms -> active b ms u = true.
  Proof.
    intros b ms u I. unfold active. apply occ_In in I. apply Nat.ltb_lt in I. rewrite I. reflexivity.
  Qed.

  (* The reach floor: 2N - S. *)
  Theorem reach_floor : forall room ms root,
    (forall w, w < n -> needs root w) ->
    legal room empty ms -> run empty ms root = true ->
    2 * n <= length ms + room.
  Proof.
    intros room ms root Hall L R.
    assert (Hr : In root ms) by (apply (run_changed ms empty root); rewrite R; discriminate).
    assert (A : length (filter (active empty ms) (seq 0 n)) = n).
    { rewrite filter_full, seq_length; [reflexivity|].
      intros u I. apply in_seq in I. apply touched_active.
      apply (closure room empty ms root u L); [|exact Hr|apply Hall; lia].
      intros x k _ E _; discriminate E. }
    pose proof (counting empty ms) as C.
    pose proof (capacity room empty ms L) as Cap.
    unfold held at 1 in C. rewrite filter_empty in C.
    unfold held at 1 in Cap. rewrite filter_empty in Cap.
    specialize (Cap (Nat.le_0_l room)). lia.
  Qed.

  (* The clean floor: 4N - 1 - 2S, when the root is nobody's child and
     every other node lies below a child of the root. *)
  Theorem clean_floor : forall room ms root,
    root < n ->
    (forall v, ~ In root (kids v)) ->
    (forall w, w < n -> w <> root -> exists c, In c (kids root) /\ needs c w) ->
    legal room empty ms ->
    (forall u, u < n -> (run empty ms u = true <-> u = root)) ->
    4 * n <= length ms + 2 * room + 1.
  Proof.
    intros room ms r Hr Hnokid Hsub L F.
    assert (Hin : In r ms).
    { apply (run_changed ms empty r). rewrite (proj2 (F r Hr) eq_refl). discriminate. }
    destruct (last_split r ms Hin) as [ms1 [ms2 [Ems Hn2]]].
    pose proof L as L0. rewrite Ems in L, F.
    apply legal_app in L as [L1 L2]. destruct L2 as [Cr L2].
    set (b := run empty ms1) in *.
    set (b' := toggle r b) in *.
    assert (E : forall u, run empty (ms1 ++ r :: ms2) u = run b' ms2 u)
      by (intros u; rewrite run_app; reflexivity).
    (* The root move is a placement. *)
    assert (Hbr : b r = false).
    { assert (T : run b' ms2 r = true) by (rewrite <- E; apply F; [exact Hr|reflexivity]).
      rewrite (run_untouched ms2 b' r Hn2) in T. unfold b', toggle in T.
      rewrite Nat.eqb_refl in T. destruct (b r); [discriminate|reflexivity]. }
    destruct Cr as [_ [Hkids Hroom]]. specialize (Hroom Hbr).
    (* The children of the root are held before it, so placed from empty. *)
    assert (Hc : forall c, In c (kids r) -> In c ms1 /\ c < n /\ c <> r /\ b c = true).
    { intros c Hc. pose proof (Hkids c Hc) as Bc.
      assert (I : In c ms1) by (apply (run_changed ms1 empty c); fold b; rewrite Bc; discriminate).
      split; [exact I|split; [exact (legal_lt room empty ms1 c L1 I)|split; [|exact Bc]]].
      intros ->; exact (Hnokid r Hc). }
    (* Before the root move: every other node is touched. *)
    assert (A1 : n <= length (filter (active empty ms1) (seq 0 n)) + 1).
    { pose proof (filter_or_le (active empty ms1) (fun u => u =? r) (seq 0 n)) as Hor.
      rewrite filter_full, seq_length in Hor.
      - pose proof (filter_single (fun u => u =? r) r (seq 0 n) (seq_NoDup n 0)) as Hs.
        assert (Hs' : length (filter (fun u => u =? r) (seq 0 n)) <= 1)
          by (apply Hs; intros u _ T; apply Nat.eqb_eq, T).
        lia.
      - intros u I. apply in_seq in I.
        destruct (Nat.eqb_spec u r) as [->|Hur]; [apply orb_true_r|].
        destruct (Hsub u ltac:(lia) Hur) as [c [Hcr Hcu]].
        destruct (Hc c Hcr) as [Ic _].
        rewrite (touched_active empty ms1 u); [reflexivity|].
        apply (closure room empty ms1 c u L1); [|exact Ic|exact Hcu].
        intros x k _ Ek _; discriminate Ek. }
    (* After the root move: every node is active. *)
    assert (A2 : length (filter (active b' ms2) (seq 0 n)) = n).
    { rewrite filter_full, seq_length; [reflexivity|].
      intros u I. apply in_seq in I.
      destruct (Nat.eqb_spec u r) as [->|Hur].
      - unfold active. rewrite <- E, (proj2 (F r Hr) eq_refl). apply orb_true_r.
      - destruct (Hsub u ltac:(lia) Hur) as [c [Hcr Hcu]].
        destruct (Hc c Hcr) as [_ [Hcn [Hcneq Bc]]].
        assert (Ic : In c ms2).
        { apply (run_changed ms2 b' c). unfold b' at 2, toggle.
          rewrite (proj2 (Nat.eqb_neq c r) Hcneq), Bc, <- E.
          destruct (run empty (ms1 ++ r :: ms2) c) eqn:Rc; [|discriminate].
          exfalso; apply Hcneq, F; [exact Hcn|exact Rc]. }
        apply touched_active.
        apply (closure room b' ms2 c u L2); [|exact Ic|exact Hcu].
        intros x k Hk _ Rk. rewrite <- E in Rk.
        assert (Hkn : k < n) by (rewrite Ems in L0; exact (held_from_empty room _ k L0 Rk)).
        apply (proj1 (F k Hkn)) in Rk. subst k. exact (Hnokid x Hk). }
    pose proof (counting empty ms1) as C1.
    pose proof (counting b' ms2) as C2.
    unfold held at 1 in C1. rewrite filter_empty in C1. fold b in C1.
    assert (Hb' : held b' <= room).
    { destruct (held_toggle b r) as [H1 _]. unfold b'. lia. }
    assert (Hend : held (run b' ms2) <= 1).
    { apply (filter_single _ r _ (seq_NoDup n 0)).
      intros u I T. apply in_seq in I. rewrite <- E in T. apply F; [lia|exact T]. }
    rewrite Ems, app_length. cbn [length]. lia.
  Qed.

  (* A checker that computes legality, for the worked plays. *)
  Definition can_toggleb (room : nat) (b : board) (v : nat) : bool :=
    (v <? n) && forallb b (kids v) && (b v || (held b <? room)).

  Fixpoint legalb (room : nat) (b : board) (ms : list nat) : bool :=
    match ms with
    | [] => true
    | v :: rest => can_toggleb room b v && legalb room (toggle v b) rest
    end.

  Lemma legalb_sound : forall room b ms, legalb room b ms = true -> legal room b ms.
  Proof.
    intros room b ms; revert b; induction ms as [|v r IH]; intros b H; [exact I|].
    cbn [legalb] in H. apply andb_true_iff in H as [H1 H2].
    split; [|exact (IH _ H2)].
    unfold can_toggleb in H1. apply andb_true_iff in H1 as [H1 H3].
    apply andb_true_iff in H1 as [H0 Hf].
    split; [apply Nat.ltb_lt, H0|split].
    - intros k Hk. rewrite forallb_forall in Hf. exact (Hf k Hk).
    - intros Hv. rewrite Hv in H3. apply Nat.ltb_lt, H3.
  Qed.

End Game.

Lemma needs_last : forall kids v p w, needs kids v p -> In w (kids p) -> needs kids v w.
Proof.
  intros kids v p w Hn Hw. induction Hn as [p|v k p Hk Hn IH].
  - exact (needs_kid kids p w w Hw (needs_here kids w)).
  - exact (needs_kid kids v k w Hk (IH Hw)).
Qed.

Lemma needs_inv : forall kids v w, needs kids v w ->
  v = w \/ exists k, In k (kids v) /\ needs kids k w.
Proof. intros kids v w H. destruct H as [v|v k w Hk Hn]; [left; reflexivity|right; exists k; auto]. Qed.

Lemma alone_check : forall n (b : board) r,
  forallb (fun u => Bool.eqb (b u) (u =? r)) (seq 0 n) = true ->
  forall u, u < n -> (b u = true <-> u = r).
Proof.
  intros n b r H u Hu. rewrite forallb_forall in H.
  specialize (H u (proj2 (in_seq n 0 u) (conj (Nat.le_0_l u) Hu))).
  apply Bool.eqb_prop in H. rewrite H. apply Nat.eqb_eq.
Qed.

(* ------------------------------------------------------------------ *)
(* The complete binary tree.                                           *)
(* ------------------------------------------------------------------ *)

(* Heap numbering: the children of i are 2i + 1 and 2i + 2, when they are nodes. *)
Definition heap_kids (n i : nat) : list nat :=
  if 2 * i + 2 <? n then [2 * i + 1; 2 * i + 2] else [].

(* The complete binary tree of height h has 2^(h+1) - 1 nodes. *)
Definition tree_size (h : nat) : nat := 2 ^ (h + 1) - 1.

Lemma tree_size_odd : forall h, tree_size h = 2 * (2 ^ h - 1) + 1.
Proof.
  intros h. unfold tree_size. rewrite Nat.pow_add_r. cbn [Nat.pow].
  pose proof (Nat.pow_nonzero 2 h ltac:(lia)). lia.
Qed.

Lemma heap_root_not_kid : forall n v, ~ In 0 (heap_kids n v).
Proof.
  intros n v. unfold heap_kids. destruct (2 * v + 2 <? n); cbn; [|tauto].
  intros [H|[H|[]]]; lia.
Qed.

(* In a heap of odd size every node lies below the root. *)
Lemma heap_all_needed : forall m w, w < 2 * m + 1 -> needs (heap_kids (2 * m + 1)) 0 w.
Proof.
  intros m.
  assert (G : forall k w, w <= k -> w < 2 * m + 1 -> needs (heap_kids (2 * m + 1)) 0 w).
  { induction k as [|k IH]; intros w Hle Hw.
    - replace w with 0 by lia. apply needs_here.
    - destruct w as [|w']; [apply needs_here|].
      destruct (Nat.Even_or_Odd (S w')) as [[p Hp]|[p Hp]].
      + (* S w' = 2 p, so its parent is p - 1 *)
        apply (needs_last _ 0 (p - 1)); [apply IH; lia|].
        unfold heap_kids.
        rewrite (proj2 (Nat.ltb_lt (2 * (p - 1) + 2) (2 * m + 1)) ltac:(lia)).
        right; left; lia.
      + (* S w' = 2 p + 1, so its parent is p *)
        apply (needs_last _ 0 p); [apply IH; lia|].
        unfold heap_kids.
        rewrite (proj2 (Nat.ltb_lt (2 * p + 2) (2 * m + 1)) ltac:(lia)).
        left; lia. }
  intros w Hw. exact (G w w (le_n w) Hw).
Qed.

Theorem tree_reach_floor : forall h room ms,
  legal (tree_size h) (heap_kids (tree_size h)) room empty ms ->
  run empty ms 0 = true ->
  2 * tree_size h - room <= length ms.
Proof.
  intros h room ms L R.
  assert (Hall : forall w, w < tree_size h -> needs (heap_kids (tree_size h)) 0 w).
  { rewrite tree_size_odd. apply heap_all_needed. }
  pose proof (reach_floor _ _ room ms 0 Hall L R). lia.
Qed.

Theorem tree_clean_floor : forall h room ms,
  legal (tree_size h) (heap_kids (tree_size h)) room empty ms ->
  (forall u, u < tree_size h -> (run empty ms u = true <-> u = 0)) ->
  4 * tree_size h - 1 - 2 * room <= length ms.
Proof.
  intros h room ms L F.
  assert (Hall : forall w, w < tree_size h -> needs (heap_kids (tree_size h)) 0 w).
  { rewrite tree_size_odd. apply heap_all_needed. }
  assert (Hsub : forall w, w < tree_size h -> w <> 0 ->
            exists c, In c (heap_kids (tree_size h) 0) /\ needs (heap_kids (tree_size h)) c w).
  { intros w Hw Hw0. destruct (needs_inv _ _ _ (Hall w Hw)) as [E|Ex]; [congruence|exact Ex]. }
  assert (Hr : 0 < tree_size h) by (rewrite tree_size_odd; lia).
  pose proof (clean_floor _ _ room ms 0 Hr (heap_root_not_kid _) Hsub L F). lia.
Qed.

(* ------------------------------------------------------------------ *)
(* The floors are met: three worked plays.                             *)
(* ------------------------------------------------------------------ *)

(* Height 2: root 0, children 1 and 2, leaves 3, 4 (under 1) and 5, 6
   (under 2).  In 4 slots: LL, LR, L, lift LL, RL, RR, lift LR, R, lift RL,
   root.  That is 2 * 7 - 4 = 10 moves. *)
Definition reach_two_four : list nat := [3; 4; 1; 3; 5; 6; 4; 2; 5; 0].

Theorem tree_reach_two_four_is_ten :
  legal (tree_size 2) (heap_kids (tree_size 2)) 4 empty reach_two_four /\
  run empty reach_two_four 0 = true /\
  length reach_two_four = 2 * tree_size 2 - 4 /\
  length reach_two_four = 10 /\
  (forall ms, legal (tree_size 2) (heap_kids (tree_size 2)) 4 empty ms ->
     run empty ms 0 = true -> 10 <= length ms).
Proof.
  split; [apply legalb_sound; vm_compute; reflexivity|].
  split; [vm_compute; reflexivity|].
  split; [vm_compute; reflexivity|].
  split; [reflexivity|].
  intros ms L R. pose proof (tree_reach_floor 2 4 ms L R) as H.
  unfold tree_size in H. cbn in H. lia.
Qed.

(* Height 1 in 3 slots: both leaves, the root, lift both leaves.  That is
   4 * 3 - 1 - 2 * 3 = 5 moves. *)
Definition clean_one_three : list nat := [1; 2; 0; 1; 2].

Theorem tree_clean_one_three_is_five :
  legal (tree_size 1) (heap_kids (tree_size 1)) 3 empty clean_one_three /\
  (forall u, u < tree_size 1 -> (run empty clean_one_three u = true <-> u = 0)) /\
  length clean_one_three = 4 * tree_size 1 - 1 - 2 * 3 /\
  length clean_one_three = 5 /\
  (forall ms, legal (tree_size 1) (heap_kids (tree_size 1)) 3 empty ms ->
     (forall u, u < tree_size 1 -> (run empty ms u = true <-> u = 0)) -> 5 <= length ms).
Proof.
  split; [apply legalb_sound; vm_compute; reflexivity|].
  split; [apply alone_check; vm_compute; reflexivity|].
  split; [vm_compute; reflexivity|].
  split; [reflexivity|].
  intros ms L F. pose proof (tree_clean_floor 1 3 ms L F) as H.
  unfold tree_size in H. cbn in H. lia.
Qed.

(* Height 2 in 5 slots: get both children with four pennies down in 8
   moves, place the root, and clear the rest in 8 more.  That is
   4 * 7 - 1 - 2 * 5 = 17 moves. *)
Definition clean_two_five : list nat :=
  [3; 4; 1; 3; 4; 5; 6; 2; 0; 2; 6; 5; 4; 3; 1; 4; 3].

Theorem tree_clean_two_five_is_seventeen :
  legal (tree_size 2) (heap_kids (tree_size 2)) 5 empty clean_two_five /\
  (forall u, u < tree_size 2 -> (run empty clean_two_five u = true <-> u = 0)) /\
  length clean_two_five = 4 * tree_size 2 - 1 - 2 * 5 /\
  length clean_two_five = 17 /\
  (forall ms, legal (tree_size 2) (heap_kids (tree_size 2)) 5 empty ms ->
     (forall u, u < tree_size 2 -> (run empty ms u = true <-> u = 0)) -> 17 <= length ms).
Proof.
  split; [apply legalb_sound; vm_compute; reflexivity|].
  split; [apply alone_check; vm_compute; reflexivity|].
  split; [vm_compute; reflexivity|].
  split; [reflexivity|].
  intros ms L F. pose proof (tree_clean_floor 2 5 ms L F) as H.
  unfold tree_size in H. cbn in H. lia.
Qed.

Print Assumptions reach_floor.
Print Assumptions clean_floor.
Print Assumptions tree_reach_floor.
Print Assumptions tree_clean_floor.
Print Assumptions tree_reach_two_four_is_ten.
Print Assumptions tree_clean_one_three_is_five.
Print Assumptions tree_clean_two_five_is_seventeen.

(* Root occupancy may fall again. The certification floor needs only
   the rising edge. Here the meter counts root touches, not erasures. *)
Require Import UniversalCertificationCost.

Definition root_meter : CertificationSystem.
Proof.
  refine (mk_cert_system board nat (fun b v => toggle v b)
    (fun v => one (v =? 0)) (fun b => b 0) _).
  intros b v off on. unfold toggle in on. rewrite Nat.eqb_sym in on.
  destruct (v =? 0); [simpl; lia | congruence].
Defined.

Lemma meter_run (ms : list nat) (b : board) :
  cs_run root_meter ms b = run b ms.
Proof.
  unfold run. revert b. induction ms; intros; simpl; auto.
Qed.

Lemma meter_cost (ms : list nat) :
  cs_total_cost root_meter ms = occ ms 0.
Proof. induction ms; simpl; congruence. Qed.

Theorem root_touch_and_time h room ms :
  legal (tree_size h) (heap_kids (tree_size h)) room empty ms ->
  cs_cert root_meter (cs_run root_meter ms empty) = true ->
  1 <= occ ms 0 /\ 2 * tree_size h - room <= length ms.
Proof.
  intros L F. split.
  - rewrite <- meter_cost. exact (universal_nfi_any_substrate root_meter ms empty eq_refl F).
  - rewrite meter_run in F. exact (tree_reach_floor h room ms L F).
Qed.
Print Assumptions root_touch_and_time.
