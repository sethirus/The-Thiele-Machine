(* SCOPE NOTE: standalone proof scope. The five-register clock's lower bounds, replayed in the Coq kernel. The board moves, the two-bit reduction and the attaining plays are imported from ch22_mixexact. *)
(* No certificate is read. The checker below rebuilds every time layer of the
   two-bit five-register game from the empty board up to tick 104, inside the
   kernel, and checks each layer against the target times. It is ordinary
   Gallina on inductive data (no machine integers, no extraction), it is
   proved sound below, and the one computation, replay_accepts, is checked by
   the kernel with vm_compute when the proof is closed. *)
Require Import ch22_mixexact.
From Coq Require Import List Arith Lia NArith Bool PArith Sorting.Permutation.
Import ListNotations.

Module KernelReplay.
Import TickCount PairReduction.

(* A register of a two-bit board: empty, one bit h, or two bits h > l.
   Bits are numbered from one, so bit h is the positive number h. *)
Inductive reg := Z0 | One (h : positive) | Two (h l : positive).
Definition board := list reg.

Definition toggle (x : reg) (b : positive) : option reg :=
  match x with
  | Z0 => Some (One b)
  | One h => match Pos.compare b h with Eq => Some Z0 | Lt => Some (Two h b) | Gt => Some (Two b h) end
  | Two h l => if Pos.eqb b h then Some (One l) else if Pos.eqb b l then Some (One h) else None
  end.

(* Any total preorder will do for sorting; it only merges boards that differ
   by the order of their registers. *)
Definition regle (x y : reg) : bool :=
  match x, y with
  | Z0, _ => true | _, Z0 => false
  | One h, One h' => Pos.leb h h' | One h, Two h' _ => Pos.leb h h'
  | Two h _, One h' => Pos.ltb h h'
  | Two h l, Two h' l' => match Pos.compare h h' with Lt => true | Gt => false | Eq => Pos.leb l l' end
  end.
Fixpoint ins (x : reg) (R : board) : board :=
  match R with [] => [x] | y :: R' => if regle x y then x :: R else y :: ins x R' end.

(* The bits a register may toggle: bit one, and bit h+1 for each other register holding h alone. *)
Fixpoint singles (R : board) : list positive :=
  match R with [] => [] | One h :: R' => Pos.succ h :: singles R' | _ :: R' => singles R' end.
Fixpoint tog_all (x : reg) (others : board) (bits : list positive) (acc : list board) : list board :=
  match bits with
  | [] => acc
  | b :: bs => match toggle x b with
               | Some y => tog_all x others bs (ins y others :: acc)
               | None => tog_all x others bs acc end
  end.
Fixpoint succs_aux (before after : board) (acc : list board) : list board :=
  match after with
  | [] => acc
  | x :: after' =>
      let others := rev_append before after' in
      succs_aux (x :: before) after' (tog_all x others (xH :: singles others) acc)
  end.
Definition succs (B : board) : list board := succs_aux [] B [].

(* Sets of boards: a trie that branches on one register per level. *)
Inductive bm := BL | BN (here : bool) (z : bm) (one : pt) (two : pt2)
with pt := PL | PN (c : bm) (l r : pt)
with pt2 := QL | QN (c : pt) (l r : pt2).

Fixpoint ptget (p : positive) (m : pt) : bm :=
  match m with PL => BL | PN c l r => match p with xH => c | xO q => ptget q l | xI q => ptget q r end end.
Fixpoint qtget (p : positive) (m : pt2) : pt :=
  match m with QL => PL | QN c l r => match p with xH => c | xO q => qtget q l | xI q => qtget q r end end.
Fixpoint ptset (p : positive) (c : bm) (m : pt) : pt :=
  match m with
  | PL => match p with xH => PN c PL PL | xO q => PN BL (ptset q c PL) PL | xI q => PN BL PL (ptset q c PL) end
  | PN c0 l r => match p with xH => PN c l r | xO q => PN c0 (ptset q c l) r | xI q => PN c0 l (ptset q c r) end
  end.
Fixpoint qtset (p : positive) (c : pt) (m : pt2) : pt2 :=
  match m with
  | QL => match p with xH => QN c QL QL | xO q => QN PL (qtset q c QL) QL | xI q => QN PL QL (qtset q c QL) end
  | QN c0 l r => match p with xH => QN c l r | xO q => QN c0 (qtset q c l) r | xI q => QN c0 l (qtset q c r) end
  end.
Definition child (x : reg) (t : bm) : bm :=
  match t with
  | BL => BL
  | BN _ z one two => match x with Z0 => z | One h => ptget h one | Two h l => ptget l (qtget h two) end
  end.
Fixpoint mem (B : board) (t : bm) : bool :=
  match B with
  | [] => match t with BL => false | BN b _ _ _ => b end
  | x :: B' => mem B' (child x t)
  end.
Definition setchild (x : reg) (c : bm) (t : bm) : bm :=
  match t with
  | BL => match x with
          | Z0 => BN false c PL QL
          | One h => BN false BL (ptset h c PL) QL
          | Two h l => BN false BL PL (qtset h (ptset l c PL) QL) end
  | BN b z one two => match x with
          | Z0 => BN b c one two
          | One h => BN b z (ptset h c one) two
          | Two h l => BN b z one (qtset h (ptset l c (qtget h two)) two) end
  end.
Fixpoint add (B : board) (t : bm) : bm :=
  match B with
  | [] => match t with BL => BN true BL PL QL | BN _ z one two => BN true z one two end
  | x :: B' => setchild x (add B' (child x t)) t
  end.
(* Add a board, or say that it is already there. *)
Fixpoint addn (B : board) (t : bm) : option bm :=
  match B with
  | [] => match t with BL => Some (BN true BL PL QL) | BN true _ _ _ => None | BN false z o w => Some (BN true z o w) end
  | x :: B' => match addn B' (child x t) with None => None | Some c => Some (setchild x c t) end
  end.

(* One layer: every successor that is in neither the previous layer nor, so far,
   in the next one is added to the next one. *)
Definition visit (prevM : bm) (st : bm * list board) (Q : board) : bm * list board :=
  if mem Q prevM then st else
  match addn Q (fst st) with None => st | Some nM => (nM, Q :: snd st) end.
Fixpoint expand (prevM : bm) (cur : list board) (st : bm * list board) : bm * list board :=
  match cur with [] => st | B :: cur' => expand prevM cur' (fold_left (visit prevM) (succs B) st) end.

(* The target times from tick 29 on, for answers 16 to 31; thr d is the
   least answer whose time exceeds d. A board at layer d must not hold such
   an answer, or any later one, alone. *)
Definition times := [29;33;37;41;45;49;53;57;61;65;71;77;83;89;97;105].
Fixpoint thr (d k : nat) (ts : list nat) : nat :=
  match ts with [] => k | t :: ts' => if d <? t then k else thr d (S k) ts' end.
Definition safe_board (th : positive) (B : board) : bool :=
  forallb (fun x => match x with One h => Pos.ltb h th | _ => true end) B.

(* An if, not a conjunction: the recursive call must be a tail call, or the
   virtual machine would keep every earlier layer alive. *)
Fixpoint run (fuel d : nat) (prevM curM : bm) (cur : list board) : bool :=
  if forallb (safe_board (Pos.of_nat (thr d 16 times))) cur then
    match fuel with
    | O => true
    | S f => match expand prevM cur (BL, []) with (nM, n) => run f (S d) curM nM n end
    end
  else false.
Definition start : board := [Z0; Z0; Z0; Z0; Z0].

(* ---------------------------------------------------------------- *)
(* What the registers mean.                                          *)
(* ---------------------------------------------------------------- *)
Definition E (p : positive) : N := e (Pos.to_nat p).
Definition dec (x : reg) : N :=
  match x with Z0 => 0%N | One h => E h | Two h l => N.lxor (E h) (E l) end.
Definition wf (x : reg) : Prop := match x with Two h l => (l < h)%positive | _ => True end.

Lemma E_inj a b : E a = E b -> a = b.
Proof. unfold E; intro H; apply e_inj in H; now apply Pos2Nat.inj. Qed.
Lemma tb_E a k : tb (E a) k = (k =? Pos.to_nat a).
Proof. unfold E; apply tb_e. Qed.

Lemma toggle_ok x b y : wf x -> toggle x b = Some y -> dec y = N.lxor (dec x) (E b) /\ wf y.
Proof.
  intros W T; destruct x as [|h|h l]; cbn [toggle] in T.
  - injection T as <-; split; [cbn [dec]; now rewrite N.lxor_0_l|exact I].
  - destruct (Pos.compare b h) eqn:C; injection T as <-.
    + apply Pos.compare_eq_iff in C; subst; split; [cbn [dec]; now rewrite N.lxor_nilpotent|exact I].
    + split; [reflexivity|exact C].
    + split; [cbn [dec]; apply N.lxor_comm|cbn [wf]; now apply Pos.gt_lt].
  - destruct (Pos.eqb b h) eqn:B1; [|destruct (Pos.eqb b l) eqn:B2]; try discriminate; injection T as <-.
    + apply Pos.eqb_eq in B1; subst; split; [cbn [dec]|exact I].
      now rewrite (N.lxor_comm (E h) (E l)), xor_cancel.
    + apply Pos.eqb_eq in B2; subst; split; [cbn [dec]; now rewrite xor_cancel|exact I].
Qed.

Lemma simple_two v i j : simple v = true -> i <> j -> tb v i = true -> tb v j = true -> False.
Proof.
  intros S D I J. destruct (simple_cases v S) as [->|[a ->]].
  - now rewrite tb_0 in I.
  - rewrite tb_e in I, J. apply Nat.eqb_eq in I, J. lia.
Qed.

Lemma thin_three v a b c : a <> b -> b <> c -> a <> c ->
  tb v a = true -> tb v b = true -> tb v c = true -> thin v = false.
Proof.
  intros AB BC AC A B C. unfold thin.
  destruct (simple v) eqn:S1; [exfalso; exact (simple_two v a b S1 AB A B)|].
  destruct (simple (N.ldiff v (e (lead v)))) eqn:S2; [exfalso|reflexivity].
  set (m := lead v) in S2.
  assert (K : forall x, x <> m -> tb v x = true -> tb (N.ldiff v (e m)) x = true).
  { intros x X V. rewrite tb_ldiff, tb_e, V. apply Nat.eqb_neq in X. now rewrite X. }
  destruct (Nat.eq_dec a m) as [->|Am].
  - exact (simple_two _ b c S2 BC (K b ltac:(lia) B) (K c ltac:(lia) C)).
  - destruct (Nat.eq_dec b m) as [->|Bm].
    + exact (simple_two _ a c S2 AC (K a Am A) (K c ltac:(lia) C)).
    + exact (simple_two _ a b S2 AB (K a Am A) (K b Bm B)).
Qed.

Lemma toggle_none x b : wf x -> toggle x b = None -> thin (N.lxor (dec x) (E b)) = false.
Proof.
  intros W T; destruct x as [|h|h l]; cbn [toggle] in T.
  - discriminate.
  - destruct (Pos.compare b h); discriminate.
  - destruct (Pos.eqb b h) eqn:B1; [discriminate|]. destruct (Pos.eqb b l) eqn:B2; [discriminate|].
    apply Pos.eqb_neq in B1, B2. cbn in W.
    assert (HL : Pos.to_nat h <> Pos.to_nat l) by (intro H; apply Pos2Nat.inj in H; subst; now apply Pos.lt_irrefl in W).
    assert (BH : Pos.to_nat b <> Pos.to_nat h) by (intro H; now apply Pos2Nat.inj in H).
    assert (BL' : Pos.to_nat b <> Pos.to_nat l) by (intro H; now apply Pos2Nat.inj in H).
    apply (thin_three _ (Pos.to_nat h) (Pos.to_nat l) (Pos.to_nat b)); try lia; cbn [dec];
      rewrite !tb_xor, !tb_E, !Nat.eqb_refl;
      repeat match goal with
             | |- context [Pos.to_nat ?x =? Pos.to_nat ?y] =>
                 let F := fresh in assert (F : (Pos.to_nat x =? Pos.to_nat y) = false) by (apply Nat.eqb_neq; lia);
                 rewrite F; clear F
             end; reflexivity.
Qed.

Lemma dec_unit x k : dec x = e k -> exists h, x = One h /\ Pos.to_nat h = k.
Proof.
  destruct x as [|h|h l]; cbn [dec]; intro H.
  - exfalso; exact (e_nonzero k (eq_sym H)).
  - exists h; split; [reflexivity|now apply e_inj].
  - exfalso; exact (WholeClock.one_flip_between_units _ _ _ H).
Qed.

(* ---------------------------------------------------------------- *)
(* The successor list contains every two-bit move, up to order.      *)
(* ---------------------------------------------------------------- *)
Lemma ins_perm x R : Permutation (ins x R) (x :: R).
Proof.
  induction R as [|y R IH]; cbn [ins]; [auto|]. destruct (regle x y); [auto|].
  eapply perm_trans; [apply perm_skip; exact IH|apply perm_swap].
Qed.
Lemma singles_in h R : In (One h) R -> In (Pos.succ h) (singles R).
Proof.
  induction R as [|x R IH]; [contradiction|]. intros [E0|I]; [subst x; now left|].
  destruct x; cbn [singles]; auto. right; auto.
Qed.
Lemma tog_keep x others bits acc S : In S acc -> In S (tog_all x others bits acc).
Proof.
  revert acc; induction bits as [|b bs IH]; intros acc I; cbn [tog_all]; auto.
  destruct (toggle x b); apply IH; auto. right; auto.
Qed.
Lemma tog_hit x others bits acc b y : In b bits -> toggle x b = Some y ->
  In (ins y others) (tog_all x others bits acc).
Proof.
  revert acc; induction bits as [|c bs IH]; intros acc I T; [contradiction|]. cbn [tog_all].
  destruct I as [<-|I].
  - rewrite T. apply tog_keep. now left.
  - destruct (toggle x c); apply IH; auto.
Qed.
Lemma aux_keep before after acc S : In S acc -> In S (succs_aux before after acc).
Proof.
  revert before acc; induction after as [|x after IH]; intros before acc I; cbn [succs_aux]; auto.
  apply IH, tog_keep, I.
Qed.
Lemma aux_hit A x C b y : forall before acc, toggle x b = Some y ->
  In b (xH :: singles (rev_append (rev A ++ before) C)) ->
  In (ins y (rev_append (rev A ++ before) C)) (succs_aux before (A ++ x :: C) acc).
Proof.
  induction A as [|a A IH]; intros before acc T I.
  - cbn [app rev succs_aux] in *. apply aux_keep. eapply tog_hit; eauto.
  - cbn [app succs_aux]. replace (rev (a :: A) ++ before) with (rev A ++ a :: before) in *
      by (cbn [rev]; rewrite <- app_assoc; reflexivity).
    now apply IH.
Qed.
Lemma succs_hit A x C b y : toggle x b = Some y -> In b (xH :: singles (A ++ C)) ->
  In (ins y (A ++ C)) (succs (A ++ x :: C)).
Proof.
  intros T I. unfold succs.
  assert (R : rev_append (rev A ++ []) C = A ++ C) by (now rewrite app_nil_r, rev_append_rev, rev_involutive).
  rewrite <- R in I |- *. exact (aux_hit A x C b y [] [] T I).
Qed.

Lemma tog_wf x others bits acc : wf x -> (forall z, In z others -> wf z) ->
  forall S, In S (tog_all x others bits acc) -> In S acc \/ forall z, In z S -> wf z.
Proof.
  intros W O; revert acc; induction bits as [|b bs IH]; intros acc S I; cbn [tog_all] in I; auto.
  destruct (toggle x b) as [y|] eqn:T; [|now apply IH].
  destruct (IH _ _ I) as [[<-|J]|J]; auto. right. intros z Z.
  apply (Permutation_in _ (ins_perm y others)) in Z. destruct Z as [<-|Z]; auto.
  exact (proj2 (toggle_ok _ _ _ W T)).
Qed.
Lemma aux_wf before after acc : (forall z, In z before -> wf z) -> (forall z, In z after -> wf z) ->
  forall S, In S (succs_aux before after acc) -> In S acc \/ forall z, In z S -> wf z.
Proof.
  revert before acc; induction after as [|x after IH]; intros before acc Wb Wa S I; cbn [succs_aux] in I; auto.
  destruct (IH (x :: before) _ ltac:(intros z [<-|Z]; auto using in_eq, in_cons) ltac:(intros z Z; auto using in_cons) S I)
    as [J|J]; auto.
  eapply tog_wf in J; eauto using in_eq.
  intros z Z. rewrite rev_append_rev, in_app_iff, <- in_rev in Z. destruct Z; auto using in_cons.
Qed.
Lemma succs_wf B S : (forall z, In z B -> wf z) -> In S (succs B) -> forall z, In z S -> wf z.
Proof. intros W I. destruct (aux_wf [] B [] ltac:(contradiction) W S I) as [[]|J]; exact J. Qed.

Lemma complete B Q : (forall z, In z B -> wf z) -> pstep (map dec B) Q 0 ->
  Forall (fun x => thin x = true) Q -> exists S, In S (succs B) /\ Permutation Q (map dec S).
Proof.
  intros W P F.
  assert (G : exists A r C k, map dec B = A ++ r :: C /\ Q = A ++ N.lxor r (e k) :: C /\
    (k = 1 \/ 2 <= k /\ In (e (k - 1)) (A ++ C))).
  { inversion P; subst; [exists A, r, B0, 1|exists A, r, B0, k]; auto. }
  clear P. destruct G as (A & r & C & k & HB & -> & K).
  apply map_eq_app in HB as (A' & XC & -> & MA & MX).
  apply map_eq_cons in MX as (x & C' & -> & Dx & MC).
  assert (Wx : wf x) by (apply W, in_elt).
  assert (Thin : thin (N.lxor r (e k)) = true) by (rewrite Forall_forall in F; exact (F _ (in_elt _ _ _))).
  assert (Bit : exists b, Pos.to_nat b = k /\ In b (xH :: singles (A' ++ C'))).
  { destruct K as [->|[K I]].
    - exists xH; split; [reflexivity|now left].
    - rewrite <- MA, <- MC, <- map_app in I. apply in_map_iff in I as (z & Dz & Z).
      destruct (dec_unit z (k - 1) Dz) as (h & -> & Hh).
      exists (Pos.succ h); split; [rewrite Pos2Nat.inj_succ; lia|right; now apply singles_in]. }
  destruct Bit as (b & Hb & Ib).
  destruct (toggle x b) as [y|] eqn:T.
  - exists (ins y (A' ++ C')); split; [exact (succs_hit A' x C' b y T Ib)|].
    destruct (toggle_ok _ _ _ Wx T) as [Dy _].
    rewrite <- MA, <- MC. unfold E in Dy. rewrite Hb, Dx in Dy. rewrite <- Dy.
    eapply perm_trans; [|apply Permutation_map, Permutation_sym, ins_perm].
    cbn [map]. rewrite map_app. apply Permutation_sym, Permutation_middle.
  - exfalso. pose proof (toggle_none _ _ Wx T) as N0. unfold E in N0. rewrite Hb, Dx in N0. congruence.
Qed.

(* ---------------------------------------------------------------- *)
(* The trie.                                                         *)
(* ---------------------------------------------------------------- *)
Definition reg_eq_dec (x y : reg) : {x = y} + {x <> y}.
Proof. decide equality; apply Pos.eq_dec. Defined.

Lemma ptget_empty p : ptget p PL = BL.
Proof. destruct p; reflexivity. Qed.
Lemma qtget_empty p : qtget p QL = PL.
Proof. destruct p; reflexivity. Qed.
Lemma ptget_set p q c m : ptget p (ptset q c m) = if Pos.eq_dec p q then c else ptget p m.
Proof.
  revert q m; induction p as [p IH|p IH|]; intros [q|q|] [|c0 l r]; cbn [ptset ptget];
    try rewrite IH; repeat destruct Pos.eq_dec; try congruence; try reflexivity.
  all: try (destruct p; reflexivity).
Qed.
Lemma qtget_set p q c m : qtget p (qtset q c m) = if Pos.eq_dec p q then c else qtget p m.
Proof.
  revert q m; induction p as [p IH|p IH|]; intros [q|q|] [|c0 l r]; cbn [qtset qtget];
    try rewrite IH; repeat destruct Pos.eq_dec; try congruence; try reflexivity.
  all: try (destruct p; reflexivity).
Qed.
Ltac trie_simpl := repeat first [rewrite ptget_set | rewrite qtget_set | rewrite ptget_empty | rewrite qtget_empty].
Lemma child_set x y c t : child x (setchild y c t) = if reg_eq_dec x y then c else child x t.
Proof.
  destruct t as [|b z one two]; destruct x as [|h|h l], y as [|h'|h' l']; cbn [child setchild]; trie_simpl;
    repeat (destruct Pos.eq_dec; subst; trie_simpl);
    destruct reg_eq_dec; try congruence; reflexivity.
Qed.
Lemma here_set y c t : mem [] (setchild y c t) = mem [] t.
Proof. destruct t, y; reflexivity. Qed.
Lemma mem_BL B : mem B BL = false.
Proof. induction B as [|x B IH]; [reflexivity|]. cbn [mem]. destruct x; exact IH. Qed.

Lemma mem_add B Q t : mem B (add Q t) = true <-> B = Q \/ mem B t = true.
Proof.
  revert Q t; induction B as [|x B IH]; intros [|y Q] t.
  - destruct t; cbn; intuition.
  - cbn [add]. rewrite here_set. intuition discriminate.
  - assert (K : forall b z one two, child x (BN b z one two) = child x (BN true z one two)) by reflexivity.
    assert (Z : child x (BN true BL PL QL) = BL) by (destruct x; cbn [child]; trie_simpl; reflexivity).
    destruct t as [|b z one two]; cbn [add mem]; [rewrite Z, mem_BL; cbn [child]; rewrite mem_BL|rewrite (K b z one two)];
      (split; [intro H; right; exact H|intros [H|H]; [discriminate|exact H]]).
  - cbn [add mem]. rewrite child_set. destruct reg_eq_dec as [<-|D].
    + rewrite IH. intuition congruence.
    + intuition congruence.
Qed.
Lemma addn_spec Q t : addn Q t = if mem Q t then None else Some (add Q t).
Proof.
  revert t; induction Q as [|x Q IH]; intro t.
  - destruct t as [|[] z o w]; reflexivity.
  - cbn [addn mem add]. rewrite IH. now destruct (mem Q (child x t)).
Qed.

(* ---------------------------------------------------------------- *)
(* One layer.                                                        *)
(* ---------------------------------------------------------------- *)
Definition faithful (st : bm * list board) := forall B, mem B (fst st) = true -> In B (snd st).

Lemma visit_ok prevM st Q : faithful st ->
  faithful (visit prevM st Q) /\
  (forall B, mem B (fst st) = true -> mem B (fst (visit prevM st Q)) = true) /\
  (mem Q prevM = true \/ mem Q (fst (visit prevM st Q)) = true) /\
  (forall B, In B (snd (visit prevM st Q)) -> In B (snd st) \/ B = Q).
Proof.
  intro J. unfold visit. destruct (mem Q prevM) eqn:P; [auto|].
  rewrite addn_spec. destruct (mem Q (fst st)) eqn:M; [auto|].
  cbn [fst snd]. repeat split.
  - intros B I. cbn [fst snd] in *. apply mem_add in I as [<-|I]; [now left|right; auto].
  - intros B I. apply mem_add; auto.
  - right. apply mem_add; auto.
  - intros B [<-|I]; auto.
Qed.

Lemma fold_ok prevM L : forall st, faithful st ->
  let st' := fold_left (visit prevM) L st in
  faithful st' /\
  (forall B, mem B (fst st) = true -> mem B (fst st') = true) /\
  (forall Q, In Q L -> mem Q prevM = true \/ mem Q (fst st') = true) /\
  (forall B, In B (snd st') -> In B (snd st) \/ In B L).
Proof.
  induction L as [|Q L IH]; intros st J; cbn [fold_left].
  - repeat split; auto; try contradiction.
  - destruct (visit_ok prevM st Q J) as (J1 & M1 & H1 & N1).
    destruct (IH _ J1) as (J2 & M2 & H2 & N2). repeat split; auto.
    + intros Q' [<-|I]; auto. destruct H1; auto.
    + intros B I. destruct (N2 B I) as [I'|I']; [destruct (N1 B I') as [|<-]|]; auto using in_eq, in_cons.
Qed.

Lemma expand_mono prevM cur : forall st, faithful st ->
  forall C, mem C (fst st) = true -> mem C (fst (expand prevM cur st)) = true.
Proof.
  induction cur as [|B cur IH]; intros st J C M; cbn [expand]; auto.
  destruct (fold_ok prevM (succs B) st J) as (J1 & M1 & _ & _). apply IH; auto.
Qed.

Lemma expand_ok prevM cur : forall st, faithful st ->
  let st' := expand prevM cur st in
  faithful st' /\
  (forall B S, In B cur -> In S (succs B) -> mem S prevM = true \/ mem S (fst st') = true) /\
  (forall S, In S (snd st') -> In S (snd st) \/ exists B, In B cur /\ In S (succs B)).
Proof.
  induction cur as [|B cur IH]; intros st J; cbn [expand].
  - repeat split; auto; try contradiction.
  - destruct (fold_ok prevM (succs B) st J) as (J1 & M1 & H1 & N1).
    set (st1 := fold_left (visit prevM) (succs B) st) in *.
    destruct (IH st1 J1) as (J2 & H2 & N2).
    pose proof (expand_mono prevM cur st1 J1) as Mono.
    repeat split; auto.
    + intros B' S [E0|I] Si.
      * subst B'. destruct (H1 S Si) as [P|P]; [left; exact P|right; apply Mono; exact P].
      * exact (H2 B' S I Si).
    + intros S I. destruct (N2 S I) as [I'|(B' & Bi & Si)]; [destruct (N1 S I')|]; eauto using in_eq, in_cons.
Qed.

(* ---------------------------------------------------------------- *)
(* The layers cover every short play, and each layer is safe.        *)
(* ---------------------------------------------------------------- *)
Definition in_layer (L : list board) (F : list N) := exists B, In B L /\ Permutation F (map dec B).
Definition safe_at (d : nat) (B : board) := safe_board (Pos.of_nat (thr d 16 times)) B = true.

Record covered (n : nat) (Lay : nat -> list board) : Prop := {
  cov_start : In start (Lay 0);
  cov_wf : forall d B, d <= n -> In B (Lay d) -> forall z, In z B -> wf z;
  cov_safe : forall d B, d <= n -> In B (Lay d) -> safe_at d B;
  cov_close : forall d B Q, d < n -> In B (Lay d) -> In Q (succs B) -> In Q (Lay (pred d)) \/ In Q (Lay (S d))
}.

Lemma covered_reach n Lay : covered n Lay -> forall R u F, short_path R u F ->
  forall d0 t0, in_layer (Lay d0) R -> d0 <= t0 -> t0 + u <= n ->
  exists d, d <= t0 + u /\ in_layer (Lay d) F.
Proof.
  intros Cov R u F P. induction P as [R|R Q u F Step Thin Tail IH]; intros d0 t0 [B [Bi Pm]] D T.
  - exists d0; split; [lia|exists B; auto].
  - destruct (pstep_perm_before _ _ _ _ Step Pm) as (Q' & Step' & PQ).
    assert (Thin' : Forall (fun x => thin x = true) Q').
    { rewrite Forall_forall in Thin |- *. intros x X. apply Thin. eapply Permutation_in; [symmetry; exact PQ|exact X]. }
    destruct (complete B Q' (cov_wf _ _ Cov d0 B ltac:(lia) Bi) Step' Thin') as (Sb & Si & PS).
    assert (QS : Permutation Q (map dec Sb)) by (eapply perm_trans; eauto).
    destruct (cov_close _ _ Cov d0 B Sb ltac:(lia) Bi Si) as [L|L].
    + destruct (IH (pred d0) (S t0) ltac:(exists Sb; auto) ltac:(lia) ltac:(lia)) as (d & Dd & Ld).
      exists d; split; [lia|exact Ld].
    + destruct (IH (S d0) (S t0) ltac:(exists Sb; auto) ltac:(lia) ltac:(lia)) as (d & Dd & Ld).
      exists d; split; [lia|exact Ld].
Qed.

Lemma thr_below d k ts : forall k' T, In (k', T) (combine (seq k (length ts)) ts) -> d < T -> thr d k ts <= k'.
Proof.
  revert k; induction ts as [|t ts IH]; intros k k' T I L; [contradiction|].
  cbn [length seq combine In] in I. cbn [thr].
  destruct (d <? t) eqn:C.
  - destruct I as [E|I]; [injection E as -> ->; lia|].
    apply in_combine_l, in_seq in I. lia.
  - destruct I as [E|I]; [injection E as -> ->; apply Nat.ltb_ge in C; lia|].
    eapply IH; eauto.
Qed.
Lemma late_times_eq : late_times = combine (seq 16 (length times)) times.
Proof. reflexivity. Qed.

Lemma safe_excludes d B h k T : safe_at d B -> In (One h) B -> In (k, T) late_times -> d < T ->
  Pos.to_nat h <> k.
Proof.
  intros S I L D. rewrite late_times_eq in L. pose proof (thr_below d 16 times k T L D) as Th.
  unfold safe_at, safe_board in S. apply forallb_forall with (x := One h) in S; auto.
  apply Pos.ltb_lt in S. apply Pos2Nat.inj_lt in S.
  rewrite Nat2Pos.id in S by (enough (16 <= thr d 16 times) by lia; clear; generalize 16;
    induction times as [|t ts IH]; intro k; cbn [thr]; [lia|destruct (d <? t); [lia|specialize (IH (S k)); lia]]).
  lia.
Qed.

Definition safe_plays (n : nat) := forall u F, u <= n -> short_path (repeat 0%N 5) u F ->
  forall k T, In (k, T) late_times -> In (e k) F -> T <= u.

Lemma covered_safe n Lay : covered n Lay -> safe_plays n.
Proof.
  intros Cov u F U P k T L I.
  assert (Start : in_layer (Lay 0) (repeat 0%N 5)) by (exists start; split; [exact (cov_start _ _ Cov)|reflexivity]).
  destruct (covered_reach n Lay Cov _ _ _ P 0 0 Start ltac:(lia) ltac:(lia)) as (d & D & B & Bi & Pm).
  apply (Permutation_in _ Pm), in_map_iff in I as (x & Dx & X).
  destruct (dec_unit x k Dx) as (h & -> & Hh).
  destruct (le_lt_dec T d) as [Le|Lt]; [lia|].
  exfalso. exact (safe_excludes d B h k T (cov_safe _ _ Cov d B ltac:(lia) Bi) X L Lt Hh).
Qed.

Lemma run_ok fuel : forall d prevM curM cur Lay,
  run fuel d prevM curM cur = true -> Lay d = cur ->
  In start (Lay 0) ->
  (forall d' B, d' <= d -> In B (Lay d') -> forall z, In z B -> wf z) ->
  (forall d' B, d' < d -> In B (Lay d') -> safe_at d' B) ->
  (forall d' B Q, d' < d -> In B (Lay d') -> In Q (succs B) -> In Q (Lay (pred d')) \/ In Q (Lay (S d'))) ->
  (forall Q, mem Q prevM = true -> In Q (Lay (pred d))) ->
  (forall Q, mem Q curM = true -> In Q (Lay d)) ->
  safe_plays (d + fuel).
Proof.
  induction fuel as [|f IH]; intros d prevM curM cur Lay Run Ld St Wf Sf Cl Pv Cu; subst cur; cbn [run] in Run;
    destruct (forallb (safe_board (Pos.of_nat (thr d 16 times))) (Lay d)) eqn:Safe; try discriminate.
  - rewrite Nat.add_0_r. apply (covered_safe d Lay). split; auto.
    intros d' B D Bi. destruct (Nat.eq_dec d' d) as [->|N0]; [|apply Sf; auto; lia].
    unfold safe_at. apply forallb_forall with (x := B) in Safe; auto.
  - destruct (expand prevM (Lay d) (BL, [])) as [nM n] eqn:Ex.
    destruct (expand_ok prevM (Lay d) (BL, []) ltac:(intros B M; cbn in M; now rewrite mem_BL in M))
      as (J & Hit & New). rewrite Ex in J, Hit, New. cbn [fst snd] in J, Hit, New.
    set (Lay' := fun i => if i =? S d then n else Lay i).
    assert (Old : forall i, i <= d -> Lay' i = Lay i).
    { intros i I. unfold Lay'. destruct (i =? S d) eqn:E0; [apply Nat.eqb_eq in E0; lia|reflexivity]. }
    assert (Nw : Lay' (S d) = n) by (unfold Lay'; now rewrite Nat.eqb_refl).
    replace (d + S f) with (S d + f) by lia.
    apply (IH (S d) curM nM n Lay').
    + exact Run.
    + exact Nw.
    + rewrite Old by lia. exact St.
    + intros d' B D Bi z Z. destruct (Nat.eq_dec d' (S d)) as [->|N0].
      * rewrite Nw in Bi. destruct (New B Bi) as [[]|(B0 & B0i & Si)].
        exact (succs_wf B0 B (Wf d B0 ltac:(lia) B0i) Si z Z).
      * rewrite Old in Bi by lia. exact (Wf d' B ltac:(lia) Bi z Z).
    + intros d' B D Bi. rewrite Old in Bi by lia. destruct (Nat.eq_dec d' d) as [->|N0].
      * unfold safe_at. apply forallb_forall with (x := B) in Safe; auto.
      * apply Sf; auto; lia.
    + intros d' B Q0 D Bi Si. rewrite Old in Bi by lia. destruct (Nat.eq_dec d' d) as [->|N0].
      * destruct (Hit B Q0 Bi Si) as [P|P].
        -- left. rewrite Old by lia. auto.
        -- right. rewrite Nw. auto.
      * rewrite !Old by lia. exact (Cl d' B Q0 ltac:(lia) Bi Si).
    + intros Q M. cbn [pred]. rewrite Old by lia. auto.
    + intros Q M. rewrite Nw. auto.
Qed.

(* The one computation. The kernel evaluates replay with its virtual machine
   when this proof is closed; the tactic itself checks nothing. *)
Theorem replay_accepts : run 104 0 BL (add start BL) [start] = true.
Proof. vm_cast_no_check (eq_refl true). Qed.

Theorem short_plays_are_safe : safe_plays 104.
Proof.
  apply (run_ok 104 0 BL (add start BL) [start] (fun i => if i =? 0 then [start] else [])).
  - exact replay_accepts.
  - reflexivity.
  - now left.
  - intros d' B D Bi. replace d' with 0 in Bi by lia. destruct Bi as [<-|[]]. intros z Z.
    repeat destruct Z as [<-|Z]; try exact I; contradiction.
  - intros; lia.
  - intros; lia.
  - intros Q M. now rewrite mem_BL in M.
  - intros Q M. apply mem_add in M as [->|M]; [now left|now rewrite mem_BL in M].
Qed.

Theorem five_lower_replayed : forall k bound, In (k, bound) late_times ->
  forall t R, timed 5 t R -> In (e k) R -> bound <= t.
Proof.
  intros k bound entry t R run hit. destruct (le_lt_dec bound t) as [|Lt]; auto.
  assert (B : bound <= 105).
  { assert (A : forallb (fun p => snd p <=? 105) late_times = true) by reflexivity.
    apply forallb_forall with (x := (k, bound)) in A; auto. now apply Nat.leb_le. }
  destruct (whole_answer_with_two_bits _ _ _ _ run hit) as (u & F & U & P & H).
  pose proof (short_plays_are_safe u F ltac:(lia) P k bound entry H). lia.
Qed.

Theorem five_exact_replayed : forall k t, In (k, t) five_times -> first_arrival 5 k t.
Proof.
  intros k t I. destruct (le_lt_dec k 15) as [K|K].
  - apply ClockWitness.exact_five_through_fifteen; auto. apply common_rows; auto; lia.
  - split.
    + destruct (le_lt_dec k 28) as [J|J]; [apply ClockWitness.attained_five, common_rows; auto|].
      assert (L : filter (fun kt => 28 <? fst kt) five_times = [(29,89);(30,97);(31,105)]) by reflexivity.
      assert (F : In (k,t) (filter (fun kt => 28 <? fst kt) five_times))
        by (apply filter_In; split; auto; apply Nat.ltb_lt; auto).
      rewrite L in F; cbn [In] in F; destruct F as [E0|[E0|[E0|[]]]]; inversion E0; subst;
        auto using FiveMixWitness.reached_29, FiveMixWitness.reached_30, FiveMixWitness.reached_31.
    + intros u R P H. eapply five_lower_replayed; eauto.
      unfold late_times; apply filter_In; split; auto; apply Nat.ltb_lt; auto.
Qed.

Corollary five_registers_29_30_31 :
  first_arrival 5 29 89 /\ first_arrival 5 30 97 /\ first_arrival 5 31 105.
Proof. repeat split; apply five_exact_replayed; vm_compute; tauto. Qed.
End KernelReplay.

Print Assumptions KernelReplay.replay_accepts.
Print Assumptions KernelReplay.five_exact_replayed.
Print Assumptions KernelReplay.five_registers_29_30_31.
