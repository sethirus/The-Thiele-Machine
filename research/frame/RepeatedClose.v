(** FRAME, classical part. One fixed lossless step, one common outside
    start, and agreement at every tick through T. *)
From Coq Require Import List Lia Arith.
From Kernel Require Import AxCore AxThiele.
Import ListNotations.

Module RepeatedClose.
Section Display.
Context {X Y : Type}.
Definition lamp (s : X + Y) := match s with inl _ => false | inr _ => true end.
Definition close (f : X -> Y) (s : X + Y) : X + Y :=
  match s with inl x => inr (f x) | inr y => inr y end.
Definition box (f : X -> Y) :=
  mk_axsys bool two_pre (X + Y)%type unit (fun s _ => close f s) (fun _ => 1) lamp.

Theorem member (f : X -> Y) (x : X) : ax_thiele (box f) (fun _ => True).
Proof.
  unfold ax_thiele. repeat split.
  - intros s i _. simpl. lia.
  - intros [a|b] i; reflexivity.
  - exists (inl x), [tt]. split; [exact I |]. unfold bp_le. simpl. discriminate.
Qed.

Theorem observations (f g : X -> Y) (s : X + Y) (tr : list unit) :
  lamp (ax_run (X:=box f) tr s) = lamp (ax_run (X:=box g) tr s) /\
  ax_total (X:=box f) tr = length tr /\ ax_total (X:=box g) tr = length tr.
Proof.
  assert (steady : forall (h : X -> Y) (y : Y) (w : list unit),
      ax_run (X:=box h) w (inr y) = inr y).
  { intros h y w. induction w; simpl; auto. }
  split.
  - destruct tr as [|i tr]; [reflexivity|].
    destruct s; simpl; rewrite !steady; reflexivity.
  - induction tr; simpl; intuition.
Qed.
End Display.

Lemma distinct_map {A B : Type} (f : A -> B) (l : list A) :
  NoDup l ->
  (forall x y, In x l -> In y l -> f x = f y -> x = y) -> NoDup (map f l).
Proof.
  induction 1 as [|x l Hx Hl IH]; intros H; simpl; constructor.
  - intros [y [E Hy]]%in_map_iff. apply Hx.
    replace x with y; [assumption | apply H; simpl; auto].
  - apply IH. intros. apply H; simpl; auto.
Qed.

Lemma disjoint_append {A : Type} (u v : list A) :
  NoDup u -> NoDup v -> (forall x, In x u -> ~ In x v) -> NoDup (u ++ v).
Proof.
  induction 1; intros Hv Hsep; simpl; auto. constructor.
  - rewrite in_app_iff. specialize (Hsep x (or_introl eq_refl)). tauto.
  - apply IHNoDup; auto. intros. apply Hsep. now right.
Qed.

Lemma distinct_pairs {A B : Type} (u : list A) (v : list B) :
  NoDup u -> NoDup v -> NoDup (list_prod u v).
Proof.
  induction 1; intros Hv; simpl; [constructor|]. apply disjoint_append; auto.
  - apply distinct_map; auto. intros; congruence.
  - intros p [y [<- _]]%in_map_iff. rewrite in_prod_iff. tauto.
Qed.

Section Necessity.
Context {X Y E : Type}.
Variable T : nat.
Variable f : X -> Y.
Variable blank : E.
Variable U : (X + Y) * E -> (X + Y) * E.
Variable places : list E.
Definition at_tick (s : X + Y) t := Nat.iter t U (s, blank).
Definition respects : Prop :=
  forall s t, 1 <= t <= T -> fst (at_tick s t) = close f s /\
                              In (snd (at_tick s t)) places.

Lemma cancel (lossless : forall a b, U a = U b -> a = b) :
  forall n m a b, n <= m -> at_tick a n = at_tick b m ->
  (a,blank) = at_tick b (m-n).
Proof.
  induction n; intros m a b H Eqt.
  - now rewrite Nat.sub_0_r.
  - destruct m; [lia|]. simpl. apply IHn; [lia|]. apply lossless. exact Eqt.
Qed.

Theorem room_floor (lossless : forall a b, U a = U b -> a = b)
    (correct : respects) (initial : In blank places)
    (y : Y) (xs : list X) (distinct : NoDup xs)
    (pile : forall x, In x xs -> f x = y) :
    1 + T * length xs <= length places.
Proof.
  pose (out := fun tx : nat*X => snd (at_tick (inl (snd tx)) (fst tx))).
  pose (pairs := list_prod (seq 1 T) xs).
  assert (land : forall t x, In (t,x) pairs ->
        at_tick (inl x) t = (inr y, out (t,x)) /\ In (out (t,x)) places).
  { intros t x Hin. unfold pairs in Hin.
    apply in_prod_iff in Hin. destruct Hin as [Ht Hx]. apply in_seq in Ht.
    destruct (correct (inl x) t ltac:(lia)) as [A B].
    unfold out. simpl in *. rewrite pile in A by assumption.
    split; [rewrite <- A; apply surjective_pairing|exact B]. }
  assert (start : fst (at_tick (inr y) T) = inr y /\
                  In (snd (at_tick (inr y) T)) places).
  { destruct (Nat.eq_dec T 0) as [->|H]; [split; [reflexivity|exact initial]|]. exact (correct (inr y) T ltac:(lia)). }
  assert (earlier : forall (x : X) (a : X+Y) t u,
      t <= u <= T -> at_tick (inl x) t = at_tick a u -> t = u /\ inl x = a).
  { intros x a t u H Eqt.
    pose proof (cancel lossless t u (inl x) a ltac:(lia) Eqt) as B.
    destruct (Nat.eq_dec t u).
    - subst. rewrite Nat.sub_diag in B. inversion B. auto.
    - destruct (correct a (u-t) ltac:(lia)) as [A _].
      rewrite <- B in A. destruct a; discriminate. }
  assert (bound : forall t x, In (t,x) pairs -> t <= T).
  { intros t x H. apply in_prod_iff in H. destruct H as [H _].
    apply in_seq in H. lia. }
  set (last := snd (at_tick (inr y) T)).
  assert (norepeats : NoDup (last :: map out pairs)).
  { constructor.
    - intros [[t x] [Eqt H]]%in_map_iff.
      destruct (earlier x (inr y) t T) as [_ Bad].
      + specialize (bound t x H). lia.
      + rewrite (proj1 (land t x H)), Eqt. unfold last.
        rewrite <- (proj1 start) at 1. symmetry. apply surjective_pairing.
      + discriminate.
    - apply distinct_map.
      + apply distinct_pairs; auto. apply seq_NoDup.
      + intros [t x] [u z] H1 H2 Eqt.
        assert (eq : at_tick (inl x) t = at_tick (inl z) u).
        { rewrite (proj1 (land t x H1)), (proj1 (land u z H2)), Eqt. reflexivity. }
        destruct (le_dec t u).
        * destruct (earlier x (inl z) t u (conj l (bound u z H2)) eq). congruence.
        * destruct (earlier z (inl x) u t ltac:(split; [lia|exact (bound t x H1)])
                     (eq_sym eq)). congruence. }
  assert (sub : incl (last :: map out pairs) places).
  { intros p [<-|H]; [exact (proj2 start)|].
    apply in_map_iff in H. destruct H as [[t x] [<- H]]. exact (proj2 (land t x H)). }
  pose proof (NoDup_incl_length norepeats sub) as size.
  cbn [length] in size. unfold pairs in size. rewrite map_length, prod_length, seq_length in size.
  exact size.
Qed.
End Necessity.

Section Enough.
Context {X Y K : Type}.
Variable f : X -> Y.
Variable tag : X -> K.
Variable read : Y -> K -> option X.
Variable T : nat.

Definition ticket := option (K * nat).
Definition whole := ((X + Y) * ticket)%type.
Definition step (s : whole) : whole :=
  match s with
  | (inl x,None) => (inr (f x),Some (tag x,0))
  | (inr y,Some (k,a)) =>
      match read y k with
      | None => s
      | Some x => if a <? T then
                    if S a <? T then (inr y,Some (k,S a)) else (inl x,None)
                  else s
      end
  | _ => s
  end.

Definition undo (s : whole) : whole :=
  match s with
  | (inl x,None) => (inr (f x),Some (tag x,T-1))
  | (inr y,Some (k,a)) =>
      match read y k with
      | None => s
      | Some x => if a <? T then
                    match a with
                    | 0 => (inl x,None)
                    | S b => (inr y,Some (k,b))
                    end
                  else s
      end
  | _ => s
  end.

Variable coding : forall y k x, read y k = Some x <-> f x = y /\ tag x = k.
Variable positive : 0 < T.

Lemma decode (x:X) : read (f x) (tag x) = Some x.
Proof. now apply coding. Qed.

Lemma step_inverse : forall s, undo (step s) = s.
Proof.
  intros [[x|y] [[k a]|]]; try reflexivity.
  - cbn [undo step]. rewrite decode, (proj2 (Nat.ltb_lt _ _) positive). reflexivity.
  - cbn [step]. destruct (read y k) as [x|] eqn:H.
    + destruct (a <? T) eqn:A.
      * destruct (S a <? T) eqn:B; cbn [undo].
        -- now rewrite H, B.
        -- apply coding in H. destruct H as [-> ->].
           apply Nat.ltb_lt in A. apply Nat.ltb_ge in B.
           now replace (T-1) with a by lia.
      * cbn [undo]. now rewrite H, A.
    + cbn [undo]. now rewrite H.
Qed.

Theorem reversible : forall a b, step a = step b -> a = b.
Proof. intros a b H. rewrite <- (step_inverse a), <- (step_inverse b), H. reflexivity. Qed.

Variable keys : list K.
Variable covers : forall x, In (tag x) keys.
Definition tickets : list ticket := None :: map (@Some _) (list_prod keys (seq 0 T)).
Lemma inside k a : In (Some (k,a)) tickets <-> In k keys /\ a < T.
Proof.
  unfold tickets. split.
  - intros [H|H]; [discriminate|]. apply in_map_iff in H.
    destruct H as [p [E H]]. inversion E; subst. apply in_prod_iff in H.
    destruct H as [K0 H]. apply in_seq in H. split; auto; lia.
  - intros [K0 H]. right. apply in_map. apply in_prod; [exact K0|apply in_seq; lia].
Qed.

Theorem stays_inside : forall s, In (snd s) tickets -> In (snd (step s)) tickets.
Proof.
  intros [[x|y] [[k a]|]] H; try exact H.
  - apply inside. split; auto.
  - cbn [step]. destruct (read y k); [|exact H].
    destruct (a <? T); [|exact H]. destruct (S a <? T) eqn:B.
    + apply inside. cbn [snd] in H. apply inside in H. split; [tauto|now apply Nat.ltb_lt].
    + now left.
Qed.

Lemma visits (x : X) a : a < T ->
  at_tick None step (inl x) (S a) = (inr (f x), Some (tag x,a)).
Proof.
  induction a; intros H; [reflexivity|].
  change (step (at_tick None step (inl x) (S a)) = (inr (f x), Some (tag x,S a))).
  rewrite IHa by lia. cbn [step]. rewrite decode.
  rewrite (proj2 (Nat.ltb_lt a T) ltac:(lia)), (proj2 (Nat.ltb_lt _ _) H).
  reflexivity.
Qed.

Theorem realizes : respects T f None step tickets.
Proof.
  intros [x|y] [|t] H; try lia.
  - rewrite visits by lia. split; [reflexivity|apply inside; split; [apply covers|lia]].
  - assert (E : forall n, at_tick None step (inr y) n = (inr y,None)).
    { induction n; [reflexivity|].
      change (step (at_tick None step (inr y) n) = (inr y,None)). now rewrite IHn. }
    rewrite E. split; [reflexivity|now left].
Qed.

End Enough.

(** Close the quantifiers. A lower bound on all implementations and a
    closed attaining implementation refer to the very same transition. *)
Definition optimum {X Y : Type} (T : nat) (f : X -> Y) (n : nat) : Prop :=
  (forall (E : Type) (b : E) (U : (X+Y)*E -> (X+Y)*E) (l : list E),
    (forall a c, U a = U c -> a = c) -> respects T f b U l -> In b l -> n <= length l) /\
  (exists (E : Type) (b : E) (U : (X+Y)*E -> (X+Y)*E) (l : list E),
    length l = n /\ In b l /\ (forall a c, U a = U c -> a = c) /\
    (forall s, In (snd s) l -> In (snd (U s)) l) /\ respects T f b U l).

Theorem fixed_button {X Y K : Type} (T : nat) (f : X -> Y) (tag : X -> K)
    (read : Y -> K -> option X) (keys : list K) (xs : list X) (y : Y)
    (coding : forall z k x, read z k = Some x <-> f x = z /\ tag x = k)
    (covers : forall x, In (tag x) keys) (distinct : NoDup xs)
    (pile : forall x, In x xs -> f x = y) (full : length xs = length keys) :
    optimum T f (1 + T * length xs).
Proof.
  split.
  - intros E b U l inj corr init.
    exact (room_floor T f b U l inj corr init y xs distinct pile).
  - destruct (Nat.eq_dec T 0) as [->|H].
    + exists unit, tt, (fun s => s), [tt].
      split; [reflexivity|]. split; [now left|]. split; [auto|].
      split; [auto|]. intros s t H. lia.
    + assert (P : 0 < T) by lia.
      exists ticket, None, (step f tag read T), (tickets T keys).
      split.
      * unfold tickets. cbn [length]. rewrite map_length, prod_length, seq_length, full. nia.
      * split; [now left|]. split; [exact (reversible f tag read T coding P)|].
        split; [exact (stays_inside f tag read T P keys covers)|].
        exact (realizes f tag read T coding P keys covers).
Qed.

Theorem same_readings_different_room {X : Type} (xs : list X) (z : X)
    (dec : forall a b : X, {a = b} + {a <> b})
    (distinct : NoDup xs) (covers : forall x, In x xs) (T : nat) :
    let keep := fun x : X => x in
    let forget := fun _ : X => z in
    ax_thiele (box keep) (fun _ => True) /\ ax_thiele (box forget) (fun _ => True) /\
    (forall s tr,
       lamp (ax_run (X:=box keep) tr s) = lamp (ax_run (X:=box forget) tr s) /\
       ax_total (X:=box keep) tr = length tr /\ ax_total (X:=box forget) tr = length tr) /\
    optimum T keep (1+T) /\ optimum T forget (1+T * length xs).
Proof.
  intros keep forget. split; [exact (member keep z)|].
  split; [exact (member forget z)|]. split; [apply observations|]. split.
  - replace (1+T) with (1 + T * length [z]) by (simpl; lia).
    apply (fixed_button T keep (fun _ => tt) (fun y _ => Some y) [tt] [z] z).
    + intros y [] x. unfold keep. split; intro H; intuition congruence.
    + intros; now left.
    + constructor; [simpl; tauto|constructor].
    + intros a [<-|[]]. reflexivity.
    + reflexivity.
  - apply (fixed_button T forget (fun x => x)
             (fun y k => if dec z y then Some k else None) xs xs z); auto.
    intros y k x. unfold forget. destruct (dec z y); intuition congruence.
Qed.

(** Build the tags from finite lists instead of requiring a decoder. *)
Section Numbering.
Context {X Y : Type}.
Variable f : X -> Y.
Variable xs : list X.
Variable xeq : forall a b : X, {a=b} + {a<>b}.
Variable yeq : forall a b : Y, {a=b} + {a<>b}.
Variable distinct : NoDup xs.
Variable all_open : forall x, In x xs.

Definition row y := filter (fun x => if yeq (f x) y then true else false) xs.
Lemma on_row y x : In x (row y) <-> f x = y.
Proof.
  unfold row. rewrite filter_In. destruct (yeq (f x) y); intuition auto; discriminate.
Qed.

Fixpoint index (x : X) (l : list X) :=
  match l with
  | [] => 0
  | a::tl => if xeq x a then 0 else S (index x tl)
  end.
Lemma read_index x l : In x l -> nth_error l (index x l) = Some x.
Proof.
  induction l as [|a tl IH]; simpl; [tauto|].
  destruct (xeq x a); [now subst|]. intros H. apply IH. intuition congruence.
Qed.

Definition number x := index x (row (f x)).
Lemma ticket_number y i x :
    nth_error (row y) i = Some x <-> f x = y /\ number x = i.
Proof.
  split.
  - intro E. assert (H : f x = y) by (apply on_row; eapply nth_error_In; eauto).
    split; [exact H|]. unfold number. rewrite H.
    apply (proj1 (NoDup_nth_error (row y)) (NoDup_filter _ distinct)).
    + apply nth_error_Some. rewrite read_index; [discriminate|now apply on_row].
    + rewrite E. apply read_index. now apply on_row.
  - intros [<- <-]. unfold number. apply read_index. now apply on_row.
Qed.

Theorem largest_pile (T : nat) y
    (largest : forall z, length (row z) <= length (row y)) :
    optimum T f (1 + T * length (row y)).
Proof.
  apply (fixed_button T f number (fun z => nth_error (row z))
          (seq 0 (length (row y))) (row y) y).
  - apply ticket_number.
  - intro x. apply in_seq. split; [lia|]. rewrite Nat.add_0_l.
    apply Nat.lt_le_trans with (m:=length (row (f x))); [|apply largest].
    apply nth_error_Some. rewrite (proj2 (ticket_number _ _ x) (conj eq_refl eq_refl)).
    discriminate.
  - apply NoDup_filter. exact distinct.
  - intros x H. now apply on_row.
  - now rewrite seq_length.
Qed.
End Numbering.
End RepeatedClose.
Print Assumptions RepeatedClose.largest_pile.
Print Assumptions RepeatedClose.same_readings_different_room.
