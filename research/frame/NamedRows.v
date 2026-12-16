(* Zero wipes, no row additions. The newest member of a row goes first.
   Indices of rows start at zero, labels of answers at one. *)
From Coq Require Import List Arith Lia.
Require Import ch22_toll.
Import ListNotations.

Definition rows := nat -> list nat.
Definition put (B:rows) i v : rows := fun j => if Nat.eq_dec j i then v else B j.
Lemma here B i v : put B i v i = v.
Proof. unfold put. destruct Nat.eq_dec; congruence. Qed.
Lemma away B i v j : j <> i -> put B i v j = B j.
Proof. unfold put. destruct Nat.eq_dec; congruence. Qed.

Section Machine.
Variable room : nat.
Definition gate (B:rows) i k :=
  1 <= k /\ (k = 1 \/ exists j, j < room /\ j <> i /\ B j = [k-1]).
Definition small (w:list nat) := length w <= 1.
Definition tracks (B D:rows) := forall j, small (B j) -> D j = B j.

Inductive ordinary (k:nat) : list nat -> list nat -> Prop :=
| up : ordinary k [] [k]
| down : ordinary k [k] [].

Inductive allowed k : list nat -> list nat -> Prop :=
| plain x y : ordinary k x y -> allowed k x y
| blend x : x <> [] -> ~ In k x -> allowed k x (k::x).

(* No use of function extensionality. The contents of each row matter. *)
Inductive built : rows -> Prop :=
| empty : built (fun _ => [])
| change B i k v : built B -> i < room -> gate B i k ->
    allowed k (B i) v -> built (put B i v)
| same B D : built B -> (forall j, D j = B j) -> built D.

Lemma support B D i k : tracks B D -> gate B i k -> gate D i k.
Proof.
  intros T [p [e|[j [r [d q]]]]]; split; auto.
  right. exists j. repeat split; auto. rewrite T; [exact q|rewrite q; unfold small; simpl; lia].
Qed.

Lemma other B t i k w : i <> t -> ~ small (B t) ->
  gate B i k -> gate (put B t w) i k.
Proof.
  intros d m [p [e|[j [r [n q]]]]]; split; auto.
  right. exists j. repeat split; auto. rewrite away; auto.
  intro. subst. apply m. rewrite q. unfold small. simpl. lia.
Qed.

Lemma self B i k w : gate B i k -> gate (put B i w) i k.
Proof.
  intros [p [e|[j [r [n q]]]]]; split; auto.
  right. exists j. repeat split; auto. now rewrite away.
Qed.

Lemma commute B t i v w : i <> t -> built (put (put B t w) i v) ->
    built (put (put B i v) t w).
Proof.
  intros d H. eapply same; [exact H|]. intro j. unfold put.
  repeat destruct Nat.eq_dec; congruence.
Qed.

Definition cut (B:rows) t a := put B t (remove Nat.eq_dec a (B t)).
(* D is the result of skipping the mixtures after the first mix into t.
   Once its singleton is lifted, the implication undoes the ordinary
   moves and replays the whole interval without that bit. *)
Definition plan (B:rows) t a :=
  built (cut B t a) \/
  exists D, built D /\ D t = [a] /\ tracks B D /\
    (built (put D t []) -> built (cut B t a)).
Definition prepared B := forall t a, ~ small (B t) -> In a (B t) -> plan B t a.

Lemma reverse B t i k v D a :
  i <> t -> i < room -> ~ small (B t) -> gate B i k ->
  ordinary k (B i) v -> tracks B D -> D t = [a] ->
  built (put (put D i v) t []) -> built (put D t []).
Proof.
  intros d r m g P T _ H.
  assert (e : D i = B i) by (apply T; unfold small; inversion P; simpl; lia).
  pose proof (other B t i k [] d m g) as G.
  assert (L : gate (put (put D i v) t []) i k).
  { apply self with (w:=v) in G.
    eapply support; [|exact G]. intros j. unfold put.
    repeat destruct Nat.eq_dec; try congruence. apply T. }
  apply change with (i:=i) (k:=k) (v:=D i) in H; auto.
  - eapply same; [exact H|]. intro j. unfold put. repeat destruct Nat.eq_dec; congruence.
  - apply plain. rewrite away by exact d. rewrite here, e. inversion P; constructor.
Qed.

Lemma advance B t i k v a :
  i <> t -> i < room -> ~ small (B t) -> gate B i k ->
  allowed k (B i) v -> plan B t a -> plan (put B i v) t a.
Proof.
  intros d r m g P.
  assert (go : built (cut B t a) -> built (cut (put B i v) t a)).
  { unfold cut. rewrite away by congruence. intro H. apply commute; auto.
    eapply change; [exact H|exact r|eapply other; eauto|]. now rewrite away. }
  intros [ready|[D [R [e [T back]]]]]; [left; auto|right].
  inversion P as [x y p|x ne fresh]; subst.
  - exists (put D i v). assert (s : small (B i)) by (unfold small; inversion p; simpl; lia).
    repeat split.
    + eapply change; [exact R|exact r|exact (support _ _ _ _ T g)|].
      rewrite T by auto. now apply plain.
    + now rewrite away by congruence.
    + intros j. unfold put. destruct Nat.eq_dec; auto.
    + intro h. apply go, back. eapply reverse; eauto.
  - exists D. repeat split; auto.
    + intros j. unfold put. destruct Nat.eq_dec; auto. subst.
      unfold small. destruct (B i); simpl; [contradiction|lia].
Qed.

Lemma new_mix B t k a : built B -> t < room -> gate B t k ->
    B t <> [] -> ~ In k (B t) -> prepared B ->
    In a (k :: B t) -> plan (put B t (k::B t)) t a.
Proof.
  intros H r g ne fresh prep [eq|mem].
  - subst. left. unfold cut. rewrite here. simpl. destruct Nat.eq_dec; [|congruence].
    rewrite notin_remove by auto. eapply same; [exact H|].
    intro j. unfold put. destruct Nat.eq_dec; congruence.
  - assert (d : a <> k) by (intro; subst; contradiction).
    assert (push : forall w, built (put B t w) -> ~ In k w ->
      built (put B t (k::w))).
    { intros w W N. eapply same with (B:=put (put B t w) t (k::w)).
      - eapply change; [exact W|exact r|apply self; exact g|]. rewrite here.
        destruct w; [apply plain; constructor|apply blend; [discriminate|assumption]].
      - intro j. unfold put. destruct Nat.eq_dec; auto. }
    unfold plan, cut. rewrite here. simpl. destruct Nat.eq_dec; [congruence|].
    assert (go : built (cut B t a) ->
      built (put (put B t (k :: B t)) t (k :: remove Nat.eq_dec a (B t)))).
    { intro h. eapply same; [apply push; [exact h|]|].
      - intro bad. apply in_remove in bad. tauto.
      - intro j. unfold put. destruct Nat.eq_dec; auto. }
    destruct (le_dec (length (B t)) 1) as [s|m].
    + right. assert (eq : B t = [a]).
      { destruct (B t) as [|x [|y xs]]; simpl in *; intuition congruence || lia. }
      exists B. repeat split; auto.
      * intros j. unfold put. destruct Nat.eq_dec; auto. unfold small. rewrite eq. simpl. lia.
      * intro W. apply go. unfold cut. rewrite eq. simpl. destruct Nat.eq_dec; [auto|congruence].
    + destruct (prep t a m mem) as [h|[D [R [e [T back]]]]]; [left; auto|right].
      exists D. repeat split; auto.
      intros j. unfold put. destruct Nat.eq_dec; auto. unfold small. simpl. lia.
Qed.

Lemma prepare B : built B -> prepared B.
Proof.
  induction 1 as [|B i k v H IH r g p|B D H IH eq].
  - intros t a _ [].
  - intros t a. destruct (Nat.eq_dec i t) as [->|d].
    + rewrite here. intro m. inversion p as [x y P|x ne fresh]; subst.
      * exfalso. apply m. unfold small. inversion P; simpl; lia.
      * eapply new_mix; eauto.
    + rewrite away by congruence. intros m mem. eapply advance; eauto.
  - intros t a. rewrite eq. intros m mem.
    assert (go : built (cut B t a) -> built (cut D t a)).
    { intro r. eapply same; [exact r|]. intro j. unfold cut, put.
      now rewrite !eq. }
    destruct (IH t a m mem) as [h|[E [R [e [T back]]]]]; [left; auto|right].
    exists E. repeat split; auto. intro j. rewrite eq. apply T.
Qed.

(* Firing a query toggles one bit. Entries in a row cannot repeat. *)
Definition flip k (w:list nat) :=
  if in_dec Nat.eq_dec k w then remove Nat.eq_dec k w else k::w.
Inductive run (legal : nat -> Prop) : rows -> Prop :=
| start : run legal (fun _ => [])
| query B i k : run legal B -> i < room -> gate B i k -> legal k ->
    run legal (put B i (flip k (B i)))
| agree B D : run legal B -> (forall j, D j = B j) -> run legal D.

Lemma finish B t a : built B -> t < room -> gate B t a ->
  In a (B t) -> built (cut B t a).
Proof.
  intros H r g mem. destruct (le_dec (length (B t)) 1) as [s|m].
  - assert (eq : B t = [a]).
    { destruct (B t) as [|x [|y xs]]; simpl in *; intuition congruence || lia. }
    unfold cut. rewrite eq. simpl. destruct Nat.eq_dec; [|congruence].
    eapply change; [exact H|exact r|exact g|]. rewrite eq. apply plain; constructor.
  - destruct (prepare _ H t a m mem) as [h|[D [R [e [T back]]]]]; [exact h|].
    apply back. eapply change; [exact R|exact r|exact (support _ _ _ _ T g)|].
    rewrite e. apply plain. constructor.
Qed.

Theorem normalize legal B : run legal B -> built B.
Proof.
  induction 1; [constructor| |eapply same; eauto].
  unfold flip. destruct in_dec.
  - apply finish; auto.
  - eapply change; [eassumption|eassumption|eassumption|].
    destruct (B i); [apply plain; constructor|apply blend; [discriminate|auto]].
Qed.

Theorem executable B : built B -> run (fun _ => True) B.
Proof.
  induction 1; [constructor| |eapply agree; eauto].
  assert (e : flip k (B i) = v).
  { unfold flip. inversion H2 as [x y p|x ne fresh]; subst.
    - inversion p; subst; simpl; repeat destruct Nat.eq_dec; try congruence; reflexivity.
    - destruct in_dec; tauto. }
  rewrite <- e. now apply query.
Qed.

Definition holds (B:rows) (c:list nat) := forall k, In k c <->
    k > 0 /\ exists j, j < room /\ last (B j) 0 = k.

Lemma strip_step c c' : reach room [] 0 c -> step room c c' 0 -> reach room [] 0 c'.
Proof.
  intros H G. enough (forall a b m, reach room a m b ->
    step room b c' 0 -> reach room a m c') by eauto.
  intros a b m h. induction h; intro g.
  - eapply reach_step with (w:=0) (M:=0); [exact g|constructor].
  - econstructor; eauto.
Qed.

Lemma spare B c i : reach room [] 0 c -> holds B c ->
    B i = [] -> i < room -> length c < room.
Proof.
  intros path ok blank r.
  pose proof (reach_good _ _ _ _ path (good_empty _)) as [sort _].
  assert (nd : NoDup c).
  { clear -sort. induction sort as [|x xs st IH gt]; constructor; auto.
    intro h. rewrite Forall_forall in gt. specialize (gt x h). lia. }
  assert (incl0 : incl (0::c) (map (fun j => last (B j) 0) (seq 0 room))).
  { intros x [e|mem]; apply in_map_iff.
    - exists i. rewrite blank, in_seq. simpl. split; lia.
    - apply ok in mem. destruct mem as [_ [j [s e]]].
      exists j. rewrite in_seq. split; auto; lia. }
  assert (all : NoDup (0::c)).
  { constructor; auto. intro bad. apply ok in bad. lia. }
  pose proof (NoDup_incl_length all incl0). rewrite map_length, seq_length in H.
  simpl in H. lia.
Qed.

Definition elsewhere (B:rows) i x :=
  exists j, j < room /\ j <> i /\ last (B j) 0 = x.
Definition visible (B:rows) x := exists j, j < room /\ last (B j) 0 = x.
Lemma views B i v x : i < room ->
  (visible B x <-> last (B i) 0 = x \/ elsewhere B i x) /\
  (visible (put B i v) x <-> last v 0 = x \/ elsewhere B i x).
Proof.
  intro r. unfold visible, elsewhere. split; split.
  - intros [j [s e]]. destruct (Nat.eq_dec j i); [subst; auto|right; eauto].
  - intros [e|[j [s [_ e]]]]; eauto.
  - intros [j [s e]]. unfold put in e.
    destruct Nat.eq_dec; [auto|right; eauto].
  - intros [e|[j [s [d e]]]]; [exists i; now rewrite here|exists j; now rewrite away].
Qed.

Lemma marks B c i k : holds B c -> gate B i k -> k=1 \/ In (k-1) c.
Proof.
  intros ok [p [e|[j [r [_ q]]]]]; auto.
  destruct (Nat.eq_dec k 1); auto. right. apply ok. split; [lia|].
  exists j. now rewrite q.
Qed.

Lemma lift_or_place B c i k v : reach room [] 0 c -> holds B c ->
    i < room -> gate B i k -> ordinary k (B i) v ->
    exists d, reach room [] 0 d /\ holds (put B i v) d.
Proof.
  intros path ok r g p. pose proof (marks _ _ _ _ ok g) as m.
  destruct g as [pos _].
  assert (H : forall x, (In x c <-> x>0 /\ (last (B i) 0 = x \/ elsewhere B i x))).
  { intro x. rewrite (ok x). fold (visible B x).
    now rewrite (proj1 (views B i v x r)). }
  assert (G : forall d, (forall x, In x d <-> x>0 /\ (last v 0 = x \/ elsewhere B i x)) ->
      holds (put B i v) d).
  { intros d hyp x. rewrite hyp. fold (visible (put B i v) x).
    now rewrite (proj2 (views B i v x r)). }
  inversion p; subst.
  - destruct (memb k c) eqn:seen.
    + apply memb_spec in seen. apply H in seen.
      exists c. split; auto. apply G. intro x. rewrite (H x), <- H1. rewrite <- H1 in seen. simpl in seen |- *.
      destruct (Nat.eq_dec k x); subst; intuition lia.
    + apply memb_false in seen. exists (ins k c). split.
      * eapply strip_step; [exact path|]. apply step_place; auto. eapply spare; eauto.
      * apply G. intro x. rewrite in_ins, (H x), <- H1. simpl. intuition lia.
  - assert (in_k : In k c) by (rewrite (H k), <- H1; simpl; intuition lia).
    destruct (in_dec Nat.eq_dec k
      (map (fun j => last (B j) 0) (remove Nat.eq_dec i (seq 0 room)))) as [many|only].
    + apply in_map_iff in many. destruct many as [j [e jmem]].
      apply in_remove in jmem. rewrite in_seq in jmem.
      assert (saved : elsewhere B i k) by (exists j; intuition lia).
      exists c. split; auto. apply G. intro x. rewrite (H x), <- H1. simpl.
      destruct (Nat.eq_dec k x); subst; intuition lia.
    + assert (gone : ~ elsewhere B i k).
      { intros [j [s [d e]]]. apply only. apply in_map_iff. exists j. split; auto.
        apply in_in_remove; auto. apply in_seq. lia. }
      exists (del k c). split.
      * eapply strip_step; [exact path|]. apply step_unplace; auto.
      * apply G. intro x. rewrite in_del, (H x), <- H1. simpl.
        destruct (Nat.eq_dec k x); subst; intuition lia.
Qed.

Theorem pennies B : built B -> exists c, reach room [] 0 c /\ holds B c.
Proof.
  induction 1 as [|B i k v R [c [path ok]] r g p|B D R [c [path ok]] e].
  - exists []. split; [constructor|]. intro k. simpl. split; [tauto|].
    intros [p [j [_ h]]]. simpl in *. lia.
  - inversion p; subst; [eapply lift_or_place; eauto|].
    exists c. split; auto. intro x. rewrite (ok x).
    change (x>0 /\ visible B x <-> x>0 /\ visible (put B i (k::B i)) x).
    destruct (views B i (k::B i) x r) as [U V]. rewrite U,V.
    destruct (B i); [contradiction|reflexivity].
  - exists c. split; auto. intro x. rewrite (ok x). split; intros [p [j [r v]]];
      split; auto; exists j; now rewrite e in *.
Qed.

Theorem whole legal B i k : run legal B -> i < room -> B i = [k] ->
    k > 0 -> reaches room 0 k.
Proof.
  intros path r e pos. destruct (pennies B (normalize _ _ path)) as [c [p h]].
  exists c. split; auto. apply h. split; auto. exists i. now rewrite e.
Qed.

Theorem ceiling legal B i k : run legal B -> i < room -> B i = [k] ->
    k <= 2 ^ room - 1.
Proof.
  intros path r e. destruct (Nat.eq_dec k 0); [lia|].
  pose proof (whole _ _ _ _ path r e ltac:(lia)) as h.
  destruct (Nat.eq_dec room 1) as [one|].
  - rewrite one in *. apply one_pebble_reaches_one_square in h. simpl. lia.
  - pose proof (space_merge_upper_bound room 0 k ltac:(lia) h). lia.
Qed.

(* Above the cutoff the same register history can look different,
   but no retained support is lost. *)
Definition crop n (w:list nat) := filter (fun x => x <=? n) w.
Definition window n (B:rows) : rows := fun j => crop n (B j).

Lemma crop_remove n w k :
  crop n (remove Nat.eq_dec k w) = remove Nat.eq_dec k (crop n w).
Proof.
  unfold crop. induction w as [|x xs ih]; [reflexivity|].
  simpl. destruct (Nat.eq_dec k x); destruct (x <=? n) eqn:E; simpl;
    repeat destruct Nat.eq_dec; try congruence.
  all: rewrite E, ih; auto.
Qed.

Lemma drop n w k : n < k -> crop n (flip k w) = crop n w.
Proof.
  intro g. unfold flip. destruct in_dec.
  - rewrite crop_remove, notin_remove; auto. unfold crop. rewrite filter_In.
    intros [_ e]. apply Nat.leb_le in e. lia.
  - unfold crop. simpl. rewrite (proj2 (Nat.leb_gt k n) g). reflexivity.
Qed.

Lemma keep n w k : k <= n -> crop n (flip k w) = flip k (crop n w).
Proof.
  intro g. assert (equiv : In k (crop n w) <-> In k w).
  { unfold crop. rewrite filter_In, Nat.leb_le. tauto. }
  unfold flip. destruct in_dec; destruct in_dec; try tauto.
  - apply crop_remove.
  - unfold crop. simpl. rewrite (proj2 (Nat.leb_le k n) g). reflexivity.
Qed.

Theorem project n legal B : run legal B -> run (fun k => k <= n) (window n B).
Proof.
  induction 1 as [|B i k H IH r g _|B D H IH eq].
  - constructor.
  - destruct (le_dec k n) as [le|gt].
    + assert (G : gate (window n B) i k).
      { destruct g as [p [e|[j [s [d b]]]]]; split; auto.
        right. exists j. repeat split; auto. unfold window, crop.
        rewrite b. simpl. now rewrite (proj2 (Nat.leb_le (k-1) n) ltac:(lia)). }
      eapply agree; [exact (query _ _ _ _ IH r G le)|].
      intro j. unfold window, put. destruct Nat.eq_dec; auto. apply keep; auto.
    + eapply agree; [exact IH|]. intro j. unfold window, put.
      destruct Nat.eq_dec; subst; auto. apply drop. lia.
  - eapply agree; [exact IH|]. intro j. unfold window. now rewrite eq.
Qed.

Theorem retained n B i k : B i = [k] -> k <= n -> window n B i = [k].
Proof.
  intros e le. unfold window, crop. rewrite e. simpl.
  now rewrite (proj2 (Nat.leb_le k n) le).
Qed.

Theorem distinct legal B : run legal B -> forall i, NoDup (B i).
Proof.
  induction 1; intro j.
  - constructor.
  - unfold put. destruct Nat.eq_dec; [|auto].
    unfold flip. destruct in_dec.
    + assert (rm : forall w, remove Nat.eq_dec k w = filter (fun x => negb (k =? x)) w).
      { induction w; simpl; auto. destruct Nat.eq_dec.
        - subst. now rewrite Nat.eqb_refl.
        - rewrite (proj2 (Nat.eqb_neq k a) n). simpl. f_equal. auto. }
      rewrite rm. apply NoDup_filter. auto.
    + constructor; auto.
  - rewrite H0. auto.
Qed.
End Machine.

(* Read every surviving penny on the same zero-merge run of the
   Chapter 22 certification system, including repeated copies. *)
Require Import UniversalCertificationCost.
Theorem meter room legal B : run room legal B ->
  exists ms c, play room [] ms 0 c /\ holds room B c /\
    cs_total_cost StripMeter.machine ms = 0 /\
    cs_run StripMeter.machine ms ([],false) = (c,false).
Proof.
  intro h. destruct (pennies room B (normalize _ _ _ h)) as [c [path contents]].
  destruct (reach_play _ _ _ _ path) as [ms P].
  destruct (StripMeter.faithful _ _ _ _ _ P false) as [e price].
  exists ms,c. split; [exact P|]. split; [exact contents|]. split; assumption.
Qed.
