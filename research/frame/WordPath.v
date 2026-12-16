(** Fixed-address path for one exchange. The low side wire is part of
    the word, so a path at side one never alters a departure at side zero. *)
From Coq Require Import List Bool Arith Lia.
Require Import Wires RegisterBits.
Import ListNotations.

Definition code := list bool.
Definition same := list_eq_dec Bool.bool_dec.
Definition swap (p q x:code) :=
  if same x p then q else if same x q then p else x.
Lemma conjugate p q r x : p<>r -> p<>q -> q<>r ->
  swap p q (swap q r (swap p q x))=swap p r x.
Proof. intros;unfold swap;repeat destruct same;congruence. Qed.
Definition pattern (w:bank) (ids:list nat) : tests := map (fun i=>(i,w i)) ids.
Lemma indices w ids : map fst (pattern w ids)=ids.
Proof. unfold pattern;rewrite map_map;apply map_id. Qed.
Lemma matches w x ids : check w (pattern x ids)=true <-> map w ids=map x ids.
Proof.
  unfold check,pattern. induction ids as [|i u ih];simpl;[tauto|].
  rewrite andb_true_iff, Bool.eqb_true_iff, ih;intuition congruence.
Qed.
Lemma coordinate (x y:bank) ids i :
  In i ids -> map x ids=map y ids -> x i=y i.
Proof.
  induction ids;[simpl;tauto|]. intros [->|h] eq;inversion eq;auto.
Qed.
Lemma toggle x j : put j true x j=negb (x j).
Proof. rewrite here;destruct (x j);auto. Qed.
Lemma apart_bit x j ids : In j ids -> map x ids<>map (put j true x) ids.
Proof.
  intros h eq. apply (coordinate _ _ _ _ h) in eq.
  rewrite toggle in eq. now destruct (x j).
Qed.

Section Route.
Variables (a b:nat) (ids:list nat) (l:tests).
Hypothesis ok : safe a b ids l.
Definition edge (x:bank) j :=
  flip a b j (pattern x (remove Nat.eq_dec j ids)++l).
Definition effect (gs:list gate) (x y:bank) :=
  forall w, let v:=exec gs w in
    (forall i, ~In i ids -> v i=w i) /\
    map v ids=(if check w l then swap (map x ids) (map y ids) (map w ids)
               else map w ids).
Lemma edge_ok j x : In j ids -> effect (edge x j) x (put j true x).
Proof.
  intro member. destruct ok as [nd clean].
  set (test:=pattern x (remove Nat.eq_dec j ids)++l).
  assert (valid:disjoint j a b test).
  { unfold disjoint,test,away. rewrite map_app,indices. repeat rewrite in_app_iff.
    repeat rewrite NoDup_cons_iff in nd. simpl in nd.
    rewrite Forall_forall in clean. unfold away in clean.
    pose proof (clean a ltac:(now left)). pose proof (clean b ltac:(now right;left)).
    pose proof (clean j ltac:(now right;right)).
    pose proof (remove_In Nat.eq_dec ids j).
    intuition (try congruence);match goal with h:In _ (remove _ _ _) |- _ => apply in_remove in h;tauto end. }
  intro w. set (v:=exec (edge x j) w).
  pose proof (flip_correct (length test) _ _ _ _ (le_n _) valid w) as f.
  change (forall i,v i=put j (check w test) w i) in f.
  assert (outside:forall i,i<>j -> v i=w i) by (intros;rewrite f,there;auto).
  split;[intros;apply outside;congruence|]. fold v.
  assert (key:check w (pattern x (remove Nat.eq_dec j ids))=true <->
    map w ids=map x ids \/ map w ids=map (put j true x) ids).
  { rewrite matches. split.
    - intros e. destruct (Bool.bool_dec (w j) (x j)) as [same_j|diff].
      + left. apply same_word. intros i hi. destruct (Nat.eq_dec i j);[congruence|].
        eapply coordinate;[|exact e];apply in_in_remove;auto.
      + right. apply same_word. intros i hi. destruct (Nat.eq_dec i j) as [->|ne].
        * rewrite toggle. destruct (w j),(x j);simpl;congruence.
        * rewrite there by auto. eapply coordinate;[|exact e];apply in_in_remove;auto.
    - intros [e|e];apply same_word;intros i hi;apply in_remove in hi as [h ne].
      + exact (coordinate _ _ _ _ h e).
      + apply (coordinate _ _ _ _ h) in e. now rewrite there in e. }
  assert (guard: check w test=check w (pattern x (remove Nat.eq_dec j ids)) && check w l)
    by apply forallb_app.
  destruct (check w l) eqn:on;[|rewrite andb_false_r in guard;apply same_word;
    intros i hi;rewrite f,guard;unfold put;destruct (i=?j),(w i);auto].
  rewrite andb_true_r in guard. unfold swap.
  destruct (same (map w ids) (map x ids)) as [e|n].
  - rewrite (proj2 key (or_introl e)) in guard. apply same_word. intros i h.
    rewrite f,guard. unfold put. now rewrite (coordinate _ _ _ _ h e).
  - destruct (same (map w ids) (map (put j true x) ids)) as [e|m].
    + rewrite (proj2 key (or_intror e)) in guard. apply same_word. intros i h.
      rewrite f,guard. unfold put at 1.
      rewrite (coordinate _ _ _ _ h e). unfold put. destruct (i=?j),(x i);auto.
    + assert (off:check w test=false) by (rewrite guard;destruct (check w (pattern _ _));tauto).
      apply same_word. intros i hi;rewrite f,off;unfold put;destruct (i=?j),(w i);auto.
Qed.

Lemma on_guard gs x y w : effect gs x y -> check (exec gs w) l=check w l.
Proof.
  intros law. destruct (law w) as [fixed _]. apply same_checks.
  intros i hi. apply fixed. intro h. destruct ok as [_ clean].
  apply Forall_forall with (x:=i) in clean;[apply (clean hi)|simpl;auto].
Qed.
Lemma join_path g h x y z :
  effect g x y -> effect h y z ->
  map x ids<>map z ids -> map x ids<>map y ids -> map y ids<>map z ids ->
  effect (g++h++g) x z.
Proof.
  intros left right u v p w. repeat rewrite cat.
  destruct (left w) as [a0 e0]. destruct (right (exec g w)) as [a1 e1].
  destruct (left (exec h (exec g w))) as [a2 e2].
  split.
  - intros i hi. now rewrite a2,a1,a0.
  - rewrite e2,e1,e0,(on_guard _ _ _ _ right),(on_guard _ _ _ _ left).
    destruct (check w l);[apply conjugate|];auto.
Qed.
Fixpoint path (x:bank) (steps:list nat) : list gate :=
  match steps with
  | []=>[]
  | [j]=>edge x j
  | j::tail=>edge x j ++ path (put j true x) tail ++ edge x j
  end.
Definition changes (x y:bank) steps :=
  NoDup steps /\ incl steps ids /\ forall j,In j ids -> (In j steps <-> x j<>y j).
Lemma different x y steps i :
  changes x y steps -> In i steps -> map x ids<>map y ids.
Proof.
  intros [_ [sub matchi]] here e.
  exact (proj1 (matchi i (sub i here)) here (coordinate _ _ _ _ (sub i here) e)).
Qed.
Lemma done_word x y : changes x y [] -> map x ids=map y ids.
Proof.
  intros [_ [_ rows]]. apply same_word. intros i hi.
  specialize (rows i hi). simpl in rows. destruct (x i),(y i);intuition congruence.
Qed.
Theorem path_ok x y steps : changes x y steps -> effect (path x steps) x y.
Proof.
  induction steps as [|j r ih] in x|-*;intro h.
  - intros w. rewrite (done_word _ _ h). split;[auto|].
    simpl. destruct (check w l);[unfold swap;destruct same;congruence|auto].
  - pose proof (different _ _ _ j h (or_introl eq_refl)) as xy.
    destruct h as [nd [sub rows]]. inversion nd as [|? ? fresh rest];subst.
    pose proof (sub j (or_introl eq_refl)) as member.
    assert (next:changes (put j true x) y r).
    { split;[auto|]. split;[intros i hi;apply sub;now right|].
      intros i hi. specialize (rows i hi). simpl in rows.
      destruct (Nat.eq_dec i j) as [->|ne].
      - rewrite toggle. destruct (x j),(y j);simpl;intuition congruence.
      - rewrite there by auto. intuition congruence. }
    destruct r as [|k u].
    + intro w. destruct (edge_ok j x member w) as [fixed moved]. split;[exact fixed|].
      rewrite (done_word _ _ next) in moved. exact moved.
    + eapply join_path;[apply edge_ok;exact member|exact (ih _ next)|exact xy|
         apply apart_bit;exact member|exact (different _ _ _ k next (or_introl eq_refl))].
Qed.
Definition differences (x y:bank):=filter (fun i=>xorb (x i) (y i)) ids.
Theorem exchange x y : effect (path x (differences x y)) x y.
Proof.
  apply path_ok. unfold differences. split.
  - apply NoDup_filter. destruct ok as [nd _]. repeat rewrite NoDup_cons_iff in nd;tauto.
  - split;[intros i h;apply filter_In in h;tauto|]. intros j h;rewrite filter_In.
    destruct (x j),(y j);simpl;intuition congruence.
Qed.
End Route.
Print Assumptions edge_ok.
Print Assumptions exchange.
