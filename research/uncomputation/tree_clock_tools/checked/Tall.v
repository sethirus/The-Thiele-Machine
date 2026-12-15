(** Check a long heap walk without rebuilding a tower of functions.
    Addresses in the live list are binary. The book uses unary addresses. *)
From Coq Require Import List Arith Lia NArith Bool.
Require Import ch22_tree_floors Fast.
Import ListNotations.
Open Scope nat_scope.

Definition seen (xs:list N) (v:nat) := existsb (N.eqb (N.of_nat v)) xs.
Definition change xs v :=
  if seen xs v then remove N.eq_dec (N.of_nat v) xs else N.of_nat v :: xs.

Lemma member xs v : seen xs v=true <-> In (N.of_nat v) xs.
Proof.
  unfold seen. rewrite existsb_exists. split.
  - intros [x [hx e]]. apply N.eqb_eq in e. now subst.
  - intro h. exists (N.of_nat v). now rewrite N.eqb_refl.
Qed.

Lemma move xs v u : seen (change xs v) u = toggle v (seen xs) u.
Proof.
  unfold change,toggle. destruct (Nat.eqb_spec u v) as [->|ne].
  - destruct (seen xs v) eqn:used; apply Bool.eq_true_iff_eq; rewrite member.
    + split;[intro h;now apply in_remove in h as [_ bad]|discriminate].
    + split;[auto|intro;now left].
  - assert (different:N.of_nat u<>N.of_nat v) by (intro e;apply ne;now apply Nat2N.inj).
    apply Bool.eq_true_iff_eq. rewrite !member. destruct (seen xs v).
    + split;[intro h;now apply in_remove in h|apply in_in_remove;congruence].
    + simpl. intuition congruence.
Qed.

Definition finish n clean (b:board) :=
  if clean : bool then forallb (fun u=>Bool.eqb (b u) (u =? 0)) (seq 0 n)
  else b 0.

Fixpoint accepts n s clean xs load ms :=
  match ms with
  | [] => finish n clean (seen xs)
  | v::rest =>
    let used := seen xs v in
    (v <? n) && forallb (seen xs) (heap_kids n v) && (used || (load <? s)) &&
    accepts n s clean (change xs v) (if used then pred load else S load) rest
  end.

Lemma sound n s clean ms : forall xs load b,
  (forall u,seen xs u=b u) ->
  accepts n s clean xs load ms=true ->
  check_count n (heap_kids n) s b load ms=true /\ finish n clean (run b ms)=true.
Proof.
  induction ms as [|v ms ih]; intros xs load b same h.
  - split;[auto|]. cbn [accepts] in h. change (finish n clean b=true).
    unfold finish in *. destruct clean; [|now rewrite <-same].
    rewrite forallb_forall in h |- *. intros u hu. rewrite <-same. auto.
  - cbn [accepts] in h. rewrite andb_true_iff in h. destruct h as [h rest].
    assert (eq:forall u,seen (change xs v) u=toggle v b u).
    { intro u. rewrite move. unfold toggle. now rewrite same. }
    specialize (ih _ _ _ eq rest) as [tail final]. split; [|exact final].
    cbn [check_count]. rewrite andb_true_iff,<-same. split;[|assumption].
    rewrite !andb_true_iff,forallb_forall in h |- *. destruct h as [[hn ha] hc].
    repeat split;auto. intros u hu. rewrite <-same. auto.
Qed.

Definition verify h s clean ms :=
  let n:=tree_size h in
  let len:=if clean : bool then 4*n-1-2*s else 2*n-s in
  (length ms =? len) && accepts n s clean [] 0 ms.

Theorem floors h s clean ms :
  verify h s clean ms=true -> if clean then tidy h s ms else paced h s ms.
Proof.
  unfold verify. rewrite andb_true_iff, Nat.eqb_eq. intros [len hms].
  destruct (sound _ _ _ ms [] 0 empty (fun _=>eq_refl) hms) as [ok done].
  apply start_count in ok. unfold finish in done. destruct clean;split;auto.
  split;[now apply alone_check|auto].
Qed.

Print Assumptions floors.
