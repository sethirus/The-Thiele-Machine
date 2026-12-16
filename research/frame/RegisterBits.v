From Coq Require Import List Bool Arith Lia.
Require Import Spokes Wires.
Import ListNotations.
Section Bits.
Variables a b:nat.
Definition flip t l := emit (length l) t a b l.
Definition safe (word:list nat) l :=
  NoDup (a::b::word) /\ Forall (fun j=>away j l) (a::b::word).
Fixpoint inc (up:bool) word (l:tests) : list gate :=
  match word with
  | []=>[]
  | j::r=>inc up r (l++[(j,up)]) ++ flip j l
  end.
Lemma peel j r l : safe (j::r) l ->
  disjoint j a b l /\ ~In j r /\ forall c,safe r (l++[(j,c)]).
Proof.
  unfold safe,disjoint,away.
  repeat rewrite NoDup_cons_iff. repeat rewrite Forall_cons_iff.
  intros H. simpl in H. repeat rewrite map_app. cbn [map fst].
  repeat rewrite in_app_iff. simpl. repeat rewrite Forall_forall in *.
  intuition (try congruence).
  - repeat constructor;simpl;intuition.
  - rewrite Forall_forall. intros x ix. rewrite map_app,in_app_iff. simpl in *. intuition subst;auto.
    eauto.
Qed.
Lemma read_plus w l j c :
  check w (l++[(j,c)])=check w l && Bool.eqb (w j) c.
Proof.
  unfold check. rewrite forallb_app. simpl. now rewrite andb_true_r.
Qed.
Lemma same_checks l (v w:bank) :
  (forall i, In i (map fst l) -> v i=w i) -> check v l=check w l.
Proof.
  unfold check. induction l as [|[i c] l ih];simpl;auto.
  intros eq. rewrite eq by auto. rewrite ih by auto. auto.
Qed.
Lemma same_word (v w:bank) word :
  (forall i, In i word -> v i=w i) -> map v word=map w word.
Proof. apply map_ext_in. Qed.

Theorem increment up word l w : safe word l ->
  let v:=exec (inc up word l) w in
  map v word=fst (shift_word up (check w l) (map w word)) /\
  forall i, ~In i word -> v i=w i.
Proof.
  induction word as [|j r ih] in l|-*;intro h;[split;reflexivity|].
  destruct (peel _ _ _ h) as [dj [fresh next]].
  specialize (ih _ (next up)). cbn [inc]. rewrite cat. cbn zeta.
  set (v:=exec (inc up r (l++[(j,up)])) w) in *.
  destruct ih as [hi rest].
  pose proof (flip_correct (length l) _ _ _ _ (le_n _) dj v) as f.
  fold (flip j l) in f.
  assert (stable: check v l=check w l).
  { apply same_checks. intros i at_i. apply rest. intro ir.
    destruct h as [_ h]. apply Forall_forall with (x:=i) in h;[exact (h at_i)|simpl;auto]. }
  split.
  - cbn [map shift_word]. rewrite f,here,stable,rest by exact fresh.
    rewrite (same_word _ v r) by (intros;rewrite f,there;congruence).
    rewrite hi,read_plus. destruct (shift_word up (check w l && eqb (w j) up) (map w r));reflexivity.
  - intros i out. simpl in out. rewrite f,there,rest;intuition congruence.
Qed.

Fixpoint suffixes up (controls out:list nat) (l:tests) : list gate :=
  match controls,out with
  | i::cs,j::r => inc up (j::r) (l++[(i,true)]) ++ suffixes up cs r l
  | _,_=>[]
  end.
Definition apart controls out l :=
  safe out l /\ (forall i,In i controls -> ~In i (a::b::out)).
Lemma avoids controls out l w v : apart controls out l ->
  (forall i, ~In i out -> v i=w i) ->
  map v controls=map w controls /\ check v l=check w l.
Proof.
  intros [[_ h] avoid] fixed. split.
  - apply same_word. intros i hi. apply fixed. specialize (avoid i hi). simpl in avoid;tauto.
  - apply same_checks. intros i hi. apply fixed. intro inside.
    apply Forall_forall with (x:=i) in h;[exact (h hi)|simpl;auto].
Qed.
Lemma shift_off up z : shift_word up false z=(z,false).
Proof. induction z as [|x z ih];simpl;auto. rewrite ih. destruct x;reflexivity. Qed.
Theorem sum_bits up controls out l w :
  length controls=length out -> apart controls out l ->
  let v:=exec (suffixes up controls out l) w in
  map v out=(if check w l then accumulate up (map w controls) (map w out)
             else map w out) /\
  forall i, ~In i out -> v i=w i.
Proof.
  induction controls as [|i cs ih] in out,w|-*;destruct out as [|j r];intros len ok;
    try discriminate.
  - split;[destruct (check w l);reflexivity|auto].
  - pose proof ok as [[nd clean] apart_i].
    assert (safe_i:safe (j::r) (l++[(i,true)])).
    { split;[exact nd|]. rewrite Forall_forall. intros x hx.
      apply Forall_forall with (x:=x) in clean;auto. specialize (apart_i i (or_introl eq_refl)).
      unfold away in *. rewrite map_app,in_app_iff. simpl. intuition congruence. }
    pose proof (increment up _ _ w safe_i) as run.
    set (v:=exec (inc up (j::r) (l++[(i,true)])) w) in *.
    destruct run as [new fixed]. rewrite read_plus in new.
    destruct (avoids _ _ _ _ _ ok fixed) as [c e]. simpl in c.
    assert (tail:apart cs r l).
    { unfold apart,safe. repeat rewrite NoDup_cons_iff in *.
      repeat rewrite Forall_cons_iff in *. simpl in *. split;[intuition|].
      intros x h. specialize (apart_i x (or_intror h));tauto. }
    destruct (ih r v ltac:(simpl in len;lia) tail) as [endbits side].
    rewrite e in endbits. inversion c.
    cbn [suffixes]. rewrite cat. fold v. cbn zeta.
    split.
    + cbn [map] in new |- *.
      rewrite side by (repeat rewrite NoDup_cons_iff in nd;tauto).
      rewrite endbits. destruct (check w l) eqn:g.
      * rewrite andb_true_l in new. replace (eqb (w i) true) with (w i) in new by (destruct (w i);auto).
        cbn [map accumulate]. rewrite <-new. congruence.
      * rewrite andb_false_l,shift_off in new. exact new.
    + intros x hx. simpl in hx. rewrite side,fixed;tauto.
Qed.
End Bits.
Print Assumptions increment.
Print Assumptions sum_bits.
