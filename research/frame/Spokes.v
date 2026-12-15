(** From the fixed list of enabled exchanges to all local turn rules.
    We work on decoded cards. The direction is the low bit of a departure. *)
From Coq Require Import List Bool Arith Lia ZArith Permutation.
Require Import ChainTour LocalTurns.
Import ListNotations OrderedVisits.
Open Scope nat_scope.

Definition other (d:dart):dart := (fst d,negb (snd d)).
Definition swap_cards (h c d:dart) :=
  if dart_eq d h then c else if dart_eq d c then h else d.
Fixpoint spokes (h:dart) (vs:list vertex) d :=
  match vs with
  | [] => d
  | v::u => spokes h u (swap_cards h (enter v) d)
  end.
Definition touched (h:dart) vs d := d=h \/ exists v, In v vs /\ d=enter v.

Lemma untouched h vs d : ~ touched h vs d -> spokes h vs d=d.
Proof.
  induction vs as [|v vs ih]; [auto|]. intro no.
  cbn [spokes]. unfold swap_cards.
  destruct (dart_eq d h); [exfalso; apply no;now left|].
  destruct (dart_eq d (enter v)); [exfalso;apply no;right;exists v;split;auto;now left|].
  apply ih. intros [e|[u [i e]]]; apply no; [now left|right; exists u;split;auto;now right].
Qed.

Lemma remains h vs d : touched h vs d -> touched h vs (spokes h vs d).
Proof.
  induction vs as [|v vs ih] in d|-*; [auto|]. intro hit. cbn [spokes].
  set (z:=swap_cards h (enter v) d).
  destruct (in_dec dart_eq z (h::map enter vs)) as [inside|outside].
  - assert (t:touched h vs z).
    { destruct inside as [e|i]; [left;auto|]. apply in_map_iff in i as [u [e a]].
      right; exists u;auto. }
    destruct (ih _ t) as [e|[u [i e]]]; [now left|right;exists u;split;auto;now right].
  - rewrite untouched.
    + unfold z,swap_cards. destruct (dart_eq d h); [right;exists v;split;auto;now left|].
      destruct (dart_eq d (enter v)); [now left|exact hit].
    + intros [e|[u [i e]]]; apply outside; [left;auto|right;rewrite e;now apply in_map].
Qed.

(** The first exchange sends the hub to the first child. Later
    exchanges leave that child in place. Starting there instead
    gets us to the hub in time for the next child. *)
Lemma spoke_links T h vs a : NoDup vs -> ~ In h (map enter vs) ->
   T a=spokes h vs h ->
   (forall v, In v vs -> T (leave v)=spokes h vs (enter v)) ->
   links T a vs h.
Proof.
  induction vs as [|v vs ih] in a|-*;intros nd fresh start next;[exact start|].
  inversion nd as [|? ? first rest];subst.
  assert (diff:enter v<>h) by (intro e;apply fresh;now left).
  split.
  - rewrite start. cbn [spokes]. unfold swap_cards.
    destruct (dart_eq h h) as [hh|hh]; [|contradiction]. apply untouched.
    intros [e|[u [i e]]];[contradiction|unfold enter in e;inversion e;subst;contradiction].
  - apply ih;auto.
    + intro i. apply fresh. now right.
    + rewrite next by now left. cbn [spokes]. unfold swap_cards.
      destruct (dart_eq (enter v) h);[contradiction|].
      destruct (dart_eq (enter v) (enter v)); congruence.
    + intros u i. rewrite next by now right. cbn [spokes]. unfold swap_cards.
      destruct (dart_eq (enter u) h) as [e|].
      * exfalso. apply fresh. right. rewrite <- e. now apply in_map.
      * destruct (dart_eq (enter u) (enter v)) as [e|];auto.
        unfold enter in e. inversion e;subst. contradiction.
Qed.

Section Rows.
Variable K:nat.
Definition kids j f y := map (atrow j) (children K f y).
Definition hub j y := leave (S j,y).
Definition uses j f y := touched (hub j y) (kids j f y).
Fixpoint row j f ys d :=
  match ys with
  | [] => d
  | y::tail => row j f tail (spokes (hub j y) (kids j f y) d)
  end.

Lemma owner_unique j f y z d : uses j f y d -> uses j f z d -> y=z.
Proof.
  unfold uses,touched,hub,kids,leave,enter.
  intros [e|[a [i e]]] [g|[b [k g]]];try congruence.
  apply in_map_iff in i as [u [p i]]. apply in_map_iff in k as [v [q k]].
  apply filter_In in i as [_ m], k as [_ n].
  apply Nat.eqb_eq in m,n. unfold atrow in *. congruence.
Qed.

Lemma idle_row j f ys d : (forall y, In y ys -> ~ uses j f y d) -> row j f ys d=d.
Proof.
  induction ys as [|y ys ih];auto. intro no. cbn [row].
  rewrite untouched by (apply no; now left). apply ih. intros z i; apply no;now right.
Qed.

Lemma one_hub j f ys y d : NoDup ys -> In y ys -> uses j f y d ->
  row j f ys d=spokes (hub j y) (kids j f y) d.
Proof.
  induction ys as [|z ys ih];intros nd pos hit;[contradiction|].
  inversion nd;subst. cbn [row].
  destruct (Nat.eq_dec z y) as [->|ne].
  - apply idle_row. intros u i use.
    assert (u=y) by (eapply owner_unique;[exact use|apply remains;exact hit]).
    subst;contradiction.
  - rewrite untouched.
    + apply ih;auto. destruct pos;congruence.
    + intro p. apply ne. eapply owner_unique;eauto.
Qed.

Fixpoint layers (fs:list (nat->nat)) d :=
  match fs with
  | [] => d
  | f::gs => row (length gs) f (seq 0 K) (layers gs d)
  end.

Definition earlier n (d:dart) := fst (fst d)<n \/
    (fst (fst d)=n /\ snd d=true).
Lemma within_row j f y d : uses j f y d -> earlier (S j) d /\ ~earlier j d.
Proof.
  intros [->|[v [i ->]]].
  - unfold earlier,hub,leave;simpl; intuition lia.
  - apply in_map_iff in i as [x [<- i]]. unfold earlier,enter,atrow;simpl;intuition lia.
Qed.

Lemma beyond fs d : ~earlier (length fs) d -> layers fs d=d.
Proof.
  induction fs as [|f fs ih];auto. intro h. cbn [layers].
  rewrite ih by (unfold earlier in *;simpl in *;intuition lia).
  apply idle_row. intros y _ t. apply h. apply (within_row _ _ _ _ t).
Qed.

Lemma distinct_row j xs : NoDup xs -> NoDup (map (atrow j) xs).
Proof.
  induction 1; [constructor|]. constructor;auto. intro i.
  apply in_map_iff in i as [u [e i]]. unfold atrow in e; inversion e;subst;contradiction.
Qed.

Lemma all_levels fs (R:dart->dart)
    (away:forall d,earlier (length fs) d->R d=d) :
    levels K (fun d=>R (layers fs (other d))) fs.
Proof.
  induction fs as [|f gs ih] in R,away|-*.
  - intros y _. apply away. now right.
  - cbn [layers levels]. split.
    + apply (ih (fun d=>R (row (length gs) f (seq 0 K) d))).
      intros d e. rewrite idle_row.
      * apply away. unfold earlier in *; simpl in *;intuition lia.
      * intros y _ t. apply (proj2 (within_row _ _ _ _ t));auto.
    + intros y small.
      assert (one:forall d, uses (length gs) f y d ->
         R (row (length gs) f (seq 0 K) (layers gs d)) =
           spokes (hub (length gs) y) (kids (length gs) f y) d).
      { intros d u. rewrite beyond by (apply (proj2 (within_row _ _ _ _ u))).
        rewrite (one_hub _ _ _ y) by (auto using seq_NoDup;apply in_seq;lia).
        apply away. apply (proj1 (within_row _ f y _ (remains _ _ _ u))). }
      apply spoke_links.
      * apply distinct_row. apply NoDup_filter,seq_NoDup.
      * intro i. apply in_map_iff in i as [v [e _]]. discriminate.
      * apply one. now left.
      * intros v i. apply one. right; exists v;auto.
Qed.

Definition extras (fs:list (nat->nat)) pads :=
  map (atrow (length fs)) (after_zero K) ++ pads.
Definition rotation fs pads d :=
  spokes (enter (top fs)) (extras fs pads) (layers fs d).
Definition forward fs pads d := rotation fs pads (other d).

Theorem compiled fs pads (far:forall i y,In (i,y) pads->length fs<i) (nd:NoDup pads) :
  levels K (forward fs pads) fs /\ root_links K (forward fs pads) fs pads /\
  padded (forward fs pads) pads.
Proof.
  assert (late:forall v,In v (extras fs pads)->length fs<=fst v /\ v<>top fs).
  { intros [i y] p. apply in_app_iff in p as [p|p].
    - apply in_map_iff in p as [u [e h]]. unfold after_zero in h. apply in_seq in h.
      unfold atrow in e. unfold top,atrow. inversion e;subst. simpl. split;[lia|].
      intro E. inversion E;lia.
    - specialize (far _ _ p). unfold top,atrow;simpl. split;[lia|intro e;inversion e;lia]. }
  assert (protected:forall d,earlier (length fs) d ->
       spokes (enter (top fs)) (extras fs pads) d=d).
  { intros d h. apply untouched. intros [e|[v [p e]]];subst d;unfold earlier,enter,top,atrow in h;simpl in h.
    - intuition lia.
    - destruct (late v p). intuition lia. }
  split.
  - apply (all_levels fs _ protected).
  - split.
    + unfold root_links. apply spoke_links.
      * apply distinct_join;auto.
        -- apply distinct_row,seq_NoDup.
        -- intros v inv i. apply in_map_iff in inv as [y [<- _]]. specialize (far _ _ i). lia.
      * intro i. apply in_map_iff in i as [v [e p]].
        apply (proj2 (late v p)). inversion e;auto.
      * unfold forward,rotation. rewrite beyond;[reflexivity|].
        unfold earlier,other,leave,top,atrow;simpl;intuition lia.
      * intros v p. unfold forward,rotation. rewrite beyond;[reflexivity|].
        destruct (late v p). unfold earlier,other,leave;simpl;intuition lia.
    + intros [i y] p. specialize (far _ _ p). unfold forward,rotation.
      rewrite beyond by (unfold earlier,other,enter;simpl;intuition lia).
      rewrite untouched; [reflexivity|]. intros [e|[v [_ e]]];discriminate.
Qed.
End Rows.
Print Assumptions compiled.

Lemma twice h c d : swap_cards h c (swap_cards h c d)=d.
Proof. unfold swap_cards. repeat destruct dart_eq;congruence. Qed.
Fixpoint unspoke (h:dart) (vs:list vertex) d :=
  match vs with
  | [] => d
  | v::u => swap_cards h (enter v) (unspoke h u d)
  end.
Lemma unwind h vs d : unspoke h vs (spokes h vs d)=d.
Proof.
  induction vs in d|-*;auto. cbn [spokes unspoke]. rewrite IHvs. apply twice.
Qed.

Section Return.
Variable K:nat.
Fixpoint unrow j f ys d :=
  match ys with
  | [] => d
  | y::tail => unspoke (hub j y) (kids K j f y) (unrow j f tail d)
  end.
Fixpoint unlayer (fs:list (nat->nat)) d :=
  match fs with
  | [] => d
  | f::gs => unlayer gs (unrow (length gs) f (seq 0 K) d)
  end.
Lemma undo_row j f ys d : unrow j f ys (row K j f ys d)=d.
Proof.
  induction ys in d|-*;auto. cbn [unrow row]. rewrite IHys. apply unwind.
Qed.
Lemma undo_layers fs d : unlayer fs (layers K fs d)=d.
Proof.
  induction fs;auto. cbn [unlayer layers]. now rewrite undo_row.
Qed.
Definition backward fs pads d :=
  other (unlayer fs (unspoke (enter (top fs)) (extras K fs pads) d)).
Lemma reverse_cards fs pads d : backward fs pads (forward K fs pads d)=d.
Proof.
  unfold backward,forward,rotation. rewrite unwind,undo_layers.
  destruct d as [? []];reflexivity.
Qed.

(** The bit program selects between these two lists by its side bit.
    Reversing the whole list of exchanges reverses the cycle on cards. *)
Lemma reverse_cycle F B w :
    (forall d,B (F d)=d) -> cycle F w -> cycle B (rev w).
Proof.
  intros cancel h. destruct w as [|a u];[intros x l e;discriminate|].
  specialize (h a u eq_refl). unfold path in h.
  assert (inv:map B (u++[a])=a::u).
  { rewrite <-h,map_map. rewrite (map_ext _ (fun x=>x)) by exact cancel. apply map_id. }
  cbn [rev]. apply rotate_one. intros x l e. inversion e;subst. unfold path.
  apply (f_equal (@rev dart)) in inv. rewrite <-map_rev,rev_app_distr in inv. exact inv.
Qed.

Theorem decoded_tour x0 fs pads (start:x0<K) (ne:fs<>[]) (law:legal K fs)
    (far:forall i y,In (i,y) pads->length fs<i) (nd:NoDup pads)
    (p:bool) d c o (hd:In d (universe K (length fs) pads)) :
    let step:=if p then backward fs pads else forward K fs pads in
    let '(seen,finish):=trip step (2*(K*S (length fs)+length pads)) d in
    finish=d /\ exists q,
      readback p c o (map (sound x0 (length fs)) seen) =
      (c+Z.of_nat K,o+Z.of_nat (answer x0 fs)+q*Z.of_nat K)%Z.
Proof.
  intro step.
  destruct (compiled K fs pads far nd) as [a [b e]].
  pose proof (local_circuit K x0 start _ fs pads a b e) as cy.
  destruct (all_once K x0 fs pads start ne law far nd) as [perm _].
  set (w:=cards K fs pads). set (v:=if p then rev w else w).
  assert (round:cycle step v).
  { unfold step,v. destruct p; [eapply reverse_cycle;[apply reverse_cards|]|];exact cy. }
  assert (inside:In d v).
  { apply (Permutation_in _ perm) in hd. unfold v. destruct p;[apply (proj1 (in_rev _ _))|];exact hd. }
  destruct (@in_split dart d v inside) as [l [r cut]].
  rewrite cut in round. apply rotate in round.
  specialize (round d (r++l) eq_refl). apply replay_path in round.
  pose proof (event_word K x0 start fs pads ne far) as ev. fold w in ev.
  assert (len:2*(K*S (length fs)+length pads)=S (length (r++l))).
  { pose proof (circuit_length K x0 start fs (length pads) ne law) as size.
    pose proof (eq_trans (f_equal (@length event) ev) size) as size2. rewrite map_length in size2.
    apply (f_equal (@length dart)) in cut. unfold v in cut.
    rewrite app_length in cut |- *. cbn [length] in cut. destruct p;rewrite ?rev_length in cut;lia. }
  rewrite len,round. split;[reflexivity|]. change (d::r++l) with ((d::r)++l).
  rewrite map_app. apply (table_readback K x0 start fs (length pads) p c o);auto.
  rewrite <-map_app. transitivity (map (sound x0 (length fs)) v).
  - apply f_equal; symmetry; exact cut.
  - unfold v.
  destruct p; [rewrite map_rev; apply f_equal|];exact ev.
Qed.
End Return.
Print Assumptions reverse_cards.
Print Assumptions decoded_tour.

(** Neighbouring exchanges out and back. Every interior point keeps
    its original occupant, even if used as a path by another hub. *)
Fixpoint along (a:dart) mid (b d:dart) :=
  match mid with
  | [] => swap_cards a b d
  | v::u => swap_cards a v (along v u b (swap_cards a v d))
  end.
Lemma change_ends a v b d : a<>v -> a<>b -> v<>b ->
  swap_cards a v (swap_cards v b (swap_cards a v d))=swap_cards a b d.
Proof.
  intros av ab vb.
  destruct (dart_eq d a) as [->|da]; [unfold swap_cards;repeat destruct dart_eq;congruence|].
  destruct (dart_eq d v) as [->|dv]; [unfold swap_cards;repeat destruct dart_eq;congruence|].
  unfold swap_cards; repeat destruct dart_eq;congruence.
Qed.
Theorem endpoints a mid b d : NoDup (a::mid++[b]) ->
   along a mid b d=swap_cards a b d.
Proof.
  induction mid as [|v u ih] in a,d|-*; [reflexivity|].
  intro nd. inversion nd as [|? ? fresh tail];subst. cbn [along].
  rewrite ih by exact tail. apply change_ends.
  - intro e; apply fresh;now left.
  - intro e;apply fresh;right;apply in_app_iff;right;now left.
  - inversion tail;subst. intro e;subst. apply H1. apply in_app_iff;right;now left.
Qed.
Print Assumptions endpoints.

(** The low end of a word comes first. An addition carries past a
    one and a subtraction past a zero. All tests use the old bits. *)
Fixpoint value (w:list bool) : nat :=
  match w with
  | [] => 0
  | b::tail => (if b then 1 else 0)+2*value tail
  end.
Fixpoint shift_word (up enabled:bool) (w:list bool) : list bool*bool :=
  match w with
  | [] => ([],enabled)
  | b::tail =>
      let '(hi,c):=shift_word up (enabled && Bool.eqb b up) tail in
      (xorb b enabled::hi,c)
  end.
Definition bit (c:bool) := if c then 1 else 0.

Theorem carry up enabled w :
  let '(v,overflow):=shift_word up enabled w in
  length v=length w /\
  if up then value v + bit overflow * 2^length w=value w + bit enabled
  else value v + bit enabled=value w + bit overflow * 2^length w.
Proof.
  induction w as [|b w ih] in enabled|-*.
  - destruct up,enabled;split;reflexivity.
  - cbn [shift_word]. specialize (ih (enabled && Bool.eqb b up)).
    destruct (shift_word up _ w) as [hi c]. destruct ih as [len eq].
    split;[now simpl;rewrite len|].
    destruct up,b,enabled,c;cbn [value bit Bool.eqb andb xorb length Nat.pow] in *;lia.
Qed.
Print Assumptions carry.

(** The output is changed one suffix at a time. Once we have dealt
    with the counter's low bit, the new output's low bit is final. *)
Fixpoint accumulate (up:bool) (counter output:list bool) : list bool :=
  match counter with
  | [] => output
  | b::cs =>
      match fst (shift_word up b output) with
      | [] => []
      | v::tail => v::accumulate up cs tail
      end
  end.
Theorem weighted up counter output : length output=length counter ->
  let answer:=accumulate up counter output in
  length answer=length output /\ exists m:Z,
    (Z.of_nat (value answer)=Z.of_nat (value output) +
       (if up then 1 else -1)*Z.of_nat (value counter) +
       m*Z.of_nat (2^length output))%Z.
Proof.
  induction counter as [|b cs ih] in output|-*;intro eq.
  - split;[reflexivity|]. exists 0%Z. cbn [accumulate value]. ring.
  - pose proof (carry up b output) as change. cbn [accumulate].
    destruct (shift_word up b output) as [[|v hi] c] eqn:E;
      destruct change as [len effect];[simpl in len,eq;lia|].
    cbn [fst]. simpl in len,eq.
    destruct (ih hi ltac:(lia)) as [size [m add]].
    split;[cbn [length];lia|].
    rewrite <-len. cbn [length Nat.pow].
    rewrite <-len in effect. cbn [Nat.pow] in effect.
    destruct up.
    + exists (m-Z.of_nat (bit c))%Z.
      destruct b,v;cbn [bit value] in *;nia.
    + exists (m+Z.of_nat (bit c))%Z.
      destruct b,v;cbn [bit value] in *;nia.
Qed.
Print Assumptions weighted.
