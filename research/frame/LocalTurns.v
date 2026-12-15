(** The local turns in the chain program, with blank or arbitrary
    borrowed starting contents. Use the last table first, as in ChainTour. *)
From Coq Require Import List Bool ZArith Lia Arith Permutation.
From Kernel Require Import AxCore.
Require Import ChainTour.
Import ListNotations OrderedVisits.
Open Scope nat_scope.

Definition vertex := (nat*nat)%type.
Definition dart := (vertex*bool)%type.
Definition enter (v:vertex) : dart := (v,false).
Definition leave (v:vertex) : dart := (v,true).
Definition block v w := enter v :: w ++ [leave v].
Definition path (T:dart->dart) a w b := map T (a::w) = w++[b].

(* A list of siblings gives one instruction at the parent entrance and
   one at each sibling exit. The endpoints agree even for empty lists. *)
Fixpoint links (T:dart->dart) a vs b :=
  match vs with
  | [] => T a=b
  | v::u => T a=enter v /\ links T (leave v) u b
  end.

Lemma splice T a v w b u : T a=enter v ->
  path T (enter v) w (leave v) -> path T (leave v) u b ->
  path T a (block v w ++ u) b.
Proof.
  intros e p q. unfold path in *. unfold block.
  change (T a :: map T ((enter v::w++[leave v])++u) = ((enter v::w++[leave v])++u)++[b]).
  cbn [app]. rewrite <- !app_assoc. change (T a :: map T ((enter v::w)++leave v::u)=enter v::w++leave v::u++[b]).
  rewrite map_app,p,q,e. now rewrite <- app_assoc.
Qed.

Lemma join {A} T (ids:A->vertex) (contents:A->list dart) xs a b :
  links T a (map ids xs) b ->
  (forall x,In x xs->path T (enter (ids x)) (contents x) (leave (ids x))) ->
  path T a (flat_map (fun x=>block (ids x) (contents x)) xs) b.
Proof.
  revert a. induction xs as [|x l ih];intros a edges sub.
  - change (T a=b) in edges. unfold path;simpl. now rewrite edges.
  - destruct edges as [e rest]. apply splice;auto.
    + apply sub;now left.
    + apply ih;auto. intros. apply sub;now right.
Qed.

Lemma prefix_links T {A} (ids:A->vertex) (contents:A->list dart) xs a b tail u :
  links T a (map ids xs++tail) b ->
  (forall x,In x xs->path T (enter (ids x)) (contents x) (leave (ids x))) ->
  (forall c,links T c tail b ->path T c u b) ->
  path T a (flat_map (fun x=>block (ids x) (contents x)) xs++u) b.
Proof.
  revert a. induction xs as [|x l ih];intros a edges sub finish.
  - now apply finish.
  - destruct edges as [e rest]. cbn [flat_map]. rewrite <- app_assoc. apply splice;auto.
    + apply sub;now left.
    + apply ih;auto. intros. apply sub;now right.
Qed.

Section Tables.
Variable K:nat.
Definition atrow (n y:nat):vertex:=(n,y).
Fixpoint inner (fs:list (nat->nat)) y :=
  match fs with
  | [] => @nil dart
  | f::gs => flat_map (fun x=>block (atrow (length gs) x) (inner gs x))
                      (children K f y)
  end.
Definition branch fs y:=block (atrow (length fs) y) (inner fs y).
Definition spare (v:vertex):=block v [].
Fixpoint levels (T:dart->dart) (fs:list (nat->nat)) :=
  match fs with
  | [] => forall y,y<K->T (enter (0,y))=leave (0,y)
  | f::gs => levels T gs /\ forall y,y<K->
       links T (enter (length fs,y))
         (map (atrow (length gs)) (children K f y)) (leave (length fs,y))
  end.

Lemma traverse T fs (law:levels T fs) y (hy:y<K) :
  path T (enter (length fs,y)) (inner fs y) (leave (length fs,y)).
Proof.
  revert y hy. induction fs as [|f gs ih];intros y hy.
  - unfold path;simpl. now rewrite law by auto.
  - destruct law as [low high]. apply join;[apply high;auto|].
    intros x h. apply filter_In in h as [h _]. apply ih;auto. apply in_seq in h as [_ hx]. lia.
Qed.

Variable x0:nat.
Hypothesis start:x0<K.
Definition after_zero := seq 1 (K-1).
Definition top (fs:list (nat->nat)) := atrow (length fs) 0.
Definition cards fs pads :=
  leave (top fs)::(flat_map (branch fs) after_zero++
    flat_map spare pads++enter (top fs)::inner fs 0).
Definition root_links T (fs:list (nat->nat)) pads :=
  links T (leave (top fs)) (map (atrow (length fs)) after_zero++pads) (enter (top fs)).
Definition padded T pads := forall v,In v pads->T (enter v)=leave v.
Definition cycle (T:dart->dart) (w:list dart) :=
  forall a u,w=a::u -> path T a u a.

Theorem local_circuit T fs pads (rules:levels T fs)
    (root:root_links T fs pads) (extra:padded T pads) :
    cycle T (cards fs pads).
Proof.
  intros a u ew. unfold cards in ew. inversion ew; subst.
  unfold path. change (T (leave (top fs)) ::
     map T (flat_map (branch fs) after_zero++flat_map spare pads++enter (top fs)::inner fs 0) =
    (flat_map (branch fs) after_zero++flat_map spare pads++enter (top fs)::inner fs 0)++[leave (top fs)]).
  pose proof (traverse T fs rules 0 ltac:(lia)) as last.
  assert (run:path T (leave (top fs)) (flat_map (branch fs) after_zero++flat_map spare pads) (enter (top fs))).
  { apply (prefix_links T (atrow (length fs)) (inner fs) after_zero _ _ pads).
    - exact root.
    - intros x hx. apply traverse;auto. apply in_seq in hx. lia.
    - intros c l. unfold spare.
      apply (join T (fun v=>v) (fun _=>[]) pads);[now rewrite map_id|].
      intros v hv. unfold path;simpl. now rewrite extra by auto. }
  unfold path in run,last. change (map T (enter (top fs)::inner fs 0)=inner fs 0++[leave (top fs)]) in last.
  rewrite app_assoc, map_app. cbn [map] in run. rewrite app_comm_cons,run,last.
  now rewrite <- !app_assoc.
Qed.

Definition sound n (d:dart):event :=
  let '(i,y,u):=d in
  if u then
    if i =? 0 then if y =? x0 then star else blank
    else if i =? n then if y =? 0 then first else count_ascent
    else blank
  else blank.

Lemma mapped_flat {A B C} (g:B->C) (f:A->list B) h xs :
  (forall i,In i xs->map g (f i)=h i) ->
  map g (flat_map f xs)=flat_map h xs.
Proof.
  induction xs as [|i l ih];intros eq;[reflexivity|].
  cbn [flat_map]. rewrite map_app,eq by now left. f_equal. apply ih.
  intros;apply eq;now right.
Qed.

Lemma lower_sound n fs y : length fs<n ->
  map (sound n) (branch fs y)=visit K x0 fs y blank.
Proof.
  revert y. induction fs as [|f fs ih];intros y lt.
  - reflexivity.
  - unfold branch,block. cbn [inner map visit]. rewrite map_app.
    f_equal. f_equal.
    + apply mapped_flat. intros x _. apply ih. cbn [length] in lt. lia.
    + change ([if S (length fs) =? n then if y =? 0 then first else count_ascent else blank]=[blank]).
      cbn [length] in lt. destruct (Nat.eqb_spec (S (length fs)) n); [lia|reflexivity].
Qed.

Lemma top_sound fs y : fs<>[] ->
  map (sound (length fs)) (enter (atrow (length fs) y)::inner fs y)=body K x0 fs y.
Proof.
  destruct fs as [|f gs];[contradiction|]. intro.
  unfold body. cbn [visit inner]. rewrite app_comm_cons,removelast_last.
  cbn [map]. f_equal. apply mapped_flat. intros x _. apply lower_sound. simpl;lia.
Qed.

Lemma rest_sound fs a n : fs<>[] -> 0<a ->
  map (sound (length fs)) (flat_map (branch fs) (seq a n))=range_visits K x0 fs a n.
Proof.
  revert a. induction n;intros a ne pos;[reflexivity|].
  cbn [seq flat_map range_visits]. rewrite map_app,IHn by auto with arith.
  unfold branch,block at 1. rewrite app_comm_cons,map_app,top_sound by auto.
  rewrite <- app_assoc. f_equal. destruct fs as [|f gs];[contradiction|].
  cbn [length map sound leave atrow app]. rewrite Nat.eqb_refl. destruct a; [lia|reflexivity].
Qed.

Lemma spare_sound n pads :
  (forall i y,In (i,y) pads->n<i) ->
  map (sound n) (flat_map spare pads)=repeat blank (2*length pads).
Proof.
  induction pads as [|[i y] l ih];intros far; [reflexivity|].
  specialize (ih (fun i y h=>far i y (or_intror h))).
  specialize (far i y (or_introl eq_refl)).
  cbn [flat_map spare block app map length].
  replace (2*S (length l)) with (S (S (2*length l))) by lia.
  rewrite ih. destruct i; [lia|].
  unfold sound at 1 2. cbn [enter leave]. destruct (Nat.eqb_spec (S i) n);[lia|reflexivity].
Qed.

Theorem event_word fs pads (ne:fs<>[])
    (far:forall i y,In (i,y) pads->length fs<i) :
  map (sound (length fs)) (cards fs pads)=around K x0 fs (length pads).
Proof.
  unfold cards,around,top,after_zero. cbn [map].
  rewrite !map_app,rest_sound,spare_sound,top_sound by auto with arith.
  destruct fs as [|f gs]; [contradiction|]. cbn [sound leave atrow length].
  now rewrite Nat.eqb_refl.
Qed.
End Tables.

Lemma distinct_join {A} (l r:list A) : NoDup l -> NoDup r ->
  (forall x, In x l -> ~ In x r) -> NoDup (l++r).
Proof.
  intros d e. induction d as [|x l hx nd ih];intros diff;[auto|].
  simpl. constructor.
  - rewrite in_app_iff. specialize (diff x (or_introl eq_refl)). tauto.
  - apply ih. intros. apply diff. now right.
Qed.

Lemma distinct_product {A B} (l:list A) (r:list B) :
  NoDup l -> NoDup r -> NoDup (list_prod l r).
Proof.
  intros d e. induction d as [|x l hx nd ih]; [constructor|].
  simpl. apply distinct_join;auto.
  - clear ih. induction e;[constructor|]. simpl. constructor;auto.
    intro h. apply in_map_iff in h as [y [eq ins]]. inversion eq. subst. contradiction.
  - intros [a b] h k. apply in_map_iff in h as [y [eq ins]].
    apply in_prod_iff in k. inversion eq;subst;tauto.
Qed.

Section AllDarts.
Variable K:nat.
Definition ordinary n:=list_prod (seq 0 (S n)) (seq 0 K).
Definition universe n pads:=list_prod (ordinary n++pads) [false;true].

Lemma in_branch fs i y bit : legal K fs -> i<=length fs -> y<K ->
  exists z,z<K /\ In ((i,y),bit) (branch K fs z).
Proof.
  revert i. induction fs as [|f gs ih]; intros i law le small.
  - assert (i=0) by (simpl in le; lia). subst. exists y. split;auto.
    destruct bit;unfold branch,block;simpl;auto.
  - destruct (Nat.eq_dec i (length (f::gs))) as [->|lower].
    + exists y. split;auto. unfold branch,block. destruct bit.
      * right. apply in_app_iff. right. now left.
      * now left.
    + inversion law as [|? ? ok rest];subst.
      destruct (ih i rest ltac:(simpl in le,lower;lia) small) as [z [hz inside]].
      exists (f z). split;auto. unfold branch,block. right. apply in_app_iff. left.
      cbn [inner]. apply in_flat_map. exists z. split;auto.
      apply filter_In. split; [apply in_seq;lia|apply Nat.eqb_refl].
Qed.

Lemma covers fs pads : legal K fs ->
   incl (universe (length fs) pads) (cards K fs pads).
Proof.
  intros law [[i y] bit] h. apply in_prod_iff in h as [h _].
  apply in_app_iff in h. unfold cards. destruct h as [h|h].
  - apply in_prod_iff in h as [iok yok]. apply in_seq in iok,yok.
    destruct (in_branch fs i y bit law ltac:(lia) ltac:(lia)) as [z [hz inb]].
    destruct z as [|z].
    + unfold branch,block in inb.
      destruct inb as [a|a].
      * right. apply in_app_iff. right. apply in_app_iff. right. now left.
      * apply in_app_iff in a. destruct a as [c|[c|c]].
        -- right. apply in_app_iff. right. apply in_app_iff. right. now right.
        -- now left.
        -- contradiction.
    + right. apply in_app_iff. left. apply in_flat_map.
      exists (S z). split;auto. unfold after_zero. apply in_seq. lia.
  - right. apply in_app_iff. right. apply in_app_iff. left.
    apply in_flat_map. exists (i,y). split;auto. destruct bit;simpl;auto.
Qed.

Theorem all_once x0 fs pads (start:x0<K) (ne:fs<>[]) (law:legal K fs)
   (far:forall i y,In (i,y) pads->length fs<i) (nd:NoDup pads) :
   Permutation (universe (length fs) pads) (cards K fs pads) /\
   NoDup (cards K fs pads).
Proof.
  assert (d:NoDup (universe (length fs) pads)).
  { apply distinct_product.
    - apply distinct_join;auto.
      + apply distinct_product;apply seq_NoDup.
      + intros [i y] h c. apply in_prod_iff in h as [h _].
        apply in_seq in h. specialize (far i y c). lia.
    - constructor;[simpl;intuition discriminate|constructor;[auto|constructor]]. }
  assert (le:length (cards K fs pads)<=length (universe (length fs) pads)).
  { rewrite <- (map_length (sound x0 (length fs)) (cards K fs pads)),
      (event_word K x0 start fs pads ne far),circuit_length by auto.
    unfold universe,ordinary. rewrite prod_length,app_length,prod_length,!seq_length.
    simpl length. nia. }
  split;[apply NoDup_Permutation_bis|apply NoDup_incl_NoDup with (universe (length fs) pads)];auto using covers.
Qed.
End AllDarts.

Lemma dart_eq (x y:dart) : {x=y}+{x<>y}.
Proof. decide equality; [apply Bool.bool_dec|decide equality;apply Nat.eq_dec]. Defined.

Lemma rotate_one T d w : cycle T (d::w) -> cycle T (w++[d]).
Proof.
  intro h. specialize (h d w eq_refl). unfold path in h.
  destruct w as [|a l].
  - intros x t e. inversion e. subst. exact h.
  - cbn [map app] in h. inversion h as [[fst rest]].
    intros x t e. inversion e. subst x t. unfold path. rewrite app_comm_cons,map_app.
    cbn [map]. now rewrite rest.
Qed.

Lemma rotate T l r : cycle T (l++r) -> cycle T (r++l).
Proof.
  revert r. induction l as [|d l ih];intros r h;[now rewrite app_nil_r|].
  apply rotate_one in h. rewrite <- app_assoc in h. apply ih in h.
  rewrite <- app_assoc in h. exact h.
Qed.

Lemma map_back (l r:list dart) :
  NoDup l -> length l=length r -> exists B, map B l=r.
Proof.
  intro nd. revert r. induction nd as [|x l fresh nd ih];intros [|a r] eq;
      try discriminate;[exists (fun x=>x);reflexivity|].
  destruct (ih r ltac:(simpl in eq;lia)) as [B e].
  exists (fun d=>if dart_eq d x then a else B d). simpl.
  destruct (dart_eq x x);[|contradiction]. f_equal. rewrite <-e.
  apply map_ext_in. intros i hi. destruct dart_eq;[subst;contradiction|auto].
Qed.

Definition extend (T:dart->dart) w d :=
  if in_dec dart_eq d w then T d else d.

Lemma mapped_cycle T d w (cy:cycle T (d::w)) :
  map (extend T (d::w)) (d::w) = w++[d].
Proof.
  rewrite (map_ext_in _ T); [apply (cy d w eq_refl)|].
  intros i hi. unfold extend. destruct in_dec;tauto.
Qed.

Lemma inverse_turn T d w (cy:cycle T (d::w)) (nd:NoDup (d::w)) :
  let F:= extend T (d::w) in
  exists B,(forall i,B (F i)=i) /\ (forall i,F (B i)=i) /\
    cycle F (d::w) /\ cycle B (rev (d::w)).
Proof.
  intro F. pose proof (mapped_cycle T d w cy) as e. fold F in e.
  assert (p:Permutation (d::w) (w++[d])) by apply Permutation_cons_append.
  destruct (map_back (w++[d]) (d::w) (Permutation_NoDup p nd)
    (eq_sym (Permutation_length p))) as [G inv].
  set (B:=extend G (d::w)).
  assert (r:map B (w++[d])=d::w).
  { rewrite (map_ext_in _ G); [auto|]. intros i hi. unfold B,extend.
    destruct in_dec;auto. exfalso. apply n. eapply Permutation_in;[apply Permutation_sym;exact p|auto]. }
  assert (id:forall u (f g:dart->dart), map f (map g u)=u ->
      forall i,In i u -> f (g i)=i).
  { intros u f g. induction u as [|x l ih]; [intros h i hi;contradiction|].
    cbn [map]. intros h i [<-|hi];injection h as a1 a2;[exact a1|apply ih;assumption]. }
  exists B. split.
  - intro i. destruct (in_dec dart_eq i (d::w)) as [hi|out].
    + apply (id (d::w) B F);[now rewrite e|auto].
    + unfold F,B,extend. destruct (in_dec dart_eq i (d::w)) eqn:E;[contradiction|now rewrite E].
  - split.
    + intro i. destruct (in_dec dart_eq i (d::w)) as [hi|out].
      * apply (id (w++[d]) F B);[now rewrite r|eapply Permutation_in;eauto].
      * unfold F,B,extend. destruct (in_dec dart_eq i (d::w)) eqn:E;[contradiction|now rewrite E].
    + split.
      * intros a l h. inversion h;subst. exact e.
      * cbn [rev]. apply rotate_one. intros a l h. inversion h;subst.
        unfold path. apply (f_equal (@rev dart)) in r.
        rewrite <- map_rev,rev_app_distr in r. exact r.
Qed.

Fixpoint trip (T:dart->dart) (fuel:nat) (d:dart) : list dart * dart :=
  match fuel with
  | 0 => ([],d)
  | S k => let '(w,r):=trip T k (T d) in (d::w,r)
  end.

Lemma replay_path T a u b : path T a u b ->
    trip T (S (length u)) a=(a::u,b).
Proof.
  revert a. induction u as [|x l ih]; intros a h;unfold path in h.
  - cbn [map app] in h. injection h as e. cbn [trip length]. now rewrite e.
  - cbn [map app] in h. injection h as e r. subst x.
    change ((let '(w,r):=trip T (S (length l)) (T a) in (a::w,r)) = (a::T a::l,b)).
    now rewrite (ih _ r).
Qed.

Definition scan (F B:dart->dart) group n p d :=
  let '(x,q):=sweep F B group (seq 0 n) d p in (x,negb q).

(** No permanent distinction in the dial alone. A step leaving its
    down-set would prohibit a return even if different readings tie. *)
Lemma trip_grows {A} (P:BPre A) (r:dart->A) T
    (g:forall x,bp_le P (r x) (r (T x))) n d :
    bp_le P (r d) (r (snd (trip T n d))).
Proof.
  revert d. induction n as [|n ih]; intro d; [apply bp_le_refl|].
  specialize (ih (T d)). cbn [trip]. destruct (trip T n (T d)).
  eapply bp_le_trans; [apply g|exact ih].
Qed.

Theorem dial_flat {A} (P:BPre A) (r:dart->A) T d u
    (g:forall x,bp_le P (r x) (r (T x))) (loop:path T d u d) :
    bp_le P (r (T d)) (r d).
Proof.
  apply replay_path in loop.
  pose proof (trip_grows P r T g (length u) (T d)) as h.
  change ((let '(w,z):=trip T (length u) (T d) in (d::w,z))=(d::u,d)) in loop.
  destruct (trip T (length u) (T d)) as [v z]. injection loop as _ close.
  now subst z.
Qed.
Print Assumptions dial_flat.

Theorem program K x0 (start:x0<K) T fs (pads:list vertex)
    (rules:levels K T fs) (root:root_links K T fs pads) (extra:padded T pads)
    (ne:fs<>[]) (law:legal K fs)
    (far:forall i y,In (i,y) pads->length fs<i) (nd:NoDup pads) :
  let F:=extend T (cards K fs pads) in
  exists B,(forall d,B (F d)=d) /\ (forall d,F (B d)=d) /\
    forall group n, (forall x:dart, group x<n) -> forall (p:bool) (d:dart) c o,
    In d (universe K (length fs) pads) ->
    (forall z, snd (scan F B group n p z)=p) /\
    (forall A (P:BPre A) (r:dart->A),
      (forall x,bp_le P (r x) (r (fst (scan F B group n p x)))) ->
      bp_le P (r (fst (scan F B group n p d))) (r d)) /\
    let '(seen,finish):=trip (fun x=>fst (scan F B group n p x))
      (2*(K*S (length fs)+length pads)) d in
    finish=d /\ exists q,
      readback p c o (map (sound x0 (length fs)) seen) =
      (c+Z.of_nat K,o+Z.of_nat (answer x0 fs)+q*Z.of_nat K)%Z.
Proof.
  intro F. pose proof (local_circuit K x0 start T fs pads rules root extra) as cy.
  destruct (all_once K x0 fs pads start ne law far nd) as [perm distinct].
  destruct (inverse_turn T _ _ cy distinct) as [B [bf [fb [forward back]]]].
  fold F in bf,fb,forward. exists B. split;[exact bf|]. split;[exact fb|].
  intros group n cap p d c o hd.
  assert (step:forall z,scan F B group n p z=((if p then B else F) z,p)).
  { intro z. unfold scan. rewrite fixed_sweep by auto. now destruct p. }
  split;[intro z;now rewrite step|].
  set (w:=cards K fs pads).
  set (v:=if p then rev w else w).
  assert (inside:In d v).
  { apply (Permutation_in _ perm) in hd. unfold v. destruct p;[apply (proj1 (in_rev _ _))|];exact hd. }
  destruct (@in_split dart d v inside) as [l [r cut]].
  assert (run:cycle (fun x=>fst (scan F B group n p x)) ((d::r)++l)).
  { apply (rotate _ l (d::r)). replace (l++d::r) with v by exact cut. intros a u eq. unfold path.
    rewrite (map_ext _ (if p then B else F)) by (intro z;now rewrite step).
    unfold v in eq. destruct p;[apply back|apply forward];exact eq. }
  specialize (run d (r++l) eq_refl). split.
  - intros A P reading g. exact (dial_flat P reading _ d _ g run).
  - apply replay_path in run.
    pose proof (event_word K x0 start fs pads ne far) as ev. fold w in ev.
    assert (len:2*(K*S (length fs)+length pads)=S (length (r++l))).
    { pose proof (circuit_length K x0 start fs (length pads) ne law) as size.
      pose proof (eq_trans (f_equal (@length event) ev) size) as size2. rewrite map_length in size2.
      apply (f_equal (@length dart)) in cut. unfold v in cut.
      rewrite app_length in cut |- *. cbn [length] in cut. destruct p;rewrite ?rev_length in cut;lia. }
    rewrite len,run. split;[reflexivity|].
    change (d::r++l) with ((d::r)++l).
    rewrite map_app. apply (table_readback K x0 start fs (length pads) p c o);auto.
    rewrite <-map_app. replace (l++d::r) with v by exact cut. unfold v.
    destruct p; [rewrite map_rev; apply f_equal|];exact ev.
Qed.

Print Assumptions local_circuit.
Print Assumptions event_word.
Print Assumptions all_once.
Print Assumptions program.

(** The balanced split used by Tour.flip. A zero-length test is an
    unconditional flip. Only the shape is relevant to the count. *)
Fixpoint shape (d q:nat) : guard :=
  match d with
  | 0 => if q <=? 1 then leaf true else both (leaf true) (leaf true)
  | S k => both (shape k (q/2)) (shape k (q-q/2))
  end.

Lemma exact_cost d q : 2^d<=q<=2*2^d ->
  3*cost (shape d q)+4+14*(2^d)^2=21*2^d*q.
Proof.
  revert q. induction d; intros q range.
  - cbn in range. assert (q=1 \/ q=2) by lia. destruct H; subst; reflexivity.
  - rewrite (Nat.pow_succ_r 2 d) in * by lia.
    pose proof (Nat.div_mod q 2 ltac:(lia)).
    pose proof (Nat.mod_upper_bound q 2 ltac:(lia)).
    specialize (IHd (q/2) ltac:(lia)) as left.
    specialize (IHd (q-q/2) ltac:(lia)) as right.
    change (3*(4+2*(cost (shape d (q/2))+cost (shape d (q-q/2))))+4+
       14*(2*2^d)^2=21*(2*2^d)*q).
    set (a:=q/2) in *. set (b:=q-a) in *.
    assert (sum:q=a+b) by (unfold a,b;lia).
    clear -left right sum. clearbody b. clearbody a.
    remember (cost (shape d a)) as x in *;clear Heqx.
    remember (cost (shape d b)) as y in *;clear Heqy.
    remember (2^d) as m in *;clear Heqm. subst q.
    replace (21*(2*m)*(a+b)) with (2*(21*m*a+21*m*b)) by ring.
    rewrite <-left, <-right. rewrite !Nat.pow_2_r. ring.

Qed.

Theorem quadratic d q : 2^d<=q<=2*2^d -> 3*cost (shape d q)+4 <= 8*q^2.
Proof.
  intro h. pose proof (exact_cost d q h).
  clear h. remember (2^d) as m in *;clear Heqm.
  rewrite !Nat.pow_2_r in *. zify. pose proof (Z.square_nonneg (3*Z.of_nat q - 4*Z.of_nat m)) as pos.
  pose proof (Z.square_nonneg (Z.of_nat q)). lia.
Qed.

Print Assumptions exact_cost.
Print Assumptions quadratic.
