(* The size of the whole state space is unrestricted.  Pass classical
   decisions explicitly, including those used to form a price function. *)
From Coq Require Import List Lia Arith Bool.
Require Stopping.
Import ListNotations.

Section Prices.
Context (dec : forall P : Prop, {P}+{~P}).
Lemma cases (P : Prop) : P \/ ~ P.
Proof. destruct (dec P); auto. Qed.

Context {X I : Type} (step : X -> I -> X).
Definition meet i := exists x y, x<>y /\ step x i = step y i.
Definition charges (event : I -> Prop) (price : I -> nat) :=
  forall i, event i -> 1 <= price i.
Definition least (event : I -> Prop) (i : I) := if dec (event i) then 1 else 0.
Theorem minimum event c : charges event c <-> forall i, least event i <= c i.
Proof.
  unfold least, charges. split; intros h i; specialize (h i);
    destruct (dec (event i)); intuition lia.
Qed.
Theorem unique event c : charges event c ->
    (forall b, charges event b -> forall i, c i <= b i) ->
    forall i, c i = least event i.
Proof.
  intros h low i. apply Nat.le_antisymm.
  - apply low. apply minimum. auto.
  - apply minimum; exact h.
Qed.
Theorem forced event i :
    (forall c, charges event c -> 1 <= c i) <-> event i.
Proof.
  split; [intro h|intros e c h; auto].
  specialize (h (least event) (proj2 (minimum _ _) (fun _ => Nat.le_refl _))).
  unfold least in h. destruct (dec (event i)); auto; lia.
Qed.
Theorem merged i :
    (forall c, charges meet c -> 1 <= c i) <-> meet i.
Proof. apply forced. Qed.

Section Records.
Context {R : Type} (leR : R -> R -> Prop)
    (refl : forall x, leR x x)
    (trans : forall x y z, leR x y -> leR y z -> leR x z)
    (r : X -> R).
Definition up a x := leR a (r x).
Definition rise x i := ~ leR (r (step x i)) (r x).
Definition raises i := exists x, rise x i.
Definition stays := forall x i, leR (r x) (r (step x i)).
Lemma kept : stays -> forall a x i, up a x -> up a (step x i).
Proof. unfold up, stays. eauto. Qed.
Theorem cups x i : rise x i <-> exists a, ~ up a x /\ up a (step x i).
Proof.
  unfold up, rise. split.
  - intro h. exists (r (step x i)); auto.
  - intros [a [h u]] back. apply h; eauto.
Qed.
Theorem each c : charges raises c <->
    forall a x i, ~ up a x -> up a (step x i) -> 1 <= c i.
Proof.
  split.
  - intros h a x i before after. apply h. exists x. apply cups; eauto.
  - intros h i [x s]. apply cups in s. destruct s as [a [b e]]. eauto.
Qed.
Theorem free c : stays -> charges raises c ->
    forall x i, c i=0 -> leR (r x) (r (step x i)) /\ leR (r (step x i)) (r x).
Proof.
  intros k h x i z. split; auto.
  destruct (dec (leR (r (step x i)) (r x))); auto.
  pose proof (h i (ex_intro _ x n)). lia.
Qed.
Fixpoint bill (c : I -> nat) (l : list I) :=
  match l with [] => 0 | i::t => c i + bill c t end.
Fixpoint count x (l : list I) :=
  match l with [] => 0 | i::t =>
    (if dec (rise x i) then 1 else 0) + count (step x i) t end.
Fixpoint run x (l : list I) :=
  match l with [] => x | i::t => run (step x i) t end.
Theorem counted c : charges raises c -> forall l x, count x l <= bill c l.
Proof.
  intros h l. induction l as [|i l ih]; intros x; simpl; auto.
  apply Nat.add_le_mono; auto. destruct (dec (rise x i)); [apply h; exists x; auto|lia].
Qed.
Lemma no_rise l x : count x l = 0 -> leR (r (run x l)) (r x).
Proof.
  revert x. induction l as [|i l ih]; intros x; simpl; auto.
  destruct (dec (rise x i)); [lia|]. intro z.
  destruct (dec (leR (r (step x i)) (r x))); [eauto|contradiction].
Qed.
Theorem changed c : charges raises c -> forall l x a,
    ~ up a x -> up a (run x l) -> 1 <= bill c l.
Proof.
  intros h l x a b e. pose proof (counted c h l x).
  destruct (Nat.eq_dec (count x l) 0); [|lia].
  exfalso. apply b. unfold up in *. eapply trans; [exact e | apply no_rise; auto].
Qed.
End Records.

Theorem chairs (Y : X -> Prop) x i (all : list X)
    (cover : forall y, Y y -> In y all) (no : ~ Y x) (yes : Y (step x i)) :
    meet i \/ exists y, Y y /\ ~ Y (step y i).
Proof.
  destruct (dec (exists y, Y y /\ ~ Y (step y i))) as [e|n]; auto.
  assert (k : forall y, Y y -> Y (step y i)).
  { intros y h. destruct (dec (Y (step y i))); [auto|exfalso; apply n; eauto]. }
  destruct (@Stopping.chair_price cases X (fun y => step y i) all Y x cover no yes k)
    as [[a [b [_ [_ p]]]] _]. left. exists a,b. exact p.
Qed.
Theorem direction {R : Type} (leR : R -> R -> Prop)
    (refl : forall x, leR x x)
    (trans : forall x y z, leR x y -> leR y z -> leR x z)
    (r : X -> R) (c : I -> nat)
    (finite : forall a, exists l, forall x, up leR r a x -> In x l) :
    stays leR r -> charges meet c -> charges (raises leR r) c.
Proof.
  intros k h i [x e]. apply h. set (a := r (step x i)).
  destruct (finite a) as [l cover].
  destruct (chairs _ x i l cover e (refl a)) as [yes|[y [u n]]]; auto.
  exfalso. apply n. unfold up in *. eapply trans; [exact u|apply k].
Qed.
Theorem any_question c :
    (forall (q : X -> Prop) x i, ~q x -> q (step x i) -> 1 <= c i) <->
    forall x i, step x i <> x -> 1 <= c i.
Proof.
  split.
  - intros h x i ne. apply (h (fun y => step x i=y) x); auto.
  - intros h q x i n p. apply h with x. congruence.
Qed.
Definition ble (a b : bool) := a=true -> b=true.
Theorem fixed (r : X -> bool) c : stays ble r -> charges (raises ble r) c ->
    forall x i, c i=0 -> r (step x i)=r x.
Proof.
  intros k h x i z. specialize (k x i).
  destruct (dec (rise ble r x i)) as [p|p].
  - specialize (h i (ex_intro _ x p)); lia.
  - unfold rise, ble in *. destruct (r x), (r (step x i)); intuition discriminate.
Qed.
Theorem once (r : X -> bool) : stays ble r -> forall l x,
    count ble r x l + (if r x then 1 else 0) <= 1.
Proof.
  intro k. induction l as [|i l ih]; intro x; simpl.
  - destruct (r x); lia.
  - specialize (ih (step x i)). specialize (k x i).
    destruct (dec (rise ble r x i)) as [h|h]; unfold rise, ble in *;
      destruct (r x), (r (step x i)); intuition (try discriminate; try lia).
Qed.

(* A landing from x itself also counts. *)
Section Lift.
Context (target : X) (s : X) (button : I) (lands : step s button = target).
Definition lift (p : X*bool) i :=
  let y := step (fst p) i in (y, if dec (y=target) then true else snd p).
Fixpoint follow p (l : list I) :=
  match l with [] => p | i::t => follow (lift p i) t end.
Theorem shadow p l : fst (follow p l) = run (fst p) l.
Proof. revert p. induction l; intros p; simpl; auto. Qed.
Theorem coin :
    (forall p i, ble (snd p) (snd (lift p i))) /\
    (forall p i, ~ ble (snd (lift p i)) (snd p) -> 1 <= (fun _ : I => 1) i) /\
    follow (s,false) [button] = (target,true) /\
    ~ (exists g : X -> bool, forall x l,
       g (fst (follow (x,false) l)) = snd (follow (x,false) l)).
Proof.
  assert (u : follow (s,false) [button] = (target,true)).
  { simpl. unfold lift. simpl. rewrite lands. destruct (dec (target=target)); congruence. }
  repeat split; auto.
  - intros p i. unfold lift, ble. simpl. destruct (dec _); auto.
  - intros [g h]. pose proof (h target []) as a. specialize (h s [button]).
    rewrite u in h. simpl in *. congruence.
Qed.
End Lift.
End Prices.

Inductive card := T0 | T1 | T2.
Definition next t := match t with T1 => T2 | _ => T1 end.
Theorem cards : T0 <> T1 /\ next T0 = T1 /\ next T1 <> T1 /\
    T0 <> T2 /\ next T0 = next T2 /\ ~ Stopping.priced next 0.
Proof. repeat split; try discriminate. intro h. specialize (h T0 T2 ltac:(discriminate) eq_refl). lia. Qed.
Theorem stamp : (forall b : bool, (fun _ : bool => true) b = true) /\
    (forall p : nat, Stopping.priced (fun _ : bool => true) p <-> 1 <= p) /\
    (1 + 1 = 2).
Proof.
  split; auto. split; auto. intro p. split.
  - intros h. apply (h true false); discriminate || reflexivity.
  - intros h x y _ _. exact h.
Qed.
Theorem strip : Stopping.priced S 0 /\ (forall n, n>=1 -> S n>=1) /\
    S 0 >= 1 /\ (forall l : list nat, exists n, n>=1 /\ ~ In n l).
Proof.
  repeat split; try lia.
  - unfold Stopping.priced. intros. lia.
  - intro l. exists (S (list_max l)). split; [lia|].
    intro h.
    assert (bound : forall k m, In k m -> k <= list_max m).
    { intros k m. induction m; simpl; [tauto|]. intuition lia. }
    specialize (bound _ l h). lia.
Qed.

Section Two.
Variable classic_dec : forall P : Prop, {P}+{~P}.
Context {X I R : Type} (f : X -> I -> X) (leR : R -> R -> Prop)
  (refl : forall x, leR x x) (r : X -> R)
  (g : stays f leR r).
Lemma must_leave x l : ~leR (r (run f x l)) (r x) ->
    exists i, In i l /\ f x i <> x.
Proof.
  induction l as [|i l ih]; simpl; [tauto || firstorder|].
  intro h. destruct (classic_dec (f x i = x)) as [e|e].
  - rewrite e in h. destruct (ih h) as [j [a b]]. exists j; auto.
  - exists i; auto.
Qed.
Theorem smallest s t (all : forall x, x=s \/ x=t) l
    (e : ~ leR (r (run f s l)) (r s)) :
    s<>t /\ leR (r s) (r t) /\ ~leR (r t) (r s) /\
    exists i, In i l /\ f s i=t /\ f t i=t.
Proof.
  destruct (must_leave s l e) as [i [a b]].
  destruct (all (run f s l)) as [endp|endp]; rewrite endp in e; [tauto || firstorder|].
  destruct (all (f s i)) as [u|u]; [contradiction|].
  pose proof (g s i) as h. rewrite u in h.
  repeat split; auto; try congruence.
  exists i. repeat split; auto. destruct (all (f t i)) as [v|v]; auto.
  pose proof (g t i) as j. rewrite v in j; contradiction.
Qed.
End Two.

From Kernel Require PermanentRecordPricing.
Section Piles.
Context {X : Type} (eqd : forall x y : X, {x=y}+{x<>y}) (f : X -> X).
Definition at_y y x := if eqd (f x) y then true else false.
Definition pile y d := filter (at_y y) d.
Definition covers (d ys : list X) := forall x, In x d -> In (f x) ys.
Lemma spread d ys k : covers d ys ->
    (forall y, In y ys -> length (pile y d) <= k) ->
    length d <= k * length ys.
Proof.
  revert d. induction ys as [|y ys ih]; intros d h b.
  - destruct d as [|x d]; [simpl; lia|]. specialize (h x (or_introl eq_refl)); contradiction.
  - set (other := filter (fun x => negb (at_y y x)) d).
    assert (c : covers other ys).
    { intros x a. apply filter_In in a as [a z]. destruct (h x a) as [e|e]; auto.
      unfold at_y in z. destruct (eqd (f x) y); simpl in z; congruence. }
    assert (small : forall z, In z ys -> length (pile z other) <= k).
    { intros z a. specialize (b z (or_intror a)). unfold pile, other in *.
      eapply Nat.le_trans; [|exact b].
      clear. induction d; simpl; auto. destruct (at_y y a); simpl; destruct (at_y z a); simpl; lia. }
    specialize (ih other c small). specialize (b y (or_introl eq_refl)).
    assert (parts : length d = length (pile y d) + length other).
    { unfold other, pile. clear. induction d; simpl; auto.
      destruct (at_y y a); simpl; lia. }
    simpl. lia.
Qed.
Definition image d := nodup eqd (map f d).
Lemma image_covers d : covers d (image d).
Proof. intros x a. apply nodup_In. apply in_map; auto. Qed.
Definition halves p := forall d, NoDup d -> length d <= 2^p * length (image d).
Theorem worst p : halves p <->
  forall y d, NoDup d -> (forall x, In x d -> f x=y) -> length d <= 2^p.
Proof.
  split.
  - intros h y d nd same. specialize (h d nd).
    assert (one : length (image d) <= length [y]).
    { apply NoDup_incl_length; [apply NoDup_nodup|].
      intros z a. apply nodup_In in a. apply in_map_iff in a as [x [<- e]].
      simpl. left; symmetry; auto. }
    simpl in one; nia.
  - intros h d nd. apply spread; [apply image_covers|].
    intros y a. apply (h y); [apply NoDup_filter; auto|].
    intros x u. apply filter_In in u as [_ u]. unfold at_y in u.
    destruct (eqd (f x) y); congruence.
Qed.
Theorem two_three p (h : halves p) :
    Stopping.priced f p /\
    (forall x y z, x<>y -> x<>z -> y<>z -> f x=f y -> f y=f z -> 2<=p).
Proof.
  pose proof (proj1 (worst p) h) as by_pile; clear h; rename by_pile into h. split.
  - intros x y ne e. specialize (h (f y) [x;y]).
    assert (2<=2^p). { apply h; [repeat constructor; simpl; intuition congruence|].
      simpl. intuition congruence. }
    destruct p; simpl in *; lia.
  - intros x y z a b c e d. specialize (h (f z) [x;y;z]).
    assert (3<=2^p). { apply h; [repeat constructor; simpl; intuition congruence|].
      simpl. intuition congruence. }
    destruct p as [|[|p]]; simpl in *; lia.
Qed.

Lemma biggest (w : X -> nat) (ys : list X) : ys<>[] ->
    exists y, In y ys /\ forall z, In z ys -> w z <= w y.
Proof.
  induction ys as [|a ys ih]; [tauto|]. intros _.
  destruct ys as [|b ys].
  - exists a. simpl. intuition subst; auto.
  - destruct (ih ltac:(discriminate)) as [y [u high]].
    destruct (le_dec (w a) (w y)).
    + exists y; split; [right; auto|]. intros z [<-|k]; auto.
    + exists a; split; [left; auto|]. intros z [<-|k]; [auto|].
      specialize (high z k); lia.
Qed.
Theorem squeeze p (h : halves p) ys extra
    (yd : NoDup ys) (fd : NoDup extra) (apart : forall y, In y ys -> ~In y extra)
    (more : extra<>[]) (land : covers (ys++extra) ys) :
    let d := ys++extra in
    1 <= length ys /\ 1 <= p /\
    length ys + length extra <= 2^p * length ys /\
    exists y, In y ys /\ length ys + length extra <= length (pile y d) * length ys.
Proof.
  intro d.
  assert (nd : NoDup d) by (apply PermanentRecordPricing.nodup_app_disjoint; auto).
  assert (m : 1<=length ys).
  { destruct extra as [|x t]; [tauto|].
    specialize (land x (in_or_app ys (x::t) x (or_intror (or_introl eq_refl)))).
    destruct ys; [contradiction|simpl; lia]. }
  assert (k : 0 < length extra) by (destruct extra; [tauto|simpl; lia]).
  assert (sz : length d = length ys + length extra) by apply app_length.
  assert (cap : length (image d) <= length ys).
  { apply NoDup_incl_length; [apply NoDup_nodup|].
    intros y a. apply nodup_In in a. apply in_map_iff in a as [x [<- u]]; auto. }
  specialize (h d nd).
  assert (pay : 1 <= p) by (destruct p; [simpl in h|]; lia).
  repeat split; try nia.
  destruct (biggest (fun y => length (pile y d)) ys
      ltac:(intro e; rewrite e in m; simpl in m; lia)) as [y [a b]].
  exists y. split; auto. rewrite <-sz. apply spread; auto.
Qed.
Lemma at_most d : length (image d) <= length d.
Proof.
  rewrite <- (map_length f d).
  apply NoDup_incl_length; [apply NoDup_nodup|].
  intros y e. apply nodup_In in e; auto.
Qed.
Lemma no_loss d : NoDup d ->
    (forall a b, In a d -> In b d -> f a=f b -> a=b) ->
    length (image d) = length d.
Proof.
  intros nd inj. unfold image. rewrite nodup_fixed_point; [apply map_length|].
  induction nd as [|x d n nd ih]; simpl; constructor.
  - intro h. apply in_map_iff in h as [y [e u]].
    apply n. rewrite (inj x y (or_introl eq_refl) (or_intror u) (eq_sym e)); auto.
  - apply ih. intros. apply inj; auto; right; auto.
Qed.
End Piles.

Section Run.
Context {X : Type} (eqd : forall x y : X, {x=y}+{x<>y}).
Fixpoint last_set (d : list X) (l : list (X -> X)) :=
  match l with [] => d | f::t => last_set (image eqd f d) t end.
Fixpoint losses (d : list X) (l : list (X -> X)) :=
  match l with [] => 0 | f::t =>
    (length d - length (image eqd f d)) + losses (image eqd f d) t end.
Fixpoint collision (d : list X) (l : list (X -> X)) : Prop :=
  match l with [] => False | f::t =>
    (exists a b, In a d /\ In b d /\ a<>b /\ f a=f b) \/
    collision (image eqd f d) t end.
Theorem telescope l d : length d = losses d l + length (last_set d l).
Proof.
  revert d. induction l; intro d; simpl; auto.
  specialize (IHl (image eqd a d)). pose proof (at_most eqd a d). lia.
Qed.
Theorem drop (em : forall P : Prop, P \/ ~P) l d : NoDup d ->
    length (last_set d l) < length d -> collision d l.
Proof.
  revert d. induction l as [|f l ih]; intros d nd lt; simpl in *; [lia|].
  destruct (em (exists a b, In a d /\ In b d /\ a<>b /\ f a=f b)) as [h|h]; auto.
  right. apply ih; [apply NoDup_nodup|]. rewrite no_loss; auto.
  intros a b u v e. destruct (eqd a b); [auto|exfalso; apply h; exists a,b; auto].
Qed.
End Run.

Theorem old_yes :
    let step (b event : bool) := orb b event in
    step true false = step true true /\
    ~ (exists read : bool -> bool, forall event, read (step true event) = event) /\
    forall event, step false event = event.
Proof.
  simpl. split; auto. split; auto. intros [read h].
  specialize (h true) as t. specialize (h false); congruence.
Qed.
Theorem every_height : (forall n, n <= S n /\ ~ S n <= n) /\
    forall a (l : list nat), exists n, a<=n /\ ~In n l.
Proof.
  split; [lia|]. intros a l. exists (a + S (list_max l)). split; [lia|].
  assert (b : forall k m, In k m -> k<=list_max m).
  { intros k m. induction m; simpl; [tauto|]. intuition lia. }
  intro h. specialize (b _ l h). lia.
Qed.
Theorem threshold_row k x y (bound : x <= k) :
    x<=y <-> forall j, 1<=j<=k -> j<=x -> j<=y.
Proof.
  split; [intros; lia|]. intro h. destruct x; [lia|].
  apply h; lia.
Qed.
Theorem three (q : nat -> bool) :
    q 0 = q 1 \/ q 0 = q 2 \/ q 1 = q 2.
Proof. destruct (q 0), (q 1), (q 2); auto. Qed.
Theorem one_place (dec : forall P : Prop, {P}+{~P}) b :
    lift dec (fun _ _ : unit => tt) tt (tt,b) tt = (tt,true).
Proof. unfold lift. destruct (dec (tt=tt)); congruence. Qed.

From Kernel Require Import AxCore AxThiele.
From Minimal Require Import HeatOrRoom.

Theorem working_witness {X : Type} (f : X -> option X) (starts : X -> Prop) c :
    ax_distinction (Stopping.box f c) starts ->
    exists s n, starts s /\ Stopping.stopped f s = false /\
      Stopping.stopped f (iterF (Stopping.tick f) n s) = true.
Proof.
  intros [s [tr [u h]]]. exists s, (length tr). split; [exact u|].
  assert (e : tr = repeat tt (length tr)).
  { clear h. change (@eq (list unit) tr (repeat tt (@length unit tr))). induction tr as [|[] t ih]; simpl; congruence. }
  rewrite e, Stopping.follow in h. apply two_not_le in h. tauto.
Qed.

Theorem two_boxes (classic_dec : forall P : Prop, {P}+{~P})
    {X I R : Type} (f : X -> I -> X) (p : I -> nat)
    (ord : BPre R) (r : X -> R) (s t : X) (all : forall x, x=s \/ x=t)
    (starts : X -> Prop) (begin : starts s)
    (machine := mk_axsys R ord X I f p r)
    (paid : ax_a2 (X := machine)) (g : ax_grows (X := machine))
    (l : list I) (e : ~ bp_le ord (r (ax_run (X := machine) l s)) (r s)) :
    s<>t /\ bp_le ord (r s) (r t) /\ ~bp_le ord (r t) (r s) /\
    exists i, In i l /\ f s i=t /\ f t i=t /\ p i >= 1.
Proof.
  assert (same : forall tr x, ax_run (X := machine) tr x = run f x tr).
  { induction tr; intros; simpl; auto. }
  rewrite same in e.
  destruct (smallest classic_dec f (bp_le ord) (bp_le_refl ord) r g s t all l e)
    as [ne [up [down [i [a [b d]]]]]].
  repeat split; auto. exists i. repeat split; auto.
  apply (paid s i). change (~ bp_le ord (r (f s i)) (r s)). rewrite b; auto.
Qed.

Theorem no_toggle (classic_dec : forall P : Prop, {P}+{~P})
    {R : Type} (p : unit -> nat) (ord : BPre R) (r : bool -> R) starts :
    ~ ax_thiele (mk_axsys R ord bool unit (fun b _ => negb b) p r) starts.
Proof.
  intros [paid [g [s [l [a h]]]]].
  assert (all : forall b, b=s \/ b=negb s) by (destruct s; intros []; auto).
  destruct (two_boxes classic_dec (fun b _ => negb b) p ord r s (negb s)
    all starts a paid g l h) as [_ [_ [_ [i [_ [_ [e _]]]]]]].
  destruct s; discriminate.
Qed.
