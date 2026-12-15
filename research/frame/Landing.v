(* What one list of prices lets a machine and a watcher lose. *)
From Coq Require Import List Lia Arith Bool.
Require Import Prices.
Import ListNotations.

Section Rows.
Context {X : Type} (eqd : forall x y : X, {x=y}+{x<>y}).
Lemma reversible (f : X -> X) (one : forall x y, f x=f y -> x=y) :
    halves eqd f 0.
Proof.
  intros d nd. rewrite no_loss; auto. simpl; lia.
Qed.
Context {I : Type} (button : I -> X -> X) (price : I -> nat).
Theorem rows (l : list I) :
    Forall (fun i => halves eqd (button i) (price i)) l ->
    forall d, NoDup d -> length d <= 2 ^ (bill price l) * length (last_set eqd d (map button l)).
Proof.
  intro h. induction h as [|f t cap _ ih]; intros d nd; simpl; [lia|].
  specialize (ih (image eqd (button f) d) (NoDup_nodup _ _)).
  rewrite Nat.pow_add_r, <- Nat.mul_assoc.
  eapply Nat.le_trans; [apply cap; auto | apply Nat.mul_le_mono_l; auto].
Qed.
End Rows.

Section Threshold.
Context {X R : Type} (dec : forall P : Prop, {P}+{~P})
    (all : list X) (cover : forall x, In x all)
    (f : X -> X) (leR : R -> R -> Prop) (refl : forall x, leR x x)
    (trans : forall x y z, leR x y -> leR y z -> leR x z)
    (r : X -> R) (upward : forall x, leR (r x) (r (f x))).
Theorem finite_chairs s (e : ~leR (r (f s)) (r s)) :
    exists x y, x<>y /\ f x=f y.
Proof.
  destruct (chairs dec (fun x _ => f x) (fun x => leR (r (f s)) (r x))
    s tt all (fun x _ => cover x) e (refl _)) as [m|[y [a b]]]; [exact m|].
  exfalso. apply b. eapply trans; [exact a | apply upward].
Qed.
Section Window.
Context {C : Type} (show : X -> C) (g : C -> C)
    (agrees : forall x, show (f x) = g (show x))
    (apart : forall u v, g u=g v -> u=v).
Lemma inside x y : f x=f y -> show x=show y.
Proof. intro h. apply apart. rewrite <- !agrees, h. reflexivity. Qed.
Theorem crush s (e : ~leR (r (f s)) (r s)) :
    exists x y, x<>y /\ show x=show y /\ f x=f y.
Proof.
  destruct (finite_chairs s e) as [x [y [n a]]].
  exists x,y. auto using inside.
Qed.
End Window.
End Threshold.
Theorem across : let f := fun _ : bool => true in
    let show := fun x : bool => x in f true = f false /\ show true <> show false.
Proof. split; [reflexivity|discriminate]. Qed.

Definition eight := [0;1;2;3;4;5;6;7].
Definition erase_to (blank : nat) (_ : nat) := blank.
Definition erase := erase_to 0.
Theorem eight_to_one :
    length eight = 8 /\ NoDup eight /\ image Nat.eq_dec erase eight = [0] /\
    (forall d, NoDup d -> incl d eight ->
      length d <= 2^3 * length (image Nat.eq_dec erase d)) /\
    (forall n, n<=2^3*1 -> n<9).
Proof.
  split; [reflexivity|]. split.
  - unfold eight. repeat constructor; simpl; intuition lia.
  - split; [reflexivity|]. split; [|simpl; lia].
    intros [|a d] nd sub; [simpl; lia|].
    pose proof (NoDup_incl_length nd sub) as b. change (length (a::d)<=8) in b.
    assert (nz : 0 < length (image Nat.eq_dec erase (a::d))).
    { pose proof (image_covers Nat.eq_dec erase (a::d) a (or_introl eq_refl)) as h.
      destruct (image Nat.eq_dec erase (a::d)); [contradiction|simpl; lia]. }
    change (length (a::d) <= 8 * length (image Nat.eq_dec erase (a::d))). lia.
Qed.

Definition board := (bool * bool)%type.
Definition look (p : board) := (fst p, xorb (snd p) (fst p)).
Definition wipe (p : board) := (fst p,false).
Definition same : forall x y : board, {x=y}+{x<>y}.
Proof. unfold board. decide equality; apply Bool.bool_dec. Defined.
Lemma undo p : look (look p)=p.
Proof. destruct p as [[] []]; reflexivity. Qed.
Theorem demon : halves same look 0 /\ halves same wipe 1 /\
    (forall p, Stopping.priced wipe p -> 1<=p) /\
    (forall x, look (x,false)=(x,x) /\ wipe (x,x)=(x,false) /\
      wipe (x,false)=wipe (x,true)) /\
    (forall x y, snd (look (x,false))=snd (look (y,false)) -> x=y) /\
    image same look [(false,false);(true,false)] = [(false,false);(true,true)].
Proof.
  split.
  - apply reversible. intros x y e. rewrite <- (undo x), <- (undo y), e; auto.
  - split.
    + apply worst. intros [a b] d nd h.
      change (length d <= length [(a,false);(a,true)]).
      apply NoDup_incl_length; auto. intros [x []] u; specialize (h _ u);
        unfold wipe in h; simpl in *; intuition congruence.
    + split.
      * intros p h. apply (h (false,false) (false,true)); [discriminate|reflexivity].
      * split; [intros []; repeat split; reflexivity|].
        split; [intros [] []; simpl; congruence|reflexivity].
Qed.

Inductive point := U | V | W.
Definition spin x := match x with U => V | V => W | W => U end.
Definition lamp x := match x with W => true | _ => false end.
Theorem ring eqd : U<>V /\ lamp U=lamp V /\ lamp (spin U)<>lamp (spin V) /\
    halves eqd spin 0.
Proof.
  repeat split; try discriminate; auto. apply reversible; intros [] []; congruence || discriminate.
Qed.
Theorem tiny {X B : Type} (q : X -> B) a b
    (all : forall x, x=a \/ x=b) (same_start : q a=q b) :
    forall u v, q u=q v.
Proof. intros u v. destruct (all u), (all v); congruence. Qed.

Section Pictures.
Context {X B A I : Type} (view : X -> B) (q : X -> A).
Theorem reader (default : A)
    (representative : forall b, {x : X | view x=b} + {~exists x, view x=b}) :
    (exists g : B -> A, forall x, g (view x)=q x) <->
    forall x y, view x=view y -> q x=q y.
Proof.
  split.
  - intros [g read] x y same_view. rewrite <- !read, same_view; auto.
  - intro stable. exists (fun b => match representative b with
        | inleft u => q (proj1_sig u) | inright _ => default end).
    intro x. destruct (representative (view x)) as [[y e]|n]; simpl; auto.
    exfalso. apply n. eauto.
Qed.
Definition picture := { b : B | exists x, view x=b }.
Theorem actual (pick : forall b : picture, {x : X | view x=proj1_sig b})
    (stable : forall x y, view x=view y -> q x=q y) :
    exists g : picture -> A, forall b x, proj1_sig b=view x -> g b=q x.
Proof.
  exists (fun b => q (proj1_sig (pick b))). intros b x h.
  apply stable. rewrite <-h. exact (proj2_sig (pick b)).
Qed.
Variable step : X -> I -> X.
Fixpoint album x (l : list I) :=
  view x :: match l with [] => [] | i::t => album (step x i) t end.
Theorem same_album (advance : B -> I -> B)
    (commute : forall x i, view (step x i)=advance (view x) i)
    l x y (e : view x=view y) : album x l = album y l.
Proof.
  revert x y e. induction l; intros x y e; simpl; rewrite e; auto.
  f_equal. apply IHl. rewrite !commute, e; auto.
Qed.
Theorem hidden l x y (e : album x l = album y l) (ne : q x<>q y) :
    ~exists g : list B -> A, forall u, g (album u l)=q u.
Proof. intros [g read]. apply ne. rewrite <- !read, e; auto. Qed.
Theorem tiles (moves : B -> I -> B) l (b : B) (k : A) :
    run (fun p i => (moves (fst p) i, snd p)) (b,k) l=(run moves b l,k).
Proof. revert b. induction l; simpl; auto. Qed.
End Pictures.
Theorem conflict {X T : Type} (possible : X -> T -> Prop) (claim : X -> Prop)
    x y t (a : possible x t) (b : possible y t) (h : claim x) (n : ~claim y)
    (verify : T -> bool)
    (sound : forall u v, verify v=true -> possible u v -> claim u) :
    verify t=false /\ ~ (forall u v, claim u -> possible u v -> verify v=true).
Proof.
  assert (z : verify t<>true) by (intro e; apply n; eauto).
  split; [destruct (verify t); congruence|]. intro all. apply z; eauto.
Qed.
Theorem same_extra {B D : Type} (p : B) (d : D) (read : B*D -> bool) :
    ~ (read (p,d)=true /\ read (p,d)=false).
Proof. intuition congruence. Qed.
Theorem four :
    let code := fun g : bool -> bool => (g false, g true) in
    (forall g h, code g=code h -> forall x, g x=h x) /\
    (forall p, exists g, code g=p) /\
    ~ (exists g : bool -> bool, g true=true /\ g true=false).
Proof.
  simpl. split; [intros g h e []; congruence|].
  split; [intros [a b]; exists (fun x : bool => if x then b else a); auto|].
  intros [g [a b]]; congruence.
Qed.
Theorem flag {X B : Type} (view : X -> B) (read : X -> bool)
    (put : X -> bool -> X) (s : X)
    (written : forall x b, read (put x b)=b)
    (preserve : forall x b, view (put x b)=view x) :
    view (put s true)=view (put s false) /\ read (put s true)<>read (put s false) /\
    ~ exists g, forall x, g (view x)=read x.
Proof.
  rewrite !preserve, !written. split; auto. split; [discriminate|].
  intros [g h]. pose proof (h (put s true)). specialize (h (put s false)).
  rewrite preserve, written in *. congruence.
Qed.
Theorem second_hidden :
    let put := fun (p : bool*(bool*bool)) b => (fst p,(b,b)) in
    (forall p b, fst (put p b)=fst p /\ fst (snd (put p b))=b) /\
    forall p, snd (snd (put p true)) <> snd (snd (put p false)).
Proof. simpl. split; [auto|intros; discriminate]. Qed.

(* E is the set of steps. A view here is the pair of pictures.
   The bounds hold on arbitrary lists, hence on consecutive steps too. *)
Section Clerk.
Context {E B : Type} (see : E -> B) (settles : E -> Prop)
    (dec : forall P : Prop, {P}+{~P}).
Definition may b := exists x, see x=b /\ settles x.
Definition must b := (exists x, see x=b) /\ forall x, see x=b -> settles x.
Definition mixed := exists x, ~settles x /\ may (see x).
Definition meets (p : B -> nat) := forall x, settles x -> 1<=p (see x).
Definition safe (p : B -> nat) := forall x, ~settles x -> p (see x)=0.
Definition high b := if dec (may b) then 1 else 0.
Definition low b := if dec (must b) then 1 else 0.
Theorem floor_high : meets high.
Proof.
  intros x s. unfold high. destruct (dec _); [lia|exfalso; apply n; exists x; auto].
Qed.
Theorem safe_low : safe low.
Proof.
  intros x n. unfold low. destruct (dec _) as [[_ h]|]; auto.
  exfalso. apply n; auto.
Qed.
Theorem over p (h : meets p) x : may (see x) -> 1<=p (see x).
Proof. intros [y [e s]]. rewrite <-e; auto. Qed.
Lemma least_safe_price (no : ~mixed) :
    meets high /\ safe high /\ forall p, meets p -> forall x, high (see x) <= p (see x).
Proof.
  split; [apply floor_high|]. split.
  - intros x h. unfold high. destruct (dec _); auto. exfalso. apply no. exists x; auto.
  - intros p h x. unfold high. destruct (dec _) as [a|]; [apply over; assumption|lia].
Qed.
Theorem exact_price : (exists p, meets p /\ safe p) <-> ~mixed.
Proof.
  split.
  - intros [p [h s]] [x [n a]]. pose proof (over p h x a).
    specialize (s x n); lia.
  - intro no. destruct (least_safe_price no) as [floor [safe_high _]].
    exact (ex_intro _ high (conj floor safe_high)).
Qed.
Theorem same_prices : (forall x, high (see x)=low (see x)) <-> ~mixed.
Proof.
  split.
  - intro h. apply exact_price. exists high. split; [apply floor_high|].
    intros x n. rewrite h. apply safe_low; auto.
  - intros no x. unfold high, low.
    destruct (dec (may (see x))) as [[y [a s]]|n];
      destruct (dec (must (see x))) as [[_ all]|k]; auto.
    + exfalso. apply k. split; [eauto|]. intros z e. destruct (dec (settles z)); auto.
      exfalso. apply no. exists z. split; auto. exists y; intuition congruence.
    + exfalso. apply n. exists x. auto.
Qed.
Definition extra (p : B -> nat) (x : E) := if dec (settles x) then 0 else p (see x).
Definition shadow_count x := if dec (settles x) then 0 else high (see x).
Theorem tight p (h : meets p) l :
    bill shadow_count l <= bill (extra p) l /\
    bill (extra p) l <= bill (fun x => p (see x)) l /\
    bill (extra high) l = bill shadow_count l.
Proof.
  split; [|split; [|reflexivity]]; induction l as [|x l ih]; simpl; auto;
    apply Nat.add_le_mono; auto; unfold extra, shadow_count;
    destruct (dec (settles x)); try lia.
  unfold high. destruct (dec _) as [a|a]; [apply over; auto|lia].
Qed.
End Clerk.

(* A step is the old count and the choice to increment or wait. *)
Module CounterViews.
Definition after (e : nat * bool) := if snd e then S (fst e) else fst e.
Definition rises e := fst e < after e.
Definition pictures (view : nat -> bool) (e : nat * bool) :=
  (view (fst e), view (after e)).
Definition charge (b : bool * bool) := if xorb (fst b) (snd b) then 1 else 0.

Theorem first_cup : mixed (pictures (Nat.leb 1)) rises.
Proof.
  exists (1,false). split; [unfold rises, after; simpl; lia|].
  exists (1,true). split; [reflexivity|unfold rises, after; simpl; lia].
Qed.

Lemma odd_price n inc :
    charge (pictures Nat.odd (n,inc)) = if inc then 1 else 0.
Proof.
  destruct inc; unfold charge, pictures, after; cbn [fst snd].
  - rewrite Nat.odd_succ, <- Nat.negb_odd. destruct (Nat.odd n); reflexivity.
  - destruct (Nat.odd n); reflexivity.
Qed.

Theorem parity_prices :
    meets (pictures Nat.odd) rises charge /\ safe (pictures Nat.odd) rises charge.
Proof.
  split; intros [n []] h; rewrite odd_price; unfold rises, after in h; simpl in *; lia.
Qed.

Theorem no_fixed_price (c : nat) :
    ~ (meets (pictures Nat.odd) rises (fun _ => c) /\
       safe (pictures Nat.odd) rises (fun _ => c)).
Proof.
  intros [hit miss]. specialize (hit (0,true)). specialize (miss (0,false)).
  unfold rises, after in *. simpl in *. lia.
Qed.

Theorem count_hidden (read : bool -> nat) : ~ forall n, read (Nat.odd n) = n.
Proof. intro h. specialize (h 0) as zero. specialize (h 2) as two.
  change (read false = 0) in zero. change (read false = 2) in two. congruence. Qed.
End CounterViews.
