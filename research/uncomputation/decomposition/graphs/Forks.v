(* The actual complete tree at arbitrary height. A child gets the stock
   left over after the parent and the other child have taken their share.
   The other child can be different at every tick. *)
From Coq Require Import List Bool Arith Lia.
Require Import Sink Forest.
Import ListNotations.
Unset Implicit Arguments.

Fixpoint below h : Type :=
  match h with
  | 0 => unit
  | S k => ((below k*bool)*(below k*bool))%type
  end.
Definition tree h := (below h*bool)%type.
Fixpoint pictures h : list (below h) :=
  match h with
  | 0 => [tt]
  | S k => let rows := list_prod (pictures k) [false;true] in list_prod rows rows
  end.
Lemma enumerate h (x:below h) : In x (pictures h).
Proof.
  induction h as [|h ih].
  - destruct x. now left.
  - destruct x as [[a b] [c d]]. cbn [pictures].
    apply in_prod; apply in_prod;auto;destruct b,d;simpl;auto.
Qed.

Fixpoint mass h : below h -> nat :=
  match h with
  | 0 => fun _=>0
  | S k => fun x=>mass k (fst (fst x))+extra (snd (fst x))+
                  (mass k (fst (snd x))+extra (snd (snd x)))
  end.
Definition load h (x:tree h) := mass h (fst x)+extra (snd x).
Definition children h : below h -> Prop :=
  match h with
  | 0 => fun _=>True
  | S k => fun x=>snd (fst x)=true /\ snd (snd x)=true
  end.
Definition ready h s (x:below h) := children h x /\ mass h x < s.

(* A placement or free lift is supported, a wipe costs one. Discarding
   the possibility of an unnecessary paid lift leaves minima unchanged. *)
Fixpoint forest h : nat -> bool -> below h -> below h -> nat -> Prop :=
  match h as j return nat -> bool -> below j -> below j -> nat -> Prop with
  | 0 => fun _ _ _ _ _=>False
  | S k => fun s f x y m =>
      (let stock:=s-(extra f+load k (snd x)) in
       snd x=snd y /\ move (ready k stock) (forest k stock) (fst x) (fst y) m) \/
      (let stock:=s-(extra f+load k (fst x)) in
       fst x=fst y /\ move (ready k stock) (forest k stock) (snd x) (snd y) m)
  end.
Definition go h s := move (ready h s) (forest h s).
Fixpoint bare h : below h :=
  match h with 0=>tt | S k=>let z:=(bare k,false) in (z,z) end.
Fixpoint full h : below h :=
  match h with 0=>tt | S k=>let z:=(full k,true) in (z,z) end.
Definition nodes h:=2^(S h)-1.

Lemma relax h : forall s t, s<=t -> forall f g,extra g<=extra f ->
  forall x y p,forest h s f x y p -> forest h t g x y p.
Proof.
  induction h as [|h ih];intros s t st f g fg x y p e;[contradiction|].
  assert (lift:forall u v, u<=v -> forall x y p, go h u x y p -> go h v x y p).
  { intros u v le a b m a1. destruct a1.
    - constructor. eapply ih;[exact le|apply le_n|eassumption].
    - constructor. unfold ready in *; intuition lia.
    - constructor. unfold ready in *; intuition lia.
    - constructor. }
  destruct e as [[a b]|[a b]]; [left|right];split;auto; (eapply lift;[|exact b];lia).
Qed.
Lemma drop h s f x y p : forest h s f x y p -> forest h s false x y p.
Proof. apply relax;unfold extra;lia. Qed.

Lemma turn h s f x y : forest h s f x y 0 -> forest h s f y x 0.
Proof.
  induction h as [|h ih] in x,y,s,f|-*;[contradiction|].
  intros [[a b]|[a b]]; [left|right];split;auto;rewrite <-a;
    (eapply reverse_move;[apply ih|exact b]).
Qed.

Lemma fits h s x y p : go h s x y p -> load h x<=s -> load h y<=s.
Proof.
  induction h as [|k ih] in s,x,y,p|-*;intro step;destruct step;
    unfold load,ready in *;cbn [fst snd extra] in *;try lia.
  - contradiction.
  - intros cap. change (load k (fst x)+load k (snd x)+extra f<=s) in cap.
    change (load k (fst y)+load k (snd y)+extra f<=s).
    unfold load in *. destruct H as [[e t]|[e t]];rewrite <-e;
      specialize (ih _ _ _ _ t);unfold load in *;lia.
Qed.

Lemma one_less h s f x y p : extra f<=s ->
  (forest h s f x y p <-> forest h (s-extra f) false x y p).
Proof.
  intros le. destruct h;[simpl;tauto|]. cbn [forest extra].
  rewrite !Nat.sub_add_distr, Nat.sub_0_r. tauto.
Qed.

Lemma empty_size h : mass h (bare h)=0.
Proof. induction h;[reflexivity|]. cbn [mass bare fst snd extra]. rewrite IHh;auto. Qed.
Lemma count h : mass h (full h)+1=nodes h.
Proof.
  unfold nodes. induction h;[reflexivity|]. cbn [mass full fst snd extra].
  rewrite Nat.pow_succ_r'. assert (2^S h<>0) by (apply Nat.pow_nonzero;lia). lia.
Qed.
Lemma enough h : children h (full h).
Proof. destruct h;compute;auto. Qed.

Lemma mapped {A B} (e:A->A->nat->Prop) (g:B->B->nat->Prop) (f:A->B)
  (act:forall x y p,e x y p->g (f x) (f y) p)
  x y t m : path e x y t m -> path g (f x) (f y) t m.
Proof. induction 1;[constructor|econstructor;eauto]. Qed.

Lemma fill h : forall s, nodes h<=s ->
  path (go h s) (bare h,false) (full h,true) (nodes h) 0.
Proof.
  induction h as [|k ih];intros s cap.
  - change (path (go 0 s) (tt,false) (tt,true) 1 (0+0)).
    econstructor;[apply place;split;[exact I|exact cap]|constructor].
  - set (a:=(bare k,false)). set (b:=(full k,true)).
    assert (sz:nodes (S k)=nodes k+nodes k+1).
    { rewrite <- !count. cbn [mass full fst snd extra]. lia. }
    assert (la:load k a=0) by (unfold load,a;cbn [fst snd extra];rewrite empty_size;auto).
    assert (lb:load k b=nodes k) by apply count.
    assert (l:path (go (S k) s) ((a,a),false) ((b,a),false) (nodes k) 0).
    { refine (mapped _ _ (fun x=>((x,a),false)) _
         _ _ _ _ (ih (s-(0+load k a)) ltac:(lia))).
      intros x y p e. apply side;left. split;auto. }
    assert (r:path (go (S k) s) ((b,a),false) ((b,b),false) (nodes k) 0).
    { refine (mapped _ _ (fun x=>((b,x),false)) _
         _ _ _ _ (ih (s-(0+load k b)) ltac:(lia))).
      intros x y p e. apply side;right. split;auto. }
    rewrite sz. change (path (go (S k) s) ((a,a),false) ((b,b),true) (nodes k+nodes k+1) ((0+0)+(0+0))).
    eapply join;[eapply join;[exact l|exact r]|].
    econstructor;[apply place|constructor]. split;[apply enough|].
    change (mass (S k) (full (S k))<s). pose proof (count (S k)). lia.
Qed.

Inductive want:=Visit|Clean|Save (copy:bool).
Definition spec h s m (w:want) t :=
  match w with
  | Visit=>visit (bare h) (ready h s) (forest h s) t m
  | Clean=>clean (bare h) (ready h s) (forest h s) t m
  | Save copy=>job (bare h) (ready h s) (forest h s) copy t (S m)
  end.
Definition table h s m (w:want) t :=
  match w with
  | Visit=>outbound (pictures h) (bare h) (ready h s) (forest h s) t m
  | Clean=>both (pictures h) (bare h) (ready h s) (forest h s) true 1 t m
  | Save copy=>both (pictures h) (bare h) (ready h s) (forest h s) false (2+extra copy) t m
  end.
Theorem clocks h s m w t : spec h s m w t <-> table h s m w t.
Proof.
  destruct w;cbn [spec table].
  - apply visit_clock;[apply enumerate|apply drop].
  - apply clean_clock;[apply enumerate|apply drop].
  - apply record_clock;[apply enumerate|apply drop].
Qed.
Theorem free_clocks h s copy t :
    (spec h s 0 (Save copy) t <-> exists d,table h s 0 Visit d /\ 2*d+extra copy<=t) /\
    (spec h s 0 Clean t <->
       exists b i j,ready h s b /\
        page (forest h s false) (pictures h) (bare h) b i 0 /\
        page (forest h s true) (pictures h) (bare h) b j 0 /\ i+1+j<=t).
Proof.
  split;cbn [spec table];[apply free_record|apply free_clean];
    first [apply enumerate|apply drop|apply turn].
Qed.

Lemma spread h s f : mass h (full h)+extra f<=s ->
  path (forest h s f) (bare h) (full h) (mass h (full h)) 0.
Proof.
  destruct h as [|k];intro cap;[constructor|].
  set (a:=(bare k,false)). set (b:=(full k,true)).
  assert (sz:mass (S k) (full (S k))=nodes k+nodes k).
  { cbn [mass full fst snd extra]. rewrite count;auto. }
  assert (la:load k a=0) by (unfold load,a;cbn [fst snd extra];rewrite empty_size;auto).
  assert (lb:load k b=nodes k) by apply count.
  assert (l:path (forest (S k) s f) (a,a) (b,a) (nodes k) 0).
  { refine (mapped _ _ (fun x=>(x,a)) _ _ _ _ _
       (fill k (s-(extra f+load k a)) ltac:(lia))).
    intros x y p e. left;split;auto. }
  assert (r:path (forest (S k) s f) (b,a) (b,b) (nodes k) 0).
  { refine (mapped _ _ (fun x=>(b,x)) _ _ _ _ _
       (fill k (s-(extra f+load k b)) ltac:(lia))).
    intros x y p e. right;split;auto. }
  rewrite sz. exact (join l r).
Qed.

Theorem enough_room h m w : exists t, table h (nodes h) m w t.
Proof.
  set (n:=mass h (full h)).
  assert (r:ready h (nodes h) (full h)) by (split;[apply enough|rewrite <-count;lia]).
  assert (a:page (forest h (nodes h) false) (pictures h) (bare h) (full h) n 0).
  { apply complete;[apply enumerate|apply spread;rewrite <-count;unfold extra;lia]. }
  assert (b:forall f,page (forest h (nodes h) f) (pictures h) (full h) (bare h) n 0).
  { intro f. apply complete;[apply enumerate|]. apply backwards;[apply turn|].
    apply spread. rewrite <-count. destruct f;unfold extra;lia. }
  destruct w.
  - exists (n+1),(full h),n,0. split;[exact r|]. split;[exact a|lia].
  - exists (n+1+n),(full h),n,0,n,0. split;[exact r|]. split;[exact a|]. split;[apply b|lia].
  - exists (n+(2+extra copy)+n),(full h),n,0,n,0. split;[exact r|]. split;[exact a|]. split;[apply b|lia].
Qed.

Print Assumptions clocks.
Print Assumptions free_clocks.
Print Assumptions fits.
Print Assumptions one_less.
Print Assumptions fill.
Print Assumptions enough_room.
