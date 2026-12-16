(* A finite expression for the least deadline and the least room.
   The reference here keeps all candidate costs. Equal or dominated
   pairs can be dropped when evaluating the minimum. *)
From Coq Require Import List Bool Arith Lia.
Require Import Sink Forest Forks.
Import ListNotations.
Set Implicit Arguments.

Definition cost := (nat*nat)%type.
Definition fits_budget (l:list cost) t m :=
  exists i p,In (i,p) l /\ i<=t /\ p<=m.
Definition combine k (l r:list cost) :=
  map (fun xy=>(fst (fst xy)+k+fst (snd xy),snd (fst xy)+snd (snd xy)))
      (list_prod l r).

Lemma combines k l r t m :
  fits_budget (combine k l r) t m <->
  exists i p j q,fits_budget l i p /\ fits_budget r j q /\ i+k+j<=t /\ p+q<=m.
Proof.
  split.
  - intros (i&p&h&a&b). apply in_map_iff in h as [[[x u] [y v]] [e h]].
    cbn in e. inversion e;subst. apply in_prod_iff in h as [g h].
    exists x,u,y,v. split;[exists x,u;auto|]. split;[exists y,v;auto|auto].
  - intros (i&p&j&q&(x&u&g&l1&l2)&(y&v&h&r1&r2)&a&b).
    exists (x+k+y),(u+v). split;[|lia].
    apply in_map_iff. exists ((x,u),(y,v)). split;[auto|apply in_prod;auto].
Qed.

Lemma either l r t m : fits_budget (l++r) t m <-> fits_budget l t m \/ fits_budget r t m.
Proof.
  split.
  - intros (i&p&h&a&b). apply in_app_iff in h as [g|g];[left|right];exists i,p;auto.
  - intros [(i&p&h&a&b)|(i&p&h&a&b)];exists i,p;rewrite in_app_iff;auto.
Qed.

Section Evaluate.
Context {A:Type} (edge:A->A->nat->Prop) (base:A->A->list cost).
Hypothesis direct_ok:forall x y t m,fits_budget (base x y) t m <-> page edge [] x y t m.
Fixpoint prices pivots x y :=
  match pivots with
  | []=>base x y
  | z::r=>prices r x y ++ combine 0 (prices r x z) (prices r z y)
  end.
Lemma evaluated r x y t m :
  fits_budget (prices r x y) t m <-> page edge r x y t m.
Proof.
  induction r as [|z r ih] in x,y,t,m|-*;[apply direct_ok|].
  cbn [prices page]. rewrite either,combines,ih. apply or_iff_compat_l.
  split;intros (i&p&j&q&a&b&l&u);exists i,p,j,q;
    (split;[apply ih;auto|split;[apply ih;auto|lia]]).
Qed.
End Evaluate.

Definition decide (P:Prop) := {P}+{~P}.
Definition conj_dec P Q (a:decide P) (b:decide Q) : decide (P /\ Q).
Proof. destruct a,b; [left|right|right|right];tauto. Defined.
Definition disj_dec P Q (a:decide P) (b:decide Q) : decide (P \/ Q).
Proof. destruct a,b; [left|left|left|right];tauto. Defined.
Fixpoint eq_board h : forall x y:below h,{x=y}+{x<>y}.
Proof.
  destruct h.
  - decide equality.
  - change (forall x y:((below h * bool)*(below h * bool))%type,{x=y}+{x<>y}).
    decide equality;decide equality;auto using bool_dec.
Defined.
Definition ok h s (x:below h) : decide (ready h s x).
Proof.
  unfold ready. apply conj_dec;[|apply lt_dec].
  destruct h;cbn [children];[left;auto|apply conj_dec;apply bool_dec].
Defined.

(* Equality and the two prices suffice. *)
Definition move_dec h s (e:forall f x y p,decide (forest h s f x y p))
    (x y:tree h) p : decide (go h s x y p).
Proof.
  destruct x as [x a],y as [y b].
  destruct a,b.
  - destruct (e true x y p); [left;now constructor|right;intro v;inversion v;subst;contradiction].
  - destruct (eq_board h x y) as [->|ne];[|right;intro v;inversion v;congruence].
    destruct (Nat.eq_dec p 1) as [->|ne];[left;apply wipe|].
    destruct (Nat.eq_dec p 0) as [->|ne0];[|right;intro v;inversion v;congruence].
    destruct (ok h s y);[left;now apply lift|right;intro v;inversion v;subst;contradiction].
  - destruct (eq_board h x y) as [->|ne];[|right;intro v;inversion v;congruence].
    destruct (Nat.eq_dec p 0) as [->|ne0];[|right;intro v;inversion v;congruence].
    destruct (ok h s y);[left;now apply place|right;intro v;inversion v;subst;contradiction].
  - destruct (e false x y p); [left;now constructor|right;intro v;inversion v;subst;contradiction].
Defined.

Definition eq_tree h : forall x y:tree h,{x=y}+{x<>y}.
Proof. unfold tree;decide equality;[apply bool_dec|apply eq_board]. Defined.
Fixpoint edge_dec h : forall s f x y p,decide (forest h s f x y p).
Proof.
  destruct h;intros s f x y p;[right;exact (fun p=>p)|].
  cbn [forest]. apply disj_dec;apply conj_dec;[apply eq_tree| |apply eq_tree| ];
    apply move_dec;apply edge_dec.
Defined.
Lemma binary h s f x y p : forest h s f x y p -> p=0 \/ p=1.
Proof.
  induction h as [|k ih] in s,f,x,y,p|-*;[intro e;destruct e|].
  intros [[e u]|[e u]];inversion u;subst;auto;eapply ih;eauto.
Qed.

Definition cell h s f (x y:below h) : list cost :=
  (if eq_board h x y then [(0,0)] else []) ++
  (if edge_dec h s f x y 0 then [(1,0)] else []) ++
  (if edge_dec h s f x y 1 then [(1,1)] else []).
Lemma entry h s f x y t m :
   fits_budget (cell h s f x y) t m <-> page (forest h s f) [] x y t m.
Proof.
  unfold cell. cbn [page]. split.
  - intros (i&p&h1&a&b). rewrite !in_app_iff in h1.
    destruct h1 as [e|[e|e]].
    + destruct eq_board;auto;contradiction.
    + destruct edge_dec;[|contradiction]. destruct e as [e|[]]. inversion e;subst.
      right. split;auto. exists 0;auto.
    + destruct edge_dec;[|contradiction]. destruct e as [e|[]]. inversion e;subst.
      right. split;auto. exists 1;auto.
  - intros [e|[l [p [a u]]]].
    + exists 0,0. rewrite in_app_iff. split;[left;destruct eq_board;[now left|contradiction]|lia].
    + exists 1,p. rewrite !in_app_iff. split;[right|lia].
      destruct (binary h s f x y p u) as [-> | ->];[left|right];destruct edge_dec;[now left|contradiction|now left|contradiction].
Qed.

Definition tickets h s (w:want) : list cost :=
  let D f:=prices (cell h s f) (pictures h) in
  flat_map (fun b=> if ok h s b then
     let start:=D false (bare h) b in
     match w with
     | Visit=>combine 1 start [(0,0)]
     | Clean=>combine 1 start (D true b (bare h))
     | Save copy=>combine (2+extra copy) start (D false b (bare h))
     end
     else []) (pictures h).

Lemma gather h s (cards:below h->list cost) t m :
  fits_budget (flat_map (fun b=>if ok h s b then cards b else []) (pictures h)) t m <->
    exists b,ready h s b /\ fits_budget (cards b) t m.
Proof.
  split.
  - intros (i&p&pos&a&b). apply in_flat_map in pos as (z&ins&pos).
    destruct (ok h s z);[exists z;split;auto;exists i,p;auto|contradiction].
  - intros (z&r&i&p&pos&a&b). exists i,p. split;[|lia].
    apply in_flat_map. exists z. split;[apply enumerate|]. destruct (ok h s z);auto;contradiction.
Qed.
Lemma read_page h s f x y t m :
    fits_budget (prices (cell h s f) (pictures h) x y) t m <->
    page (forest h s f) (pictures h) x y t m.
Proof. apply evaluated. apply entry. Qed.

Theorem prices_exact h s w t m :
  fits_budget (tickets h s w) t m <-> spec h s m w t.
Proof.
  rewrite clocks. unfold tickets. rewrite gather.
  destruct w;cbn [table];unfold outbound,both.
  - split.
    + intros (z&r&g). apply combines in g as (i&p&j&q&a&b&l&u).
      exists z,i,p. split;auto. split;[now apply read_page|lia].
    + intros (z&i&p&r&a&l&u). exists z. split;auto. apply combines.
      exists i,p,0,0. split;[now apply read_page|].
      split;[exists 0,0;simpl;auto|lia].
  - split.
    + intros (z&r&g). apply combines in g as (i&p&j&q&a&b&l&u).
      exists z,i,p,j,q. rewrite <- !read_page;auto.
    + intros (z&i&p&j&q&r&a&b&l&u). exists z. split;auto. apply combines.
      exists i,p,j,q. rewrite !read_page;auto.
  - split.
    + intros (z&r&g). apply combines in g as (i&p&j&q&a&b&l&u).
      exists z,i,p,j,q. rewrite <- !read_page;auto.
    + intros (z&i&p&j&q&r&a&b&l&u). exists z. split;auto. apply combines.
      exists i,p,j,q. rewrite !read_page;auto.
Qed.

Fixpoint best (m:nat) (l:list cost) : option nat :=
  match l with
  | []=>None
  | (i,p)::r=>let old:=best m r in
    if le_dec p m then Some (match old with Some j=>Nat.min i j | None=>i end)
    else old
  end.
Definition before (c:option nat) t := match c with None=>False|Some i=>i<=t end.
Lemma best_correct m l t : before (best m l) t <-> fits_budget l t m.
Proof.
  induction l as [|[i p] r ih];[split;[contradiction|intros (?&?&h&_);contradiction]|].
  assert (e:fits_budget ((i,p)::r) t m <-> (i<=t /\ p<=m) \/ fits_budget r t m).
  { split.
    - intros (j&q&[e|h]&l&u);[inversion e;subst;auto|right;exists j,q;auto].
    - intros [[l u]|(j&q&h&l&u)];[exists i,p|exists j,q];simpl;auto. }
  rewrite e,<-ih. cbn [best]. destruct (best m r),le_dec;unfold before;intuition lia.
Qed.

Definition clock h s m w:=best m (tickets h s w).
Theorem minimum h s m w : match clock h s m w with
  | None=>forall t,~spec h s m w t
  | Some i=>spec h s m w i /\ forall t,spec h s m w t->i<=t end.
Proof.
  assert (e:forall t,before (clock h s m w) t <-> spec h s m w t).
  { intro t. unfold clock. rewrite best_correct. apply prices_exact. }
  destruct (clock h s m w);cbn [before] in e.
  - split;[apply e;auto|intros t;apply e].
  - intros t h1. now apply e in h1.
Qed.

Fixpoint least_room h m w bound :=
  match bound with
  | 0 => if clock h 0 m w then Some 0 else None
  | S j => match least_room h m w j with
           | Some s=>Some s
           | None=>if clock h (S j) m w then Some (S j) else None
           end
  end.
Definition feasible h m w s := exists t,spec h s m w t.
Lemma scan h m w b :
  match least_room h m w b with
  | Some s=>feasible h m w s /\ forall r,feasible h m w r->s<=r
  | None=>forall r,r<=b->~feasible h m w r end.
Proof.
  induction b as [|b ih].
  - pose proof (minimum h 0 m w) as u. cbn [least_room].
    destruct (clock h 0 m w).
    + split;[exists n;apply u|intros;lia].
    + intros r le [t a]. assert (r=0) by lia. subst. exact (u t a).
  - cbn [least_room]. destruct (least_room h m w b);[exact ih|].
    pose proof (minimum h (S b) m w) as u. destruct (clock h (S b) m w).
    + split;[exists n;apply u|].
      intros r a. destruct (le_dec r b);[exfalso;eapply ih;eauto|lia].
    + intros r le a. destruct (le_dec r b);[eapply ih;eauto|].
      assert (r=S b) by lia. subst. destruct a as [t a]. exact (u t a).
Qed.

Theorem smallest_stock h m w :
  exists s t, least_room h m w (nodes h)=Some s /\ clock h s m w=Some t /\
    spec h s m w t /\ (forall r u,spec h r m w u->s<=r) /\ (forall u,spec h s m w u->t<=u).
Proof.
  pose proof (scan h m w (nodes h)) as p.
  destruct (least_room h m w (nodes h)) as [s|].
  - destruct p as [[t a] least]. pose proof (minimum h s m w) as low.
    destruct (clock h s m w) as [u|] eqn:found;[|exfalso;exact (low t a)].
    exists s,u. split;auto. split;auto. split;[apply low|].
    split;[intros r v e;apply least;exists v;auto|apply low].
  - exfalso. apply (p (nodes h) (le_n _)). destruct (enough_room h m w) as [t a].
    exists t. now apply clocks.
Qed.

Example leaf : map (clock 0 1 0) [Visit;Clean;Save false;Save true] =
  map (@Some nat) [1;1;2;3].
Proof. vm_compute;reflexivity. Qed.
Example fork : map (clock 1 3 0) [Visit;Clean;Save false;Save true] =
  map (@Some nat) [3;5;6;7].
Proof. vm_compute;reflexivity. Qed.
Example short : clock 1 2 10 Visit=None.
Proof. vm_compute;reflexivity. Qed.
Print Assumptions prices_exact.
Print Assumptions minimum.
Print Assumptions smallest_stock.
Print Assumptions leaf.
Print Assumptions fork.
Print Assumptions short.
