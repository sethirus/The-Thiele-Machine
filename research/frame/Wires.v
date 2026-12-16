(** Addressed gates of bit_tour. One Boolean per address, including the
    arbitrary initial contents of both loans. Neither zero initialization
    nor functional extensionality is used. *)
From Coq Require Import List Bool Arith Lia.
Require Import Spokes.
Import ListNotations.

Definition bank := nat -> bool.
Definition tests := list (nat * bool).
Definition check (w:bank) (l:tests) :=
  forallb (fun p=>Bool.eqb (w (fst p)) (snd p)) l.
Definition put (t:nat) (c:bool) (w:bank) : bank :=
  fun j=> if Nat.eqb j t then xorb (w j) c else w j.
Definition gate := (nat*tests)%type.
Fixpoint exec (gs:list gate) (w:bank) : bank :=
  match gs with
  | []=>w
  | (t,l)::r=>exec r (put t (check w l) w)
  end.
Lemma cat g h w : exec (g++h) w=exec h (exec g w).
Proof. induction g as [|[i l] g ih] in w|-*;simpl;auto. Qed.
Definition away (j:nat) (l:tests):= ~In j (map fst l).
Lemma test_put j c w l : away j l -> check (put j c w) l=check w l.
Proof.
  unfold away,check. induction l as [|[i b] l ih];simpl;auto.
  intros n. rewrite ih by tauto. unfold put at 1.
  rewrite (proj2 (Nat.eqb_neq i j)) by tauto. auto.
Qed.
Lemma here t c w : put t c w t=xorb (w t) c.
Proof. unfold put;rewrite Nat.eqb_refl;auto. Qed.
Lemma there t c w i : i<>t -> put t c w i=w i.
Proof. intro h;unfold put;rewrite (proj2 (Nat.eqb_neq i t) h);auto. Qed.

Definition productGate (t a b:nat):gate:=(t,[(a,true);(b,true)]).
Definition round t a b (u v:list gate) :=
  (productGate t a b :: u) ++ (productGate t a b :: v).
Fixpoint emit (fuel t a b:nat) (l:tests):list gate :=
  match fuel,l with
  | S d,_::_::_ =>
    let m:=length l/2 in
    let r:=round t a b (emit d a b t (firstn m l)) (emit d b t a (skipn m l)) in
    r++r
  | _,_ => [(t,l)]
  end.
Definition disjoint t a b l :=
  t<>a /\ t<>b /\ a<>b /\ away t l /\ away a l /\ away b l.
Definition good (t:nat) l gs :=
  forall w j, exec gs w j=put t (check w l) w j.
Lemma stable t l gs u : good t l gs -> away t u ->
  forall w, check (exec gs w) u=check w u.
Proof.
  intros g h w. rewrite <-(test_put t (check w l) w u h).
  clear h. induction u as [|[i b] u ih];unfold check in *;simpl;auto. now rewrite g,ih.
Qed.
Lemma prod t a b w : exec [productGate t a b] w = put t (w a && w b) w.
Proof. simpl. unfold productGate,check. simpl.
  destruct (w a),(w b);reflexivity. Qed.
Lemma block t a b l r u v :
  disjoint t a b (l++r) -> good a l u -> good b r v ->
  good t (l++r) (round t a b u v ++ round t a b u v).
Proof.
  unfold disjoint,away. rewrite map_app. repeat rewrite in_app_iff.
  intros [ta [tb [ab [ct [ca cb]]]]] hu hv w j.
  assert (eu:forall s, away a s -> forall x, check (exec u x) s=check x s)
    by (intros;eapply stable;eauto).
  assert (ev:forall s, away b s -> forall x, check (exec v x) s=check x s)
    by (intros;eapply stable;eauto).
  unfold round.
  change (exec ((([productGate t a b]++u)++([productGate t a b]++v))++
    (([productGate t a b]++u)++([productGate t a b]++v))) w j=put t (check w (l++r)) w j).
  repeat rewrite cat.
  assert (app:check w (l++r) = (check w l && check w r)) by apply forallb_app.
  rewrite app. unfold good in hu,hv.
  Local Ltac shrink hu hv eu ev := repeat first
    [ rewrite here | rewrite there by congruence | rewrite hu | rewrite hv
    | rewrite eu by (unfold away;tauto) | rewrite ev by (unfold away;tauto)
    | rewrite prod | rewrite test_put by (unfold away;tauto) ].
  destruct (Nat.eq_dec j t) as [->|jt];[|destruct (Nat.eq_dec j a) as [->|ja]];
    shrink hu hv eu ev.
  all: try (destruct (Nat.eq_dec j b) as [->|jb];
    shrink hu hv eu ev).
  all: destruct (w t),(w a),(w b),(check w l),(check w r);reflexivity.
Qed.

Lemma split_tests t a b l r :
  disjoint t a b (l++r) -> disjoint a b t l /\ disjoint b t a r.
Proof.
  unfold disjoint,away;rewrite map_app. repeat rewrite in_app_iff.
  intuition congruence.
Qed.
Theorem flip_correct fuel t a b l :
  length l<=fuel -> disjoint t a b l -> good t l (emit fuel t a b l).
Proof.
  induction fuel as [|d ih] in t,a,b,l|-*.
  - intros. now intros w j.
  - destruct l as [|x [|y u]];[now intros|now intros|].
    set (l:=x::y::u). intros size safe.
    set (m:=length l/2).
    assert (big:2<=length l) by (unfold l;simpl;lia).
    assert (lr:disjoint t a b (firstn m l++skipn m l)) by now rewrite firstn_skipn.
    destruct (split_tests _ _ _ _ _ lr) as [dl dr].
    pose proof (Nat.div_mod (length l) 2 ltac:(lia)). pose proof (Nat.mod_upper_bound (length l) 2 ltac:(lia)). change (length l <= S d) in size.
    specialize (block _ _ _ _ _ _ _ lr
      (ih a b t (firstn m l) ltac:(rewrite firstn_length;unfold m;lia) dl)
      (ih b t a (skipn m l) ltac:(rewrite skipn_length;unfold m;lia) dr)) as done.
    rewrite firstn_skipn in done. exact done.
Qed.
Print Assumptions flip_correct.
