(** The list of addresses is computed without an input or working state.
    The loop repeats this same step L times before the single repair. *)
From Coq Require Import List Bool Arith Lia.
Require Import ChainTour LocalTurns Spokes Wires RegisterBits WordPath TourLayout.
Import ListNotations.
Section Emit.
Variables n k d r:nat.
Let K:=2^d.
Let w:=d+r+2.
Let A:=w+2*d.
Let B:=S A.
Let C:=seq w d.
Let O:=seq (w+d) d.
Definition fork j z :=
  map (fun y=>turn d r (hub d j z) (down d j y) (parent k d r j y z))
    (filter (fun y=>(y<?k) || (y=?z)) (seq 0 K)).
Definition forks :=
  flat_map (fun j=>flat_map (fork j) (seq 0 K)) (seq 0 n) ++
  map (fun child=>turn d r (2*(n*K)) (2*child) [])
    (seq (S (n*K)) (2^r*K-S (n*K))).
Definition walk :=
  concat (rev forks) ++ [(1,[]);(0,[])] ++ concat forks ++ [(0,[])].
Definition sample y p :=
  let bell:=(y=?K) in
  suffixes A B (Bool.eqb bell (p=?1)) C O (atAddress n d r y p bell).
Definition readings :=
  flat_map (fun y=>sample y 0 ++ sample y 1) (seq 0 (S K)) ++
  inc A B true C (bells n d r).
Definition tick:=readings++walk.
Definition finish:=inc A B true O [(0,true)].
Definition program:=concat (repeat tick (2^(w-1)))++finish.

(** The padding exchange is present just for z=y. For a real child there
    is one candidate per z and the input selects exactly one of them. *)
Definition padded j (s:bank) y :=
  if y<?k then read (word k d r j y) d s else y.
Theorem enabled j z s : k<=K -> j<n -> z<K ->
  filter (fun y=>check s (parent k d r j y z))
    (filter (fun y=>(y<?k) || (y=?z)) (seq 0 K)) =
  OrderedVisits.children K (padded j s) z.
Proof.
  intros bound hj hz. unfold OrderedVisits.children.
  generalize (seq 0 K).
  intros xs. induction xs as [|y xs ih];[auto|].
  cbn [filter]. unfold padded,parent in *.
  destruct (y<?k) eqn:real;cbn [orb filter].
  - assert (e:check s (literal (word k d r j y) d z)=
        (read (word k d r j y) d s=?z)).
    { apply eq_true_iff_eq. rewrite guarded by auto. now rewrite Nat.eqb_eq. }
    now rewrite real,e,ih.
  - destruct (y=?z) eqn:ey;cbn [filter];rewrite ?real;exact (f_equal (cons y) ih) || exact ih.
Qed.
End Emit.

Lemma round_length t a b u v :
  length (round t a b u v)=2+length u+length v.
Proof. unfold round;rewrite app_length;cbn [length];lia. Qed.
Theorem emitted_cost d l t a b fuel :
  length l<=fuel -> 2^d<=length l<=2*2^d ->
  length (emit fuel t a b l)=cost (shape d (length l)).
Proof.
  induction d as [|d ih] in l,t,a,b,fuel|-*;intros enough bounds.
  - destruct l as [|x [|y [|z u]]];cbn [length Nat.pow] in *;try lia.
    + now destruct fuel.
    + destruct fuel as [|[|f]];try lia. now destruct f.
  - rewrite Nat.pow_succ_r in bounds by lia.
    pose proof (Nat.pow_nonzero 2 d ltac:(lia)).
    destruct fuel as [|f];[lia|].
    destruct l as [|x [|y u]];[simpl in bounds;lia|simpl in bounds;lia|].
    set (l:=x::y::u) in *. set (m:=length l/2).
    pose proof (Nat.div_mod (length l) 2 ltac:(lia)).
    pose proof (Nat.mod_upper_bound (length l) 2 ltac:(lia)).
    set (g:=round t a b (emit f a b t (firstn m l)) (emit f b t a (skipn m l))).
    change (length (g++g)=4+2*(cost (shape d m)+cost (shape d (length l-m)))).
    rewrite app_length. unfold g. rewrite round_length.
    rewrite (ih (firstn m l)) by (rewrite firstn_length;unfold m;lia).
    rewrite (ih (skipn m l)) by (rewrite skipn_length;unfold m;lia).
    rewrite firstn_length,skipn_length,Nat.min_l by (unfold m;lia). lia.
Qed.
Print Assumptions enabled.
Print Assumptions emitted_cost.
