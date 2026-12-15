(* SCOPE NOTE: standalone proof scope. The first game permits toggles
   of ordinary labels and whole-register wipes only. The second has
   read-only inputs, an arbitrary output and distinct Toffoli wires. *)
From Coq Require Import List Arith Bool Lia Btauto.
Import ListNotations.

Definition gate := (nat*nat*nat)%type.
Definition read (s:list bool) i := nth i s false.
Fixpoint put (s:list bool) i b := match s,i with
  | [],_ => [] | _::t,0 => b::t | a::t,S j => a::put t j b end.
Definition ccx (s:list bool) (g:gate) :=
  let '(a,b,t) := g in put s t (xorb (read s t) (andb (read s a) (read s b))).
Definition circuit (gs:list gate) s := fold_left ccx gs s.
Definition legal inputs wires (g:gate) :=
  let '(a,b,t) := g in
  (a <? wires) && (b <? wires) && (t <? wires) && (inputs <=? t) &&
  negb ((a =? b) || (a =? t) || (b =? t)).
Definition four := [(0,1,4);(4,2,5);(0,1,4);(4,2,5);(5,3,4)].
Theorem ten a b c d o loan :
  forallb (legal 4 6) (four++four) = true /\ length (four++four) = 10 /\
  circuit (four++four) [a;b;c;d;o;loan] =
  [a;b;c;d;xorb o (a && b && c && d);loan].
Proof.
  split; [reflexivity|]. split; [reflexivity|].
  cbv -[andb xorb]. repeat (apply f_equal2; [first [reflexivity|btauto]|]); reflexivity.
Qed.

(* Fix input d to one. The parity of the eight rows for a,b,c changes
   by the parity of the gate's controls. The constant one includes NOT. *)
Definition table := bool -> bool -> bool -> bool.
Definition parity (p:table) :=
  xorb (xorb (xorb (p false false false) (p false false true))
             (xorb (p false true false) (p false true true)))
       (xorb (xorb (p true false false) (p true false true))
             (xorb (p true true false) (p true true true))).
Inductive pin := X | Y | Z | One.
Definition val (p:pin) (x y z:bool) :=
  match p with X => x | Y => y | Z => z | One => true end.
Definition tap (g:pin*pin) (t:table) : table :=
  fun a b c => xorb (t a b c) (val (fst g) a b c && val (snd g) a b c).
Lemma unchanged g t : parity (tap g t) = parity t.
Proof. destruct g as [[] []]; unfold parity,tap; simpl; btauto. Qed.
Theorem alone (gates:list (pin*pin)) (t:table) :
  fold_right tap t gates <> (fun a b c => xorb (t a b c) (a && b && c)).
Proof.
  assert (H: parity (fold_right tap t gates) = parity t).
  { induction gates; [reflexivity|]. simpl fold_right. rewrite unchanged. assumption. }
  intros E. rewrite E in H. unfold parity in H.
  assert (B: forall t:table, parity (fun a b c => xorb (t a b c) (a && b && c))
                              = negb (parity t)) by (intros; unfold parity; btauto).
  specialize (B t). unfold parity in B. rewrite H in B. exact (no_fixpoint_negb _ (eq_sym B)).
Qed.

(* A loan carries its own tag in addition to any ordinary payload.
   Only a wipe can change a tag, and no instruction reinstates it. *)
Section Labels.
Variable R L : Type.
Variable eqR : forall x y:R, {x=y}+{x<>y}.
Variable eqL : forall x y:L, {x=y}+{x<>y}.
Variable parents : nat -> list nat.
Definition payload := nat -> bool.
Definition ordinary := R -> payload.
Definition borrowed := L -> (bool * payload).
Definition operation := option nat. (* None wipes, Some n toggles n. *)
Definition write (op:operation) (p:payload) : payload :=
  match op with None => fun _ => false
  | Some n => fun i => if Nat.eq_dec n i then negb (p i) else p i end.
Definition required (op:operation) :=
  match op with None => [] | Some n => parents n end.
Definition single (p:payload) n := forall j, p j = true <-> n=j.
Definition plain (s:ordinary) r op :=
  forall n, In n (required op) -> exists i, i<>r /\ single (s i) n.
Definition ready (s:ordinary) (b:borrowed) (dest:R+L) op :=
  forall n, In n (required op) ->
    (exists i, inl i<>dest /\ single (s i) n) \/
    (exists j, inr j<>dest /\ fst (b j)=false /\ single (snd (b j)) n).
Definition update (s:ordinary) r op : ordinary :=
  fun i => if eqR i r then write op (s i) else s i.
Definition lend (b:borrowed) j (op:operation) : borrowed :=
  fun i => if eqL i j then
      (match op with None => false | Some _ => fst (b i) end, write op (snd (b i)))
    else b i.

Inductive base : ordinary -> list (R*operation) -> ordinary -> Prop :=
| end0 s : base s [] s
| next0 s r op rest t : plain s r op -> base (update s r op) rest t ->
    base s ((r,op)::rest) t.
Inductive play : ordinary -> borrowed -> list ((R+L)*operation) -> ordinary -> borrowed -> Prop :=
| done s b : play s b [] s b
| work s b r op rest t e : ready s b (inl r) op ->
    play (update s r op) b rest t e -> play s b ((inl r,op)::rest) t e
| use s b j op rest t e : ready s b (inr j) op ->
    play s (lend b j op) rest t e -> play s b ((inr j,op)::rest) t e.

Fixpoint keep (p:list ((R+L)*operation)) : list (R*operation) :=
  match p with [] => [] | (inl i,op)::xs => (i,op)::keep xs | _::xs => keep xs end.
Definition tags (b:borrowed) := forall i, fst (b i)=true.
Theorem project s b p t e : play s b p t e -> tags e -> tags b /\ base s (keep p) t.
Proof.
  intros H. induction H as [|s b r op rest t e A P IH|s b j op rest t e A P IH]; intro E.
  - split; [assumption|constructor].
  - destruct (IH E) as [T B]. split; [assumption|]. simpl. constructor; [|exact B].
    intros n h. destruct (A n h) as [[i [D S]]|[i [_ [lost _]]]].
    + exists i. split; [intro EQ; subst; apply D; reflexivity|exact S].
    + specialize (T i). congruence.
  - destruct (IH E) as [T B]. split; [|exact B].
    intro i. specialize (T i). unfold lend in T. destruct (eqL i j); [destruct op|]; simpl in T; congruence.
Qed.
Definition lift (p:list (R*operation)) :=
  map (fun a => (@inl R L (fst a),snd a)) p.
Theorem extend s p t : base s p t -> forall b, play s b (lift p) t b.
Proof.
  induction 1; intros; [constructor|]. simpl. constructor; [|auto].
  intros n h. destruct (H n h) as [i [D S]]. left. exists i. split; [intro EQ; inversion EQ; contradiction|exact S].
Qed.
Fixpoint marks {A:Type} (p:list (A*operation)) :=
  match p with []=>0 | (_,None)::xs=>S (marks xs) | _::xs=>marks xs end.
Theorem shorter p : length (keep p) <= length p /\ marks (keep p) <= marks p.
Proof. induction p as [|[[i|j] [n|]] xs IH]; simpl; lia. Qed.
Theorem same_bill p : length (lift p) = length p /\ marks (lift p) = marks p.
Proof. induction p as [|[i [n|]] xs IH]; simpl; lia. Qed.

(* At each deadline and each wipe budget, exactly the same ordinary
   finishes are possible when every loan must be returned unchanged. *)
Theorem budget s t b ticks wipes : tags b ->
  ((exists p, play s b p t b /\ length p <= ticks /\ marks p <= wipes) <->
   (exists q, base s q t /\ length q <= ticks /\ marks q <= wipes)).
Proof.
  intros T. split.
  - intros [p [P [D W]]]. exists (keep p). split.
    + exact (proj2 (project _ _ _ _ _ P T)).
    + pose proof (shorter p). lia.
  - intros [q [Q [D W]]]. exists (lift q). split.
    + exact (extend _ _ _ Q b).
    + pose proof (same_bill q). lia.
Qed.
End Labels.

(* For a split A computes a, while B uses the temporary once as a
   factor with the other product b. The reset case is classical. *)
Definition load (a:bool) (s:bool*bool) := (xorb (fst s) a, snd s).
Definition apply_rest b (s:bool*bool) := (fst s, xorb (snd s) (fst s && b)).
Definition erase (s:bool*bool) := (false,snd s).
Theorem splits a b c o :
  load a (apply_rest b (load a (false,o))) = (false,xorb o (a && b)) /\
  erase (apply_rest b (load a (false,o))) = (false,xorb o (a && b)) /\
  apply_rest b (load a (apply_rest b (load a (c,o)))) = (c,xorb o (a && b)).
Proof. destruct a,b,c,o; repeat split; reflexivity. Qed.
