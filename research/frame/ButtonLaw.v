(* The reading belongs to the inside machine. Whole states need only
   simulate it through the deadline; no new Thiele axiom is imposed. *)
From Coq Require Import List Bool Lia Arith.
From Kernel Require Import AxCore AxThiele.
Import ListNotations.

Section Law.
Context {A : Type} {P : BPre A} (X : AxSys A P).
Let S := ax_state A P X.
Let I := ax_instr A P X.
Let read := ax_rec A P X.
Variable starts : S -> Prop.
Variable H : ax_thiele X starts.
Context {B : Type} (view : B -> S) (press : B -> I -> B).
Fixpoint walk (w : list I) (b : B) :=
 match w with
 | [] => b
 | i::u => walk u (press b i)
 end.

Lemma rises (w : list I) (s : S) : bp_le P (read s) (read (ax_run (X:=X) w s)).
Proof.
  revert s. induction w as [|i w IH];intro s;simpl.
  - apply bp_le_refl.
  - eapply bp_le_trans; [exact (proj1 (proj2 H) s i)|apply IH].
Qed.

(* Even an arbitrary finite forward-closed cover would be too small. *)
Lemma no_stop (row : list B) :
 NoDup row ->
 (forall x, starts x -> exists b, In b row /\ view b = x) ->
 (forall b, In b row -> forall i, In (press b i) row) ->
 (forall b, In b row -> forall i, view (press b i) = ax_step A P X (view b) i) ->
 (forall b c, In b row -> In c row -> forall i, press b i = press c i -> b = c) ->
 False.
Proof.
 intros unique begin fixed correct inj.
 destruct (proj2 (proj2 H)) as (x&w&start&up).
 destruct (begin x start) as (home&here&at_home).
 assert (trip : forall u b, In b row ->
   In (walk u b) row /\ view (walk u b) = ax_run (X:=X) u (view b)).
 { induction u as [|i u IH];intros b hb; simpl;auto.
   rewrite <- correct by assumption. apply IH, fixed;auto. }
 assert (undo : forall u b c, In b row -> In c row ->
   walk u b = walk u c -> b = c).
 { induction u as [|i u IH];intros b c hb hc e; simpl in e;auto.
   apply (inj b c hb hc i). apply IH;auto. }
 set (stripe := fun b => negb (bp_leb A P (read (view b)) (read x))).
 set (paint := filter stripe row).
 assert (mark : forall b, In b paint <->
            In b row /\ ~bp_le P (read (view b)) (read x)).
 { intro b. unfold paint,stripe,bp_le. rewrite filter_In,negb_true_iff.
   destruct (bp_leb A P (read (view b)) (read x));intuition discriminate. }
 assert (distinct : NoDup (home :: paint)).
 { constructor.
   - rewrite mark,at_home. intros [_ bad]. apply bad,bp_le_refl.
   - apply NoDup_filter;assumption. }
 assert (old : incl (home :: paint) row).
 { intros b [<-|hb];auto. exact (proj1 (proj1 (mark b) hb)). }
 assert (new : incl (map (walk w) (home :: paint)) paint).
 { intros z hz. apply in_map_iff in hz. destruct hz as (b&<-&hb).
   destruct (trip w b (old _ hb)) as [inside e].
   apply mark. rewrite e. split;auto.
   destruct hb as [<-|hb].
   - rewrite at_home. exact up.
   - intro le. apply (proj2 (proj1 (mark b) hb)).
     eapply bp_le_trans;[apply rises|exact le]. }
 assert (one : forall l, incl l row -> NoDup l -> NoDup (map (walk w) l)).
 { intros l sub nd. induction nd as [|b l fresh nd IH];simpl;constructor.
   - intros hit. apply in_map_iff in hit. destruct hit as (c&e&hc).
     apply fresh. rewrite <- (undo w c b (sub _ (or_intror hc)) (sub _ (or_introl eq_refl)) e).
     exact hc.
   - apply IH. intros c hc; apply sub;right;exact hc. }
 pose proof (NoDup_incl_length (one _ old distinct) new) as bad.
 rewrite map_length in bad. simpl in bad;lia.
Qed.

(* A row can overapproximate the actual prefixes, provided it meets
   the same local checks. Exact prefix sets are a special case. *)
Theorem whole_room (T : nat) (rows : nat -> list B) :
 (forall t, t <= T -> NoDup (rows t)) ->
 (forall x, starts x -> exists b, In b (rows 0) /\ view b = x) ->
 (forall t, t < T -> incl (rows t) (rows (Datatypes.S t))) ->
 (forall t, t < T -> forall b, In b (rows t) -> forall i,
   In (press b i) (rows (Datatypes.S t)) /\
   view (press b i) = ax_step A P X (view b) i) ->
 (forall t, t < T -> forall b c, In b (rows t) -> In c (rows t) ->
   forall i, press b i = press c i -> b = c) ->
 length (rows 0) + T <= length (rows T).
Proof.
 intros nd begin old next inj.
 assert (more : forall t, t <= T -> incl (rows 0) (rows t) /\
    length (rows 0) + t <= length (rows t)).
 { induction t as [|t IH];intro lt.
   - split;[apply incl_refl|lia].
   - destruct (IH ltac:(lia)) as [sub count].
     pose proof (old t lt) as grow.
     split;[eapply incl_tran;eauto|].
     destruct (le_dec (length (rows (Datatypes.S t))) (length (rows t))) as [small|];[|lia].
     pose proof (NoDup_length_incl (nd t ltac:(lia)) small grow) as back.
     exfalso. apply (no_stop (rows t));[apply nd;lia| | | |apply inj;lia].
     + intros x a. destruct (begin x a) as (b&hb&e);exists b;auto.
     + intros b hb i. apply back. exact (proj1 (next t lt b hb i)).
     + intros b hb i. exact (proj2 (next t lt b hb i)). }
 exact (proj2 (more T (le_n T))).
Qed.
End Law.

Definition desk_move (second : bool) (s : bool*bool) (a : bool) :=
 (true, if fst s then (if second then a else snd s)
        else if second && snd s then negb a else a).
Definition desk (second : bool) := mk_axsys bool two_pre (bool*bool)%type bool
 (desk_move second) (fun _ => 1) fst.
Theorem desk_member second : ax_thiele (desk second) (fun _ => True).
Proof.
 split;[intros s i _;apply le_n|]. split.
 - intros [[] b] i;reflexivity.
 - exists (false,false),[true]. split;[exact I|discriminate].
Qed.
Print Assumptions whole_room.
Print Assumptions desk_member.

Theorem desk_observations (w : list bool) (x y : bool*bool) :
 fst x = fst y ->
 fst (ax_run (X:=desk false) w x) = fst (ax_run (X:=desk true) w y) /\
 ax_total (X:=desk false) w = ax_total (X:=desk true) w.
Proof.
 revert x y. induction w as [|a w IH];intros x y e.
 - split;[exact e|reflexivity].
 - destruct (IH (desk_move false x a) (desk_move true y a) eq_refl) as [r b].
   split;[exact r|simpl;now rewrite b].
Qed.
Print Assumptions desk_observations.
