(* Interleaving two lists of loads. Each list includes its initial load.
   Between two entries on one side the other side is unchanged. *)
From Coq Require Import List Arith Lia Bool.
Import ListNotations.
Set Implicit Arguments.
Section Interleaving.
Variable s : nat.
Inductive weave : list nat -> list nat -> Prop :=
| stop a b : a+b<=s -> weave [a] [b]
| left a b xs ys : a+b<=s -> weave xs (b::ys) -> weave (a::xs) (b::ys)
| right a b xs ys : a+b<=s -> weave (a::xs) ys -> weave (a::xs) (b::ys).

Definition peak (x:list nat) (i u:nat) :=
 exists p z, x=p++z /\ In u z /\ (forall a, In a z -> i <= a).
Definition compatible x y :=
 forall i u j v, peak x i u -> peak y j v -> u+j<=s \/ i+v<=s.

Lemma swap x y : weave x y -> weave y x.
Proof.
 induction 1;[apply stop|apply right|apply left];auto;lia.
Qed.
Lemma exchange x y : compatible x y -> compatible y x.
Proof.
 intros F j v i u Y X. specialize (F _ _ _ _ X Y);lia.
Qed.

Lemma tail_peak a xs i u : peak xs i u -> peak (a::xs) i u.
Proof. intros (p&z&->&U&Z); exists (a::p),z;auto. Qed.
Lemma lower_peak a xs i u : peak (a::xs) i u ->
 peak xs i u \/ (u=a /\ forall b, In b (a::xs) -> i<=b).
Proof.
 intros ([|q]&z&E&H&M);simpl in E.
 - subst z. destruct H as [H|H].
   + right;auto.
   + left; exists [],xs; repeat split;auto. intros b B; apply M; now right.
 - inversion E;subst. left; exists l,z;auto.
Qed.

Lemma covered xs ys : weave xs ys ->
 (forall a, In a xs -> exists b, In b ys /\ a+b<=s) /\
 (forall b, In b ys -> exists a, In a xs /\ a+b<=s).
Proof.
 induction 1 as [a b H|a b xs ys H W [L R]|a b xs ys H W [L R]].
 - split; intros c [<-|[]]; eauto using in_eq.
 - split.
   + intros c [<-|C];eauto using in_eq.
   + intros c C;destruct (R c C) as (r&E&F);exists r;auto using in_cons.
 - split.
   + intros c C;destruct (L c C) as (r&E&F);exists r;auto using in_cons.
   + intros c [<-|C];eauto using in_eq.
Qed.

Lemma member x i u : peak x i u -> In u x.
Proof. intros (p&z&->&H&_); apply in_or_app; auto. Qed.

Lemma forward x y : weave x y -> compatible x y.
Proof.
 induction 1 as [a b H|a b xs ys H W IH|a b xs ys H W IH]; intros i u j v X Y.
 - destruct (lower_peak X) as [B|[-> M]];[destruct (member B)|].
   destruct (lower_peak Y) as [B|[-> N]];[destruct (member B)|].
   specialize (N b (in_eq _ _));lia.
 - destruct (lower_peak X) as [B|[-> M]];[eapply IH;eauto|].
   destruct (proj2 (covered W) v (member Y)) as (r&E&K).
   specialize (M r (in_cons _ _ _ E));lia.
 - destruct (lower_peak Y) as [B|[-> M]];[eapply IH;eauto|].
   destruct (proj1 (covered W) u (member X)) as (r&E&K).
   specialize (M r (in_cons _ _ _ E));lia.
Qed.
Lemma advance pre m xs b ys :
 (forall a, In a pre -> a+b<=s) ->
 weave (m::xs) (b::ys) -> weave (pre++m::xs) (b::ys).
Proof.
 induction pre as [|a pre IH];simpl;auto.
 intros F W;apply left;[apply F; auto|apply IH;auto].
Qed.
Lemma minimize (xs:list nat) : xs<>[] ->
 exists p m q, xs=p++m::q /\ (forall a, In a xs -> m<=a).
Proof.
 induction xs as [|a l IH];[tauto|]. intros _.
 destruct l as [|b t].
 - exists [],a,[];split;[auto|intros c [<-|[]];auto].
 - destruct (IH ltac:(discriminate)) as (p&m&q&E&L).
   destruct (le_dec a m).
   + exists [],a,(b::t);split;[auto|]. intros c [<-|C];auto. specialize (L c C);lia.
   + exists (a::p),m,q;split;[simpl;now rewrite <- E|].
     intros c [<-|C];auto;lia.
Qed.
Lemma sub x y p : compatible (p++x) y -> compatible x y.
Proof.
 intros F i u j v (q&z&E&R&L) Y;apply F;auto.
 exists (p++q),z;rewrite <- app_assoc,E;auto.
Qed.
Lemma pass xs ys mx my :
 compatible xs ys ->
 (forall a, In a xs -> mx<=a) -> (forall b, In b ys -> my<=b) ->
 (forall b, In b ys -> mx+b<=s) \/ (forall a, In a xs -> a+my<=s).
Proof.
 intros F X Y.
 destruct (Forall_dec (fun b=>mx+b<=s) (fun b=>le_dec _ _) ys) as [H|H].
 - left;rewrite Forall_forall in H;exact H.
 - right;intros a A. destruct (le_dec (a+my) s);auto.
   exfalso; apply H; rewrite Forall_forall. intros b B.
   assert (U:peak xs mx a) by (exists [],xs;auto).
   assert (V:peak ys my b) by (exists [],ys;auto).
   specialize (F _ _ _ _ U V);lia.
Qed.
Lemma finish_left xs b : (forall a, In a xs -> a+b<=s) ->
 xs<>[] -> weave xs [b].
Proof.
 induction xs as [|a q IH];[tauto|]. intros H N. destruct q as [|c q].
 - apply stop,H;now left.
 - apply left;[apply H;now left|]. apply IH;[intros x I;apply H;now right|discriminate].
Qed.

Lemma backward n : forall a xs b ys,
 length xs+length ys<=n ->
 compatible (a::xs) (b::ys) ->
 (forall x, In x (a::xs) -> x+b<=s) ->
 (forall y, In y (b::ys) -> a+y<=s) ->
 weave (a::xs) (b::ys).
Proof.
 induction n as [|n IH];intros a xs b ys N F X Y.
 - destruct xs,ys;simpl in N;try lia. apply stop;apply X;now left.
 - destruct (list_eq_dec Nat.eq_dec xs []) as [->|A].
   { apply swap,finish_left;[intros x H;specialize (Y x H);lia|discriminate]. }
   destruct (list_eq_dec Nat.eq_dec ys []) as [->|B].
   { apply finish_left;[exact X|discriminate]. }
   destruct (minimize A) as (p&u&r&E&U).
   destruct (minimize B) as (q&v&t&D&V).
   assert (G:compatible xs ys).
   { intros i x j y P Q; apply F;now apply tail_peak. }
   destruct (pass G U V) as [L|R].
   + subst xs;change (weave ((a::p)++u::r) (b::ys)). apply advance.
     * intros c C;apply X;apply (in_or_app (a::p) (u::r));auto.
     * apply IH.
       -- rewrite app_length in N;simpl in N;lia.
       -- apply (@sub _ _ (a::p));exact F.
       -- intros c C;apply X;right;apply in_or_app;auto.
       -- intros c [<-|C];auto. apply X;right;apply in_or_app;right;now left.
   + subst ys;apply swap;change (weave ((b::q)++v::t) (a::xs)). apply advance.
     * intros c C;assert (I:In c (b::q++v::t)) by (apply (in_or_app (b::q) (v::t));auto).
       specialize (Y c I);lia.
     * apply IH.
       -- rewrite app_length in N;simpl in N;lia.
       -- apply (@sub _ _ (b::q)),exchange;exact F.
       -- intros c C;specialize (Y c ltac:(right;apply in_or_app;auto));lia.
       -- intros c [<-|C].
          ++ specialize (Y v ltac:(right;apply in_or_app;right;now left));lia.
          ++ specialize (R c C);lia.
Qed.
(* No assumptions on the size of each change. The two paths start empty.
   A singleton at the end of a list is itself a suffix. *)
Theorem two_lists xs ys :
 weave (0::xs) (0::ys) <->
 (forall u, In u xs -> u<=s) /\ (forall v, In v ys -> v<=s) /\
 compatible (0::xs) (0::ys).
Proof.
 split.
 - intros W;destruct (covered W) as [X Y]. repeat split.
   + intros u U; destruct (X u (in_cons _ _ _ U)) as (?&_&H);lia.
   + intros v V; destruct (Y v (in_cons _ _ _ V)) as (?&_&H);lia.
   + now apply forward.
 - intros (X&Y&F). eapply backward;[apply le_n|exact F| |].
   + intros u [<-|U]; [lia|specialize (X u U);lia].
   + intros v [<-|V]; [lia|specialize (Y v V);lia].
Qed.
End Interleaving.

(* One entry per threshold i. Reading the list in order, forget the old
   maximum on a dip below i and otherwise keep the larger load. *)
Definition update (i:nat) (o:option nat) (a:nat) :=
 if a <? i then None else Some (match o with None=>a | Some p=>max p a end).
Definition seen xs i := fold_left (update i) xs None.
Lemma last_peak xs i a u :
 peak (xs++[a]) i u <-> i<=a /\ (u=a \/ peak xs i u).
Proof.
 split.
 - intros (p&z&E&U&H).
   destruct (rev_ind (fun l:list nat => l=[] \/ exists r e,l=r++[e])
     (or_introl eq_refl) ltac:(intros;right;eauto) z) as [Z|(r&e&F)].
   + subst z;contradiction.
   + subst z;rewrite app_assoc in E. apply app_inj_tail in E as [-> ->].
     split.
     * apply H,in_or_app;right;now left.
     * apply in_app_or in U as [I|[J|[]]];[right|auto].
       exists p,r;repeat split;auto. intros c C;apply H,in_or_app;auto.
 - intros [A [->|(p&z&->&U&H)]].
   + exists xs,[a];repeat split;auto using in_eq. intros c [<-|[]];auto.
   + exists p,(z++[a]);rewrite app_assoc;repeat split;auto.
     * apply in_or_app;auto.
     * intros c C;apply in_app_or in C as [I|[<-|[]]];auto.
Qed.
Lemma largest xs i :
 match seen xs i with
 | Some p => peak xs i p /\ forall u, peak xs i u -> u<=p
 | None => forall u, ~peak xs i u
 end.
Proof.
 induction xs as [|a xs IH] using rev_ind.
 - simpl. intros u (p&z&E&I&_). symmetry in E;apply app_eq_nil in E as [_ ->];auto.
 - unfold seen;rewrite fold_left_app;change (fold_left (update i) xs None) with (seen xs i).
   simpl;unfold update. destruct (a <? i) eqn:K.
   + apply Nat.ltb_lt in K; intros u P;apply last_peak in P;lia.
   + apply Nat.ltb_ge in K. destruct (seen xs i) as [p|].
     * destruct IH as [P M]. split.
       -- apply last_peak. destruct (le_dec p a);[rewrite Nat.max_r|rewrite Nat.max_l];auto;lia.
       -- intros u U;apply last_peak in U as [_ [->|Q]];[lia|specialize (M u Q);lia].
     * split;[apply last_peak;auto|].
       intros u U;apply last_peak in U as [_ [->|Q]];[lia|now destruct (IH u Q)].
Qed.

Definition within s xs := forallb (fun a=>a<=?s) xs.
Definition together s xs ys :=
 within s xs && within s ys &&
 forallb (fun i => forallb (fun j =>
   match seen xs i,seen ys j with
   | Some u,Some v => (u+j<=?s) || (i+v<=?s)
   | _,_ => true
   end) (seq 1 s)) (seq 1 s).

Theorem sharing s xs ys :
 together s (0::xs) (0::ys)=true <-> weave s (0::xs) (0::ys).
Proof.
 rewrite two_lists; unfold together,within; rewrite !andb_true_iff.
 rewrite !forallb_forall; split.
 - intros [[X Y] F];assert (L:forall a, In a (0::xs)->a<=s)
    by (intros a A;apply Nat.leb_le,X,A).
   assert (R:forall a, In a (0::ys)->a<=s)
    by (intros a A;apply Nat.leb_le,Y,A).
   split;[auto using in_cons|]. split;[auto using in_cons|].
   intros i u j v P Q.
   assert (U:=L u (member P));assert (V:=R v (member Q)).
   assert (I:i<=u) by (destruct P as (?&?&_&Z&H);auto).
   assert (J:j<=v) by (destruct Q as (?&?&_&Z&H);auto).
   destruct i as [|i];[lia|]. destruct j as [|j];[lia|].
   specialize (F (S i) ltac:(apply in_seq;lia)).
   rewrite forallb_forall in F; specialize (F (S j) ltac:(apply in_seq;lia)).
   pose proof (largest (0::xs) (S i)) as A; pose proof (largest (0::ys) (S j)) as B.
   destruct (seen (0::xs) (S i)) as [p|];[|now destruct (A u P)].
   destruct (seen (0::ys) (S j)) as [q|];[|now destruct (B v Q)].
   specialize (proj2 A u P) as G; specialize (proj2 B v Q) as H.
   rewrite orb_true_iff,!Nat.leb_le in F;lia.
 - intros (X&Y&F). split.
   + split;intros a [<-|A];apply Nat.leb_le;auto;lia.
   + intros i I;rewrite forallb_forall;intros j J.
     pose proof (largest (0::xs) i) as A;pose proof (largest (0::ys) j) as B.
     destruct (seen (0::xs) i) as [p|], (seen (0::ys) j) as [q|];auto.
     rewrite orb_true_iff,!Nat.leb_le. exact (F _ _ _ _ (proj1 A) (proj1 B)).
Qed.
Print Assumptions two_lists.
Print Assumptions sharing.

Require Import UniversalCertificationCost.

(* Run each machine independently and record all intermediate loads.
   If we can schedule the two traces and both certify, each needs a
   paid instruction. Overlapping their work cannot share that payment. *)
Local Unset Implicit Arguments.
Section Scheduled.
Variable C : CertificationSystem.
Variable load : cs_state C -> nat.
Fixpoint loads (x : cs_state C) (xs : list (cs_instr C)) : list nat :=
  match xs with
  | [] => []
  | i :: t => let y := cs_step C x i in load y :: loads y t
  end.
Lemma last_load x xs :
  In (load (cs_run C xs x)) (load x :: loads x xs).
Proof.
  revert x. induction xs; intro x; simpl; [auto|]. right. apply IHxs.
Qed.
End Scheduled.

Theorem scheduled_pair (A B : CertificationSystem) fa fb a b xs ys s :
  fa a = 0 -> fb b = 0 ->
  cs_cert A a = false -> cs_cert B b = false ->
  cs_cert A (cs_run A xs a) = true -> cs_cert B (cs_run B ys b) = true ->
  together s (0::loads A fa a xs) (0::loads B fb b ys) = true ->
  weave s (fa a::loads A fa a xs) (fb b::loads B fb b ys) /\
  2 <= cs_total_cost A xs + cs_total_cost B ys.
Proof.
  intros X Y U V P Q H. split.
  - rewrite X,Y. apply sharing. exact H.
  - pose proof (universal_nfi_any_substrate A xs a U P).
    pose proof (universal_nfi_any_substrate B ys b V Q). lia.
Qed.
Print Assumptions scheduled_pair.
