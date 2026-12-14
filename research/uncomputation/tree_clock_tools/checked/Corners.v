(* Encode an entire set of reports by the upper corners of rectangles.
   No sorting, distinctness or irredundancy is assumed of the list. *)
From Coq Require Import Arith Bool Lia List.
Require Import Weave Hills Match Finish Prune.
Import ListNotations.
Set Implicit Arguments.

Definition dot := (nat*nat)%type.
Definition covers_dot (p q:dot) := (fst p <=? fst q) && (snd p <=? snd q).
Definition reports (l:list dot) i u :=
 exists q, In q l /\ i<=fst q /\ u<=snd q.
Definition included l r :=
 forallb (fun p=>existsb (covers_dot p) r) l.

Lemma represented l p : In p l -> reports l (fst p) (snd p).
Proof. intro H;exists p;auto. Qed.

Lemma contained l r : included l r=true <->
 forall i u, reports l i u -> reports r i u.
Proof.
 unfold included. rewrite forallb_forall. split.
 - intros H i u (p&P&I&U). specialize (H p P).
   apply existsb_exists in H as (q&Q&Z). unfold covers_dot in Z.
   rewrite andb_true_iff,!Nat.leb_le in Z. exists q;split;[auto|lia].
 - intros H p P. destruct (H _ _ (represented l p P)) as (q&Q&Z).
   apply existsb_exists. exists q;split;[auto|].
   unfold covers_dot;now rewrite andb_true_iff,!Nat.leb_le.
Qed.

Fixpoint compact (l:list dot) :=
 match l with
 | []=>[]
 | p::xs=>let r:=compact xs in
     if existsb (covers_dot p) r then r
     else p::filter (fun q=>negb (covers_dot q p)) r
 end.

Lemma corners l : incl (compact l) l /\ included l (compact l)=true.
Proof.
 induction l as [|p xs [A B]];[split;[apply incl_refl|reflexivity]|].
 unfold included in B. rewrite forallb_forall in B.
 cbn [compact]. destruct (existsb (covers_dot p) (compact xs)) eqn:E.
 - split;[intros x X;right;auto|]. unfold included;rewrite forallb_forall.
   intros x [<-|X];auto.
 - split.
   + intros x [<-|X];[now left|right;apply A;now apply filter_In in X as [X _]].
   + unfold included. rewrite forallb_forall. intros x X. apply existsb_exists.
     destruct X as [<-|X].
     * exists p;split;[now left|]. unfold covers_dot;now rewrite !Nat.leb_refl.
     * specialize (B x X). apply existsb_exists in B as (y&Y&Z).
       destruct (covers_dot y p) eqn:G.
       -- exists p;split;[now left|]. unfold covers_dot in *.
          rewrite andb_true_iff,!Nat.leb_le in G,Z|-*;lia.
       -- exists y;split;[right;apply filter_In;rewrite G;auto|exact Z].
Qed.

Theorem compact_ok l i u : reports (compact l) i u <-> reports l i u.
Proof.
 destruct (corners l) as [A B]. split.
 - intros (q&Q&W). exists q;auto.
 - exact (proj1 (contained _ _) B i u).
Qed.
Print Assumptions compact_ok.

Record row := Row { load_now:load; highs:list dot }.
Definition models r c := load_now r=count c /\
 forall i u, reports (highs r) i u <-> ask c i u.
Definition same_kind a := held a =? kept a.
Definition prefer_row a b :=
 let p:=load_now a in let q:=load_now b in
 Bool.eqb (same_kind p) (same_kind q) &&
 (held p <=? held q) && (kept p <=? kept q) && included (highs a) (highs b).

Lemma kinds x y : Bool.eqb (same_kind x) (same_kind y)=true <->
 (stays x <-> stays y).
Proof.
 rewrite Bool.eqb_true_iff. unfold same_kind,stays.
 destruct (Nat.eqb_spec (held x) (kept x)), (Nat.eqb_spec (held y) (kept y));
 intuition congruence.
Qed.

Theorem compare_rows a b x y : models a x -> models b y ->
 (prefer_row a b=true <-> cheaper x y).
Proof.
 intros [A B] [C D]. unfold prefer_row,cheaper,smaller.
 rewrite !andb_true_iff, kinds,!Nat.leb_le,contained,A,C.
 assert (L:(forall i u,reports (highs a) i u -> reports (highs b) i u) <->
           (forall i u,ask x i u -> ask y i u)).
 { split;intros H i u;[rewrite <-B,<-D|rewrite B,D];apply H. }
 rewrite L;tauto.
Qed.
Print Assumptions compare_rows.

Definition combine (p q:dot) : dot :=
 (fst p+fst q, min (snd p+fst q) (fst p+snd q)).
Definition interleave a b :=
 highs a ++ highs b ++ flat_map (fun p=>map (combine p) (highs b)) (highs a).
Lemma merge_exact a b x y k t : models a x -> models b y ->
 (reports (interleave a b) k t <-> joint x y k t).
Proof.
 intros [_ A] [_ B]. unfold interleave,joint. split.
 - intros (p&H&K&T). rewrite !in_app_iff in H.
   destruct H as [H|[H|H]].
   + left;apply A;exists p;auto.
   + right;left;apply B;exists p;auto.
   + apply in_flat_map in H as (u&U&Q). apply in_map_iff in Q as (v&<-&V).
     cbn [combine fst snd] in K,T. right;right.
     exists (fst u),(snd u),(fst v),(snd v).
     split;[apply A,represented;exact U|].
     split;[apply B,represented;exact V|lia].
 - intros [P|[Q|(i&u&j&v&P&Q&K&T&L)]].
   + apply A in P as (p&H&W). exists p;rewrite in_app_iff;auto.
   + apply B in Q as (p&H&W). exists p;rewrite !in_app_iff;auto.
   + apply A in P as (p&Y&I&U). apply B in Q as (q&Z&J&V).
     exists (combine p q). split.
     * rewrite !in_app_iff. right;right. apply in_flat_map. exists p;split;auto.
       apply in_map;auto.
     * cbn [combine fst snd];lia.
Qed.

Definition cut e (p:dot) : dot := (min e (fst p),snd p).
Definition put_top keep a b :=
 let now:=after keep (load_now a) (load_now b) in
 Row now (compact ((held now,top (load_now a) (load_now b))::
                   map (cut (held now)) (interleave a b))).

Theorem put_top_exact keep a b x y : models a x -> models b y ->
 models (put_top keep a b) (join keep x y).
Proof.
 intros P Q. destruct P as [A B],Q as [C D]. unfold models.
 cbn [put_top load_now highs join count ask]. rewrite A,C.
 split;[reflexivity|]. intros k t.
 rewrite compact_ok,<-(@merge_exact a b x y k t (conj A B) (conj C D)).
 split.
 - intros (p&[<-|I]&L&U);[auto|].
   apply in_map_iff in I as (q&<-&Y). cbn [cut fst snd] in L,U.
   split;[lia|right;exists q;split;[exact Y|lia]].
 - intros [L [U|(p&Y&I&J)]].
   + eexists;split;[left;reflexivity|auto].
   + exists (cut (held (after keep (count x) (count y))) p).
     split;[right;now apply in_map|cbn [cut fst snd];lia].
Qed.
Print Assumptions put_top_exact.

Definition under s (l:list dot) := forallb (fun p=>snd p <=? s) l.
Lemma under_ok s l : under s l=true <-> forall t, reports l 0 t -> t<=s.
Proof.
 unfold under. rewrite forallb_forall;split.
 - intros H t (p&I&_&B). specialize (H _ I). apply Nat.leb_le in H;lia.
 - intros H p I. apply Nat.leb_le,H;exists p;auto using Nat.le_0_l.
Qed.

Theorem screen_exact s a x : models a x -> (under s (highs a)=true <-> fits s x).
Proof.
 intros [_ A]. rewrite under_ok. unfold fits.
 split;intros H t;[rewrite <-A|rewrite A];apply H.
Qed.
Print Assumptions screen_exact.
