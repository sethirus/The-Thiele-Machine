(* Schedules start with no shared load. A peak at floor i occurs in a
   suffix that never drops below i. A report may weaken either number.
   First find the reports forced on every schedule. Then construct one
   schedule by decreasing drops that incurs no other reports. *)
From Coq Require Import List Arith Lia.
Require Import Weave.
Import ListNotations.
Set Implicit Arguments.

(* The third argument lists every sum including the initial one. *)
Inductive walk : list nat -> list nat -> list nat -> Prop :=
| halt a b : walk [a] [b] [a+b]
| west a xs b ys z : walk xs (b::ys) z ->
    walk (a::xs) (b::ys) ((a+b)::z)
| east a xs b ys z : walk (a::xs) ys z ->
    walk (a::xs) (b::ys) ((a+b)::z).

Lemma flip x y z : walk x y z -> walk y x z.
Proof.
 induction 1;rewrite Nat.add_comm;[constructor|now apply east|now apply west].
Qed.

Definition high (x:list nat) i u := exists v, peak x i v /\ u<=v.
Lemma loosen x i v j u : high x i v -> j<=i -> u<=v -> high x j u.
Proof.
 intros (w&(p&z&->&M&L)&W) A B. exists w. split;[|lia].
 exists p,z. repeat split;auto. intros a H; specialize (L a H);lia.
Qed.
Lemma later a xs i u : high xs i u -> high (a::xs) i u.
Proof. intros (v&V&E). exists v;auto using tail_peak. Qed.
Lemma start a xs i : (forall r, In r (a::xs) -> i<=r) -> high (a::xs) i a.
Proof. intros H;exists a;split;[exists [],(a::xs);repeat split;auto;now left|lia]. Qed.

Lemma sum_min x y z : walk x y z -> forall i j,
 (forall r, In r x -> i<=r) -> (forall r, In r y -> j<=r) ->
 (forall r, In r z -> i+j<=r).
Proof.
 induction 1;intros i j X Y r [<-|M];try contradiction;
 try (apply Nat.add_le_mono;[apply X|apply Y];now left).
 - eapply IHwalk;[|exact Y|exact M]. intros t T. apply X;now right.
 - eapply IHwalk;[exact X| |exact M]. intros t T. apply Y;now right.
Qed.

Lemma solo x y z : walk x y z -> forall i u, peak x i u -> high z i u.
Proof.
 induction 1;intros i u L; destruct (lower_peak L) as [P|[-> M]].
 - destruct (member P).
 - eapply loosen;[apply (start (a:=a+b) (xs:=[]) (i:=i))| |];try lia.
   intros r [<-|[]];specialize (M a (or_introl eq_refl));lia.
 - now apply later,IHwalk.
 - eapply loosen with (i:=i) (v:=a+b);try lia. apply start.
   replace i with (i+0) by lia. eapply sum_min;[apply west; eassumption|exact M|intros;lia].
 - apply later,IHwalk. now apply tail_peak.
 - eapply loosen with (i:=i) (v:=a+b);try lia. apply start.
   replace i with (i+0) by lia. eapply sum_min;[apply east; eassumption|exact M|intros;lia].
Qed.

Lemma anchored : forall x y z, walk x y z -> forall i j v,
 (forall r, In r x -> i<=r) -> peak y j v -> high z (i+j) (i+v).
Proof.
 induction 1;intros i j v A P.
 - destruct (lower_peak P) as [Q|[-> B]];[destruct (member Q)|].
   specialize (A a (or_introl eq_refl));specialize (B b (or_introl eq_refl)).
   eapply loosen with (i:=i+j) (v:=a+b);try lia. apply start. intros t [<-|[]];lia.
 - apply later,IHwalk;[|assumption]. intros t HH;apply A;now right.
 - destruct (lower_peak P) as [Q|[-> B]];[apply later;now apply IHwalk|].
   eapply loosen with (i:=i+j) (v:=a+b);[|lia|specialize (A a (or_introl eq_refl));lia].
   apply start;eapply sum_min;[apply east;eassumption|exact A|exact B].
Qed.

(* Whichever peak comes later, the other floor is already owed. *)
Lemma pair x y z : walk x y z -> forall i u j v,
  peak x i u -> peak y j v -> high z (i+j) (min (u+j) (i+v)).
Proof.
 induction 1;intros i u j v X Y.
 - destruct (lower_peak X) as [K|[-> A]];[destruct (member K)|].
   destruct (lower_peak Y) as [K|[-> B]];[destruct (member K)|].
   specialize (A a (or_introl eq_refl));specialize (B b (or_introl eq_refl)).
   eapply loosen with (i:=i+j) (v:=a+b);try lia. apply start. intros t [<-|[]];lia.
 - destruct (lower_peak X) as [P|[-> A]];[apply later;now apply IHwalk|].
   destruct (lower_peak Y) as [Q|[-> B]].
   + (* The first side is already above its floor. *)
     apply later. eapply loosen with (i:=i+j) (v:=i+v);[|lia|lia].
     eapply anchored;[eassumption| |exact Y]. intros t HH;apply A;now right.
   + eapply loosen with (i:=i+j) (v:=a+b);[|lia|specialize (A a (or_introl eq_refl));lia].
     apply start. eapply sum_min;[apply west;eassumption|exact A|exact B].
 - destruct (lower_peak Y) as [P|[-> B]];[apply later;now apply IHwalk|].
   destruct (lower_peak X) as [Q|[-> A]].
   + apply later. rewrite Nat.add_comm. eapply loosen with (i:=j+i) (v:=j+u);[|lia|lia].
     eapply anchored;[apply flip;eassumption| |exact X]. intros t HH;apply B;now right.
   + eapply loosen with (i:=i+j) (v:=a+b);[|lia|specialize (B b (or_introl eq_refl));lia].
     apply start. eapply sum_min;[apply east;eassumption|exact A|exact B].
Qed.

(* The three ways a suffix peak can be compulsory. *)
Inductive bill (x y:list nat) : nat -> nat -> Prop :=
| aloneL i u k t : peak x i u -> k<=i -> t<=u -> bill x y k t
| aloneR j v k t : peak y j v -> k<=j -> t<=v -> bill x y k t
| joined i u j v k t : peak x i u -> peak y j v ->
    k<=i+j -> t<=u+j -> t<=i+v -> bill x y k t.

Lemma turn x y i u : bill x y i u -> bill y x i u.
Proof.
 induction 1;[eapply aloneR|eapply aloneL|eapply joined];eauto;lia.
Qed.
Lemma due x y z : walk x y z -> forall k t, bill x y k t -> high z k t.
Proof.
 intros W k t H. destruct H.
 - eapply loosen;[eapply solo; eassumption|lia|lia].
 - eapply loosen;[eapply solo;[apply flip;exact W|eassumption]|lia|lia].
 - eapply loosen;[eapply pair;eassumption|lia|lia].
Qed.

Definition priced (x y z:list nat) := forall i u, peak z i u -> bill x y i u.
Definition edge (x:list nat) a d :=
  a=0 \/ high x a (a+d).
Definition tail_of x y := exists p:list nat, y=p++x.
Definition low a xs := forall r:nat, In r xs -> a<=r.
Definition ceiling h xs := forall r:nat, In r xs -> r<=h.

Lemma past x y i t : tail_of x y -> peak x i t -> peak y i t.
Proof.
 intros [q ->] (p&z&->&M&L). exists (q++p),z. now rewrite app_assoc.
Qed.
Lemma head_sum a xs b ys z :
 walk (a::xs) (b::ys) z -> In (a+b) z.
Proof. inversion 1;subst;now left. Qed.
Lemma extend p a xs b ys z :
 walk (a::xs) (b::ys) z ->
 walk (p++a::xs) (b::ys) (map (fun c=>c+b) p++z).
Proof. induction p; simpl; auto using west. Qed.
Lemma bound_prefix p z h a b k t :
 ceiling h p -> In (a+b) z ->
 peak (map (fun c=>c+b) p++z) k t ->
 peak z k t \/ (k<=a+b /\ t<=h+b).
Proof.
 induction p as [|c p IH];simpl;[auto|]. intros C Z P.
 destruct (lower_peak P) as [Q|[-> L]].
 - apply IH;auto. intros u U. apply C;now right.
 - right;split;[apply L;right;apply in_or_app;auto|].
   apply Nat.add_le_mono_r,C;now left.
Qed.
Lemma uphill X Y p a xs b ys z h d :
 peak X a h -> ceiling h p -> edge Y b d -> h<=a+d ->
 walk (a::xs) (b::ys) z -> priced X Y z ->
 priced X Y (map (fun c=>c+b) p++z).
Proof.
 intros A C E D W Q k t P.
 destruct (@bound_prefix p z h a b k t C (head_sum W) P) as [B|[L T]];[apply Q;assumption|].
 destruct E as [->|(v&V&I)].
 - eapply aloneL;[exact A|lia|lia].
 - eapply joined;[exact A|exact V|lia|lia|lia].
Qed.

(* One block from the present floor to the valley following a maximum.
   Either occurrence may be chosen when there are ties. *)
Definition block X a xs d p h v ys :=
  a::xs = p ++ v::ys /\ p<>[] /\ In h xs /\ peak X v h /\
  ceiling h (a::xs) /\ low v (v::ys) /\ a<=v /\ d=h-v /\
  tail_of (v::ys) X.
Definition next X a xs d :=
 (xs=[] /\ d=0 /\ peak X a a) \/
 exists p h v ys, block X a xs d p h v ys.

Lemma pick_max (xs:list nat) : xs<>[] ->
 exists p h q, xs=p++h::q /\ ceiling h xs.
Proof.
 induction xs as [|a xs IH];[tauto|]. intros _.
 destruct xs as [|b xs].
 - exists [],a,[];split;[auto|intros r [<-|[]];lia].
 - destruct (IH ltac:(discriminate)) as (p&h&q&E&C).
   destruct (le_dec a h).
   + exists (a::p),h,q. split;[simpl;now rewrite <- E|].
     intros r [<-|R];auto.
   + exists [],a,(b::xs). split;[auto|].
     intros r [<-|R];[lia|specialize (C r R);lia].
Qed.
Lemma choose X a xs : tail_of (a::xs) X -> low a (a::xs) ->
 exists d, next X a xs d.
Proof.
 intros T L. destruct (list_eq_dec Nat.eq_dec xs []) as [->|B].
 - exists 0. left. split;auto. split;auto. eapply past;[exact T|].
   exists [],[a]. split;[auto|]. split;[now left|intros r [<-|[]];lia].
 - destruct (@pick_max xs B) as (p&h&q&->&M).
   destruct (@minimize (h::q) ltac:(discriminate)) as (u&v&ys&E&V).
   assert (I: In v (h::q)) by (rewrite E;apply in_or_app;right;now left).
   assert (A:In h (p++h::q)) by (apply in_or_app;right;now left).
   assert (D:In v (p++h::q)) by (apply in_or_app;auto).
   exists (h-v). right. exists (a::p++u),h,v,ys.
   unfold block. split;[simpl;rewrite E,app_assoc;auto|].
   split;[discriminate|]. split;[exact A|]. split.
   + eapply past;[exact T|]. exists (a::p),(h::q). simpl. auto.
   + split.
     * intros r [<-|R];[apply L;now right|apply M;auto].
     * split;[intros r R;apply V;rewrite E;apply in_or_app;auto|].
       split;[apply L;now right|]. split;auto.
       destruct T as [t ->]. exists (t++a::p++u). rewrite E,<-app_assoc. simpl. now rewrite app_assoc.
Qed.
Lemma next_le X a xs d h :
 next X a xs d -> ceiling h (a::xs) -> a+d<=h.
Proof.
 intros [[-> [-> _]]|(p&u&v&ys&E&N&I&P&C&L&A&->&T)] H.
 - specialize (H a (or_introl eq_refl));lia.
 - (* The high must actually occur in this unfinished part. *)
   pose proof (H a (or_introl eq_refl)). specialize (H u (or_intror I)). lia.
Qed.

Lemma relax X a d e : edge X a d -> e<=d -> edge X a e.
Proof.
 intros [A|H] E;[now left|right]. eapply loosen;[exact H|lia|lia].
Qed.
Definition works X Y x y := exists z, walk x y z /\ priced X Y z.
Lemma transpose X Y x y : works X Y x y -> works Y X y x.
Proof.
 intros (z&W&P). exists z. split;[now apply flip|].
 intros i t Q;apply turn;auto.
Qed.
Definition build n := forall X Y a xs b ys d e,
 length xs + length ys <= n ->
 next X a xs d -> next Y b ys e ->
 edge X a (max d e) -> edge Y b (max d e) ->
 works X Y (a::xs) (b::ys).

Lemma take_block n X Y a xs b ys d e p h v zs :
 build n -> length xs + length ys <= S n ->
 block X a xs d p h v zs -> next Y b ys e ->
 e<=d -> edge Y b d -> works X Y (a::xs) (b::ys).
Proof.
 intros IH N (E&B&I&A&C&L&M&D&T) J G F.
 destruct (choose T L) as [f H].
 assert (K:ceiling h (v::zs)).
 { intros t U. apply C;rewrite E;apply in_or_app;auto. }
 assert (R:v+f<=h) by (eapply next_le;eassumption).
 assert (Z:length zs+length ys<=n).
 { pose proof (f_equal (@length nat) E) as R'. rewrite app_length in R'.
   destruct p;simpl in *;[tauto|lia]. }
 destruct (IH X Y v zs b ys f e Z H J) as (z&W&P).
 - right;exists h;split;[exact A|]. specialize (K v (or_introl eq_refl));lia.
 - eapply relax;[exact F|lia].
 - rewrite E. exists (map (fun t=>t+b) p++z). split;[now apply extend|].
   eapply uphill;[exact A| |exact F|lia|exact W|exact P].
   intros t U;apply C;rewrite E;apply in_or_app;auto.
Qed.
Lemma finish X Y a b : peak X a a -> peak Y b b -> works X Y [a] [b].
Proof.
 intros A B. exists [a+b]. split;[constructor|]. intros k t P.
 destruct (lower_peak P) as [Q|[-> L]];[destruct (member Q)|].
 eapply joined;[exact A|exact B|apply L;now left|lia|lia].
Qed.
Lemma merge n : build n.
Proof.
 induction n as [|n IH];unfold build;intros X Y a xs b ys d e N L R A B.
 - destruct xs,ys;simpl in N;try lia.
   destruct L as [[_ [_ L]]|(?&?&?&?&_&_&I&_)];[|contradiction].
   destruct R as [[_ [_ R]]|(?&?&?&?&_&_&I&_)];[now apply finish|contradiction].
 - destruct L as [[-> [-> L]]|(p&h&v&zs&L)];
     destruct R as [[-> [-> R]]|(q&i&w&ts&R)].
   + now apply finish.
   + apply transpose. eapply take_block;[exact IH|simpl in *;lia|exact R|left;auto|lia|exact A].
   + eapply take_block;[exact IH|exact N|exact L|left;auto|lia|now rewrite Nat.max_0_r in B].
   + destruct (le_dec e d).
     * eapply take_block;[exact IH|exact N|exact L|right;eauto 8|assumption|].
       now rewrite Nat.max_l in B.
     * apply transpose. eapply take_block;[exact IH|lia|exact R|right;eauto 8|lia|].
       rewrite Nat.max_r in A;[assumption|lia].
Qed.

Theorem one_walk xs ys :
 exists z, walk (0::xs) (0::ys) z /\
   forall i u, high z i u <-> bill (0::xs) (0::ys) i u.
Proof.
 assert (K:forall x, exists d, next (0::x) 0 x d).
 { intro x;apply choose;[exists [];auto|unfold low;intros;lia]. }
 destruct (K xs) as (d&L). destruct (K ys) as (e&R).
 destruct (@merge (length xs+length ys) _ _ _ _ _ _ _ _ (le_n _) L R)
 as (z&W&Z);[now left|now left|].
 exists z; split;[exact W|]. intros i u;split;[|eapply due;exact W].
 intros (v&P&G). specialize (Z i v P). destruct Z.
 - eapply aloneL;[eassumption|lia|lia].
 - eapply aloneR;[eassumption|lia|lia].
 - eapply joined;[eassumption|eassumption|lia|lia|lia].
Qed.
Print Assumptions one_walk.
