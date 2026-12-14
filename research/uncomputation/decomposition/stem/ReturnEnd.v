From Coq Require Import Arith List Bool Lia.
Require Import ch22_toll Projection Layout Track Mixed LongLayout Stranded TripCut
 StepProof Jump Unfold StripLock Double.
Import ListNotations.
Lemma return_board C u : back 5 C u -> tidy 5 C -> length C+load u<=8 ->
 forall X,NoDup X -> sameb X (C++strip 100 u) ->
 exists ms Y,gplay laid 8 X ms 0 Y /\ ~up Y.
Proof.
 intro G. induction G as [C u Z _|C u m B step size R IH|C u v tick size R IH];
   intros T L X N I.
 - exists [],X;split;[constructor|].
   intros (x&H&K). apply I,in_app_iff in H. destruct H as [H|H].
   + pose proof (small x (proj2 T _ H));lia.
   + pose proof (strip_length 100 u) as len;rewrite Z in len.
     apply length_zero_iff_nil in len;rewrite len in H;contradiction.
 - destruct (tree_in_layout _ _ _ _ _ _ step T N I size) as (Y&P&J).
   destruct (advance _ _ _ _ step T ltac:(lia)) as [good _].
   destruct (IH good size Y (gmstep_nodup _ _ _ _ _ _ P N) J) as (ns&Z&Q&endZ).
   exists (m::ns),Z;split;[eapply gplay_cons with (w:=0) (M:=0);eassumption|auto].
 - destruct ((stem_in_layout (cap:=8)) _ _ _ _ tick T N I size) as (m&Y&P&J).
   destruct (IH T size Y (gmstep_nodup _ _ _ _ _ _ P N) J) as (ns&Z&Q&endZ).
   exists (m::ns),Z;split;[eapply gplay_cons with (w:=0) (M:=0);eassumption|auto].
Qed.
Lemma final_space h C u k D v :
 moves h C u k D v -> tidy h C -> length C+load u<=h+2 ->
 tidy h D /\ length D+load v<=h+2.
Proof.
 intro G. induction G as [|C u m B j r D v step size rest IH| |];intros T L;auto.
 apply IH;auto. eapply TwoGuards.tidy_run;[|exact T].
 eapply gplay_cons with (w:=j) (M:=0);[exact step|constructor].
Qed.

Theorem no_long_trip n : 39<=n -> ~round 5 n.
Proof.
 intros lengthN (a&w&C&k&D&v&G&R&M&budget&target&home).
 assert (empty:tidy 5 []) by (split;[constructor|intros x []]).
 destruct (tree_first _ _ _ _ G empty (Nat.le_0_l _) [] (NoDup_nil _) (sameb_refl []))
   as (X&P&I).
 pose proof (TwoGuards.tidy_run _ _ _ _ _ _ G empty) as good.
 pose proof (LastPennyFloor.segment_end_space _ _ _ _ _ _ G (Nat.le_0_l _)) as size.
 destruct (put_on_board _ _ _ _ _ M good ltac:(rewrite empty_load;lia)
   X (gplay_nodup _ _ _ _ _ _ P (NoDup_nil _))
   ltac:(rewrite strip_empty,app_nil_r;exact I)) as (b&z&Y&Q&Z&J).
 pose proof (FastConstruction.gjoin _ _ _ _ _ _ _ _ _ P Q) as both.
 pose proof (line_length _ _ _ _ _ _ M) as len;rewrite repeat_length in len.
 assert (last:In (100+length v-1) Y).
 { apply J,in_or_app;right. exact (strip_top _ 100 _ target ltac:(intro E;rewrite E in len;simpl in len;lia)). }
 assert (upper:100+length v-1<146).
 { destruct (le_dec 146 (100+length v-1));[|lia].
   destruct (climbed _ l _ _ _ both last) as (ns&r&B&run&cost&hit).
   destruct (folded47 _ _ _ run hit) as (ys&j&F&play&bound&high).
   exfalso. refine (avoided layer _ _ none [] ys j F play (Nat.le_0_l _) 0 ltac:(lia) Jump.bottom high).
   - intros [|[|[|i]]] H;[exact stable0|exact stable1|exact stable2|lia].
   - intros [|[|i]] H;[exact discard0|exact discard1|lia]. }
 destruct (final_space _ _ _ _ _ _ M good ltac:(rewrite empty_load;lia)) as (clean&room).
 destruct (return_board _ _ home clean ltac:(lia) Y (gplay_nodup _ _ _ _ _ _ both (NoDup_nil _)) J)
  as (xs&U&run&no).
 exact (no (strip_return_blocked _ _ _ (100+length v-1) both ltac:(lia) ltac:(lia) last xs U run)).
Qed.
Lemma fall h : 5<=h -> forall n,44<=h+n -> ~round h n.
Proof.
 intro T. induction T as [|h T IH];intros n A H.
 - exact (no_long_trip n ltac:(lia) H).
 - apply (IH (S n) ltac:(lia)). exact (cut_trip h n T A H).
Qed.
Print Assumptions fall.
