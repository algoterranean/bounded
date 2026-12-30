import FourSlices3077
import SignEnd3077
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.NativeDynamic2957
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.NativeSATCode
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "q" => num M 66
local notation "b" => num M 7
local notation "codeW" => embedWord2973 A nativeWord
local notation "s3" => fun z=>sc M (sc M (sc M z))

-- All frames of an arbitrary internal unary literal, from sign through
-- strokes, terminator, rewind and return to clause parser, in one W.
structure LiteralFrames3077(n T x row j a W:A.α)(sat pos val:Bool) : Prop where
  sign0 : RowFrame3021 A P q b n T x W row (A.succ j) (num M (base (clauseMode3077 sat))) A.zero A.zero
  sign1 : RowFrame3021 A P q b n T x W (sc M row) (A.succ (A.succ j)) (num M (first (clauseMode3077 sat) 0)) A.zero A.zero
  sign2 : RowFrame3021 A P q b n T x W (sc M (sc M row)) (A.succ (A.succ (A.succ j))) (num M (second (clauseMode3077 sat) 1)) A.zero A.zero
  strokes : ∀k r:A.α,ltP A k (A.succ a)→ltP A r (num M 3)→∀(i:Nat),i<3→(r=num M i)→
    RowFrame3021 A P q b n T x W (A.add (s3 row) (strokeIndex3069 A P k r))
      (A.add (A.succ (s3 j)) (strokeIndex3069 A P k r))
      (num M ([base (literalMode3077 sat pos),first (literalMode3077 sat pos) 1,second (literalMode3077 sat pos) 2].getD i 0)) k A.zero
  end0 : RowFrame3021 A P q b n T x W (A.add (s3 row) (A.mul (num M 3) (A.succ a)))
      (A.succ (A.add (s3 j) (A.mul (num M 3) (A.succ a)))) (num M (base (literalMode3077 sat pos))) (A.succ a) A.zero
  end1 : RowFrame3021 A P q b n T x W (sc M (A.add (s3 row) (A.mul (num M 3) (A.succ a))))
      (A.succ (A.succ (A.add (s3 j) (A.mul (num M 3) (A.succ a))))) (num M (first (literalMode3077 sat pos) 1)) (A.succ a) A.zero
  end2 : RowFrame3021 A P q b n T x W (sc M (sc M (A.add (s3 row) (A.mul (num M 3) (A.succ a)))))
      (A.succ (A.succ (A.succ (A.add (s3 j) (A.mul (num M 3) (A.succ a)))))) (num M (second (literalMode3077 sat pos) 2)) (A.succ a) A.zero
  rewind : ∀k p, A.add k p=a→
      RowFrame3021 A P q b n T x W (A.add (s3 (A.add (s3 row) (A.mul (num M 3) (A.succ a)))) k)
        (A.succ (s3 (A.add (s3 j) (A.mul (num M 3) (A.succ a))))) (num M (rewindMode3077 (sat || (val==pos)))) p A.zero
  finish : RowFrame3021 A P q b n T x W (A.add (s3 (A.add (s3 row) (A.mul (num M 3) (A.succ a)))) (A.succ a))
      (A.succ (s3 (A.add (s3 j) (A.mul (num M 3) (A.succ a))))) (num M (base (clauseMode3077 (sat || (val==pos))))) A.zero A.zero

include P in
theorem strokeBefore3077(k r N:A.α)(hk:ltP A k N)(hr:ltP A r (num M 3)):
    ltP A (strokeIndex3069 A P k r) (A.mul (num M 3) N):=by
  unfold strokeIndex3069
  have h1:=add_lt_mono_left A C _ _ (A.mul (num M 3) k) hr
  have h2:=mul_mono_left A C _ _ (num M 3) ((succ_le_lt A C _ _).mpr hk)
  rw [(C).mulS] at h2
  exact lt_le_trans A C _ _ _ h1 h2

include P in
theorem literalGrid3077(n T x row j a:A.α)(sat pos val:Bool)
    (hfinal:leP A (A.add (s3 (A.add (s3 row) (A.mul (num M 3) (A.succ a)))) (A.succ a)) T):
    ∃W,Eval M (fun i=>num M (nativeStaticNums2981 i)) (fun j=>if j=0 then codeW else W) (staticFormula .decision)∧
      (∀u:Nat,u<476→((M).bit (num M u) W↔nativeRankMarked2981.getD u false=true))∧
      LiteralFrames3077 A P n T x row j a W sat pos val:=by
  let N:=A.succ a
  let S:=s3 row
  let J:=s3 j
  let E:=A.add S (A.mul (num M 3) N)
  let K:=A.add J (A.mul (num M 3) N)
  let R:=s3 E
  let H:=A.succ (s3 K)
  let m:=literalMode3077 sat pos
  let out:=sat || (val==pos)
  have step (z:A.α):ltP A z (sc M z):=by rw [scEq3005 A P];exact lt_self_succ A C _
  have b12:leP A S E:=add_ge_left A _ _
  have b23:leP A E R:=lt_le A _ _ (lt_trans A C _ _ _ (step E) (lt_trans A C _ _ _ (step (sc M E)) (step (sc M (sc M E)))))
  have bR:leP A R T:=le_trans A C _ _ _ (add_ge_left A _ _) hfinal
  have bE:leP A E T:=le_trans A C _ _ _ b23 bR
  have bS:leP A S T:=le_trans A C _ _ _ b12 bE
  obtain ⟨W0,hr0,_,s0,s1,s2,_⟩:=fourFrames3077 A P n T x row j A.zero (A.succ J) A.zero
    (base (clauseMode3077 sat)) (first (clauseMode3077 sat) 0) (second (clauseMode3077 sat) 1) (base m) bS
  obtain ⟨W1,_,_,_,strokes⟩:=strokeGrid3069 A P n T x (A.succ J) A.zero S m
  obtain ⟨W2,_,_,e0,e1,e2,_⟩:=fourFrames3077 A P n T x E K N H a
    (base m) (first m 1) (second m 2) (rewindMode3077 out) bR
  obtain ⟨W3,_,_,_,rew,tail⟩:=rewindAnyGrid3077 A P n T x H R a (rewindMode3077 out) (base (clauseMode3077 out))
  obtain ⟨W,hst,hr,l,c1,c2,r⟩:=fourSlices3077 A P n T S E R W0 W1 W2 W3 b12 b23 hr0
  refine ⟨W,hst,hr,?_⟩
  have hs2:ltP A (sc M (sc M row)) S:=step _
  have hs1:=lt_trans A C _ _ _ (step (sc M row)) hs2
  have hs0:=lt_trans A C _ _ _ (step row) hs1
  have ht(z:A.α)(h:ltP A z S):leP A z T:=le_trans A C _ _ _ (lt_le A _ _ h) bS
  have he2:ltP A (sc M (sc M E)) R:=step _
  have he1:=lt_trans A C _ _ _ (step (sc M E)) he2
  have he0:=lt_trans A C _ _ _ (step E) he1
  have ht2(z:A.α)(h:ltP A z R):leP A z T:=le_trans A C _ _ _ (lt_le A _ _ h) bR
  have hre(k:A.α)(hk:leP A k (A.succ a)):leP A (A.add R k) T:=
    le_trans A C _ _ _ (add_mono_left A C _ _ R hk) hfinal
  refine ⟨l _ _ _ _ _ _ (ht _ hs0) hs0 s0,l _ _ _ _ _ _ (ht _ hs1) hs1 s1,l _ _ _ _ _ _ (ht _ hs2) hs2 s2,?_,?_,?_,?_,?_,?_⟩
  · intro k rr hk hrr i hi he
    have hlt:ltP A (A.add S (strokeIndex3069 A P k rr)) E:=add_lt_mono_left A C _ _ S (strokeBefore3077 A P k rr N hk hrr)
    have hb:leP A (A.add S (strokeIndex3069 A P k rr)) T:=le_trans A C _ _ _ (lt_le A _ _ hlt) bE
    have f:=strokes k rr hrr hb i hi he
    rw [zero_add A C] at f
    exact c1 _ _ _ _ _ _ hb ⟨add_ge_left A _ _,hlt⟩ f
  · exact c2 _ _ _ _ _ _ bE ⟨le_refl A C _,he0⟩ e0
  · exact c2 _ _ _ _ _ _ (ht2 _ he1) ⟨lt_le A _ _ (step E),he1⟩ e1
  · exact c2 _ _ _ _ _ _ (ht2 _ he2) ⟨lt_le A _ _ (lt_trans A C _ _ _ (step E) (step (sc M E))),he2⟩ e2
  · intro k p hk
    have hk':leP A k a:=⟨p,hk⟩
    have hrow:=hre k (le_trans A C _ _ _ hk' (lt_le A _ _ (lt_self_succ A C _)))
    exact r _ _ _ _ _ _ hrow (add_ge_left A _ _) (rew k p hrow hk)
  · exact r _ _ _ _ _ _ hfinal (add_ge_left A _ _) (tail (A.succ a) hfinal (lt_self_succ A C _))

#print axioms strokeBefore3077
#print axioms literalGrid3077
end ATG.PAResearch.L2781
