import StrokeGrid3069
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.NativeDynamic2957
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.NativeSATCode
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "q" => num M 66
local notation "b" => num M 7
local notation "codeW" => embedWord2973 A nativeWord
local notation "three" => num M 3

theorem strokeFinish3069(m w:Nat)(hm:4≤m)(hm8:m<8):
    tokenFinish m 4 w=⟨base m,2,w,2⟩:=by
  unfold tokenFinish
  simp [show ¬m<2 by omega,show ¬m<4 by omega]

include P in
theorem phaseSucc3069(j:A.α)(r:Nat):
    A.succ (strokeIndex3069 A P j (num M r))=strokeIndex3069 A P j (num M (r+1)):=by
  unfold strokeIndex3069
  rw [show num M (r+1)=A.succ (num M r) from numSucc2973 A P r,(C).addS]

include P in
theorem phaseNext3069(j:A.α):
    A.succ (strokeIndex3069 A P j (num M 2))=strokeIndex3069 A P (A.succ j) A.zero:=by
  unfold strokeIndex3069
  rw [(C).add0,(C).mulS]
  rw [show three=A.succ (num M 2) from numSucc2973 A P 2,(C).addS]

include P in
theorem threeBase3069(j:A.α):strokeIndex3069 A P j A.zero=A.mul three j:=(C).add0 _

-- For every internal stroke index k<N, three actual raw input bits
-- form token 100. Physical time, input and assignment head room are
-- stated explicitly, without a host-side iteration or standard N.
include P in
theorem strokeRun3069(n T x j0 p0 start N F:A.α)(m:Nat)(hm:4≤m)(hm8:m<8)(hn:leP A n T)
    (hfinal:leP A (A.add start (A.mul three N)) T)
    (hroom:∀k,ltP A k N→
      ltP A (A.succ (A.succ (A.add j0 (A.mul three k)))) n∧
      leP A (A.succ (A.add p0 k)) T)
    (hraw:∀k,ltP A k N→
      (M).bit (A.add j0 (A.mul three k)) F∧
      ¬(M).bit (A.succ (A.add j0 (A.mul three k))) F∧
      ¬(M).bit (A.succ (A.succ (A.add j0 (A.mul three k)))) F):
    ∃W,Eval M (fun i=>num M (nativeStaticNums2981 i)) (fun j=>if j=0 then codeW else W) (staticFormula .decision)∧
      (∀k,ltP A k N→
        let row:=A.add start (A.mul three k)
        Eval M (stepEnvI M q b n T row A.zero) (stringsI M codeW W F) (dynStep .decision (free 4) 0)∧
        Eval M (stepEnvI M q b n T (sc M row) A.zero) (stringsI M codeW W F) (dynStep .decision (free 4) 0)∧
        Eval M (stepEnvI M q b n T (sc M (sc M row)) A.zero) (stringsI M codeW W F) (dynStep .decision (free 4) 0))∧
      RowFrame3021 A P q b n T x W (A.add start (A.mul three N)) (A.add (A.succ j0) (A.mul three N))
        (num M (base m)) (A.add p0 N) A.zero:=by
  obtain ⟨W,_,hstatic,hrank,hframes⟩:=strokeGrid3069 A P n T x (A.succ j0) p0 start m
  have hr0:ltP A A.zero three:=by rw [numSucc2973 A P 2];exact succ_pos A C _
  have hr1:ltP A (num M 1) three:=by rw [numSucc2973 A P 2];exact (lt_succ_le A C _ _).mpr (numMono2965 A P 1 2 (by decide))
  have hr2:ltP A (num M 2) three:=by rw [numSucc2973 A P 2];exact lt_self_succ A C _
  have hfN:leP A (A.add start (strokeIndex3069 A P N A.zero)) T:=by rw [threeBase3069 A P];exact hfinal
  have fN:=hframes N A.zero hr0 hfN 0 (by decide) rfl
  rw [threeBase3069 A P] at fN
  refine ⟨W,hstatic,?_,fN⟩
  intro k hk
  dsimp only
  let row:=A.add start (A.mul three k)
  let j:=A.add j0 (A.mul three k)
  let p:=A.add p0 k
  obtain ⟨hj,hp⟩:=hroom k hk
  obtain ⟨hb0,hb1,hb2⟩:=hraw k hk
  have hkN:leP A (A.succ k) N:=(succ_le_lt A C _ _).mpr hk
  have hmN:=mul_mono_left A C _ _ three hkN
  have hrow3:leP A (A.add start (strokeIndex3069 A P (A.succ k) A.zero)) T:=by
    rw [threeBase3069 A P]
    exact le_trans A C _ _ _ (add_mono_left A C _ _ start hmN) hfinal
  have e0:strokeIndex3069 A P k A.zero=A.mul three k:=threeBase3069 A P k
  have e1:A.add start (strokeIndex3069 A P k (num M 1))=sc M row:=by
    rw [←phaseSucc3069 A P k 0]
    change A.add start (A.succ (strokeIndex3069 A P k A.zero))=sc M row
    rw [e0,scEq3005 A P,(C).addS]
  have e2:A.add start (strokeIndex3069 A P k (num M 2))=sc M (sc M row):=by
    rw [←phaseSucc3069 A P k 1,(C).addS,←scEq3005 A P,e1]
  have e3:A.add start (strokeIndex3069 A P (A.succ k) A.zero)=sc M (sc M (sc M row)):=by
    rw [←phaseNext3069 A P,(C).addS,←scEq3005 A P,e2]
  have hp3:leP A (sc M (sc M (sc M row))) T:=e3 ▸ hrow3
  have hnextrow(z:A.α)(hz:leP A (sc M z) T):leP A z T:=by
    rw [scEq3005 A P] at hz
    exact le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C _)) hz
  have hrow2:=hnextrow _ hp3
  have hrow1:=hnextrow _ hrow2
  have hrow0:=hnextrow _ hrow1
  have f0:=hframes k A.zero hr0 (by rw [e0];exact hrow0) 0 (by decide) rfl
  have f1:=hframes k (num M 1) hr1 (e1.symm ▸ hrow1) 1 (by decide) rfl
  have f2:=hframes k (num M 2) hr2 (e2.symm ▸ hrow2) 2 (by decide) rfl
  have f3:=hframes (A.succ k) A.zero hr0 hrow3 0 (by decide) rfl
  have hi0:A.add (A.succ j0) (strokeIndex3069 A P k A.zero)=A.succ j:=by rw [e0,succ_add A C]
  have hi1:A.add (A.succ j0) (strokeIndex3069 A P k (num M 1))=A.succ (A.succ j):=by
    rw [←phaseSucc3069 A P k 0,(C).addS]
    change A.succ (A.add (A.succ j0) (strokeIndex3069 A P k A.zero))=_
    rw [hi0]
  have hi2:A.add (A.succ j0) (strokeIndex3069 A P k (num M 2))=A.succ (A.succ (A.succ j)):=by
    rw [←phaseSucc3069 A P k 1,(C).addS,hi1]
  have hi3:A.add (A.succ j0) (strokeIndex3069 A P (A.succ k) A.zero)=A.succ (A.succ (A.succ (A.succ j))):=by
    rw [←phaseNext3069 A P,(C).addS,hi2]
  rw [hi0,e0] at f0
  rw [hi1,e1] at f1
  rw [hi2,e2] at f2
  rw [hi3,e3,(C).addS] at f3
  have hp0':leP A p T:=le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C _)) hp
  obtain ⟨w0,hw0,hpair⟩:=tapeZeroValid2997 A P q b n T x W row A.zero p hp0'
    (frameTape3021 A P q b n T x W row _ _ _ _ f0)
  obtain ⟨w,hw,he⟩:=finiteIndex2973 A P w0 2 hw0
  rw [he] at hpair
  have ht:=strokeFinish3069 m w hm hm8
  have hhn:leP A (A.succ (A.succ (A.succ (A.succ j)))) (A.succ n):=by
    have hx:leP A (A.succ (A.succ (A.succ j))) n:=(succ_le_lt A C _ _).mpr hj
    obtain ⟨u,hu⟩:=hx;exact ⟨u,by rw [succ_add A C,hu]⟩
  refine tokenRead3037 A P n T x row j p (A.succ p) (A.succ (A.succ (A.succ (A.succ j)))) A.zero W F
    m 1 0 0 w hm8 (by decide) (by decide) (by decide) (by omega) hn hj hp0' hp hhn
    (Or.inr ⟨rfl,hb0⟩) (Or.inl ⟨rfl,hb1⟩) (Or.inl ⟨rfl,hb2⟩) hrank f0 f1 f2 ?_ hpair ?_ ?_
  · rw [ht];exact f3
  · rw [ht];exact dataRight3037 A P n _ hj
  · rw [ht];exact Or.inr (Or.inr ⟨rfl,(scEq3005 A P p).symm⟩)

#print axioms strokeFinish3069
#print axioms phaseSucc3069
#print axioms phaseNext3069
#print axioms threeBase3069
#print axioms strokeRun3069
end ATG.PAResearch.L2781
