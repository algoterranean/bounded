import BranchPhysical3013
import FalseTape3013
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.NativeDynamic2957 ATG.PaperII.NativeStateSix2949
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.NativeSATCode
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "q" => num M 66
local notation "b" => num M 7
local notation "codeW" => embedWord2973 A nativeWord

-- Actual native full transition with the selected state-6 digit w.
-- No table metadata hypotheses: dest and all action columns are derived.
include P in
theorem branchFullStep3013(n T h i p0 p1 W F:A.α)(w:Nat)(hw:w<3)
    (hh:leP A h (A.succ n))(hp0:leP A p0 T)(hp1:leP A p1 T)
    (hrank:∀j:Nat,j<476→((M).bit (num M j) W↔nativeRankMarked2981.getD j false=true))
    (hs0:(M).bit (stateAtI M q b n T i (num M 6)) W)
    (hs1:(M).bit (stateAtI M q b n T (sc M i) (num M (branchDest3013 w))) W)
    (hi0:(M).bit (inputAtI M q b n T i h) W)
    (hi1:(M).bit (inputAtI M q b n T (sc M i) h) W)
    (hw0:(M).bit (headAtI M q b n T i A.zero p0) W)
    (hw1:(M).bit (headAtI M q b n T (sc M i) A.zero p1) W)
    (hheads:∀j,ltP A A.zero j→ltP A j (num M 5)→
      (M).bit (headAtI M q b n T i j A.zero) W∧
      (M).bit (headAtI M q b n T (sc M i) j A.zero) W)
    (hblanks:∀j p,ltP A A.zero j→ltP A j (num M 5)→leP A p T→
      pairAtI M W (cellAtI M q b n T i j p) A.zero∧
      pairAtI M W (cellAtI M q b n T (sc M i) j p) A.zero)
    (hreadzero:pairAtI M W (cellAtI M q b n T i A.zero p0) (num M w))
    (hmove:moveI M p0 p1 (num M ((branchActions3013 w).getD 6 0)))
    (hwrite:workUpdateI M q b n T i A.zero p0 (num M ((branchActions3013 w).getD 0 0)) W):
    Eval M (stepEnvI M q b n T i A.zero) (stringsI M codeW W F)
      (dynStep .decision (free 4) 0):=by
  apply (dynStepExact M q b n T i codeW W F).mpr
  have hq:leP A (num M 6) q:=numMono2965 A P 6 66 (by decide)
  have hqs:leP A (num M 6) (sc M q):=by
    rw [scEq3005 A P];exact le_trans A C _ _ _ hq (lt_le A _ _ (lt_self_succ A C _))
  have hnon:¬leP A q (num M 6):=fun he=>by have :=(numLe2981 A P _ _).mp he;omega
  have h1:oneA A=num M 1:=(zero_add A C _).symm
  have hhi:leP A h (sc M n):=(scEq3005 A P n).symm ▸ hh
  refine ⟨num M 6,hqs,hs0,?_,fun he=>False.elim (hnon he)⟩
  intro _
  obtain ⟨a,ha,haSym⟩:=inputActual3005 A P n h F hh
  have ha3:leP A (num M a) (num M 3):=numMono2965 A P _ _ (by omega)
  let r:=num M (branchIndex3013 a w)
  have hA(j:Nat)(hj:j<11):pairAtI M codeW
      (actionAtI M q b r (num M j)) (num M ((branchActions3013 w).getD j 0)):=
    branchAction3013 A P a w j ha hw hj
  have hread(j:Nat)(hj:0<j)(hj5:j<5):readI M q b n T i (num M j) A.zero W:=by
    have hpos:ltP A A.zero (num M j):=by
      obtain ⟨u,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hj)
      rw [numSucc2973 A P]
      exact succ_pos A C _
    have hlt:ltP A (num M j) (num M 5):=by
      rw [numSucc2973 A P 4]
      exact (lt_succ_le A C _ _).mpr (numMono2965 A P _ _ (by omega))
    exact ⟨A.zero,zero_le A C _,(hheads _ hpos hlt).1,(hblanks _ _ hpos hlt (zero_le A C _)).1⟩
  have hread0:readI M q b n T i (num M 0) (num M w) W:=⟨p0,hp0,hw0,hreadzero⟩
  have hw2:leP A (num M w) (num M 2):=numMono2965 A P _ _ (by omega)
  have hwcases:w=0∨w=1∨w=2:=by omega
  have hdest:leP A (num M (branchDest3013 w)) (sc M q):=by
    rw [show sc M q=num M 67 from rfl]
    exact numMono2965 A P _ _ (branchDestBound3013 w)
  refine ⟨h,hhi,hi0,num M a,ha3,haSym,num M w,hw2,A.zero,zero_le A C _,
    A.zero,zero_le A C _,A.zero,zero_le A C _,A.zero,zero_le A C _,
    ⟨hread0,hread 1 (by decide) (by decide),hread 2 (by decide) (by decide),
      hread 3 (by decide) (by decide),hread 4 (by decide) (by decide)⟩,?_⟩
  rw [branchScanNumeral3013 A P]
  refine ⟨⟨num M (branchDest3013 w),hdest,hs1,branchDestination3013 A P a w ha hw W hrank⟩,?_,?_⟩
  · refine ⟨oneA A,?_,?_,h,hhi,hi1,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩
    · rw [h1];exact numMono2965 A P 1 2 (by decide)
    · rw [h1]
      have hv:(branchActions3013 w).getD 5 0=1:=by
        rcases hwcases with rfl|rfl|rfl <;> rfl
      have hA5:=hA 5 (by decide)
      rw [hv] at hA5
      exact hA5
  · intro j hj hjlt
    have hj' : j≠num M 5:=hjlt.2
    obtain ⟨l,hl,rfl⟩:=finiteIndex2973 A P j 5 hj
    have hl':l<5:=Nat.lt_of_le_of_ne hl (fun he=>hj' (congrArg (num M) he))
    by_cases hz:l=0
    · subst l
      have wrBound:(branchActions3013 w).getD 0 0≤2:=by
        rcases hwcases with rfl|rfl|rfl <;> decide
      have mvBound:(branchActions3013 w).getD 6 0≤2:=by
        rcases hwcases with rfl|rfl|rfl <;> decide
      refine ⟨p0,hp0,hw0,p1,hp1,hw1,num M ((branchActions3013 w).getD 0 0),
        numMono2965 A P _ _ wrBound,hA 0 (by decide),
        num M ((branchActions3013 w).getD 6 0),numMono2965 A P _ _ mvBound,?_,hmove,hwrite⟩
      have hm:A.add (sc M (num M 5)) (num M 0)=num M 6:=by
        rw [show sc M (num M 5)=num M 6 from rfl]
        exact (C).add0 _
      change pairAtI M codeW (actionAtI M q b r (A.add (sc M (num M 5)) (num M 0))) _
      rw [hm];exact hA 6 (by decide)
    · have hpos:ltP A A.zero (num M l):=by
        obtain ⟨u,hu⟩:=Nat.exists_eq_succ_of_ne_zero hz
        rw [hu,numSucc2973 A P];exact succ_pos A C _
      have hlt:ltP A (num M l) (num M 5):=by
        rw [numSucc2973 A P 4];exact (lt_succ_le A C _ _).mpr (numMono2965 A P _ _ (by omega))
      obtain ⟨hh0,hh1⟩:=hheads _ hpos hlt
      refine ⟨A.zero,zero_le A C _,hh0,A.zero,zero_le A C _,hh1,A.zero,zero_le A C _,?_,
        oneA A,?_,?_,Or.inr (Or.inl ⟨rfl,rfl⟩),blankUpdate3005 A P n T i _ W
          (fun p hp=>hblanks _ p hpos hlt hp)⟩
      · have hv:(branchActions3013 w).getD l 0=0:=by
          have h:l=1∨l=2∨l=3∨l=4:=by omega
          rcases h with rfl|rfl|rfl|rfl <;> rcases hwcases with rfl|rfl|rfl <;> rfl
        have ha0:=hA l (by omega)
        rw [hv] at ha0
        exact ha0
      · rw [h1];exact numMono2965 A P 1 2 (by decide)
      · have hm:A.add (sc M (num M 5)) (num M l)=num M (6+l):=by
          rw [show sc M (num M 5)=num M 6 from rfl,←numAdd2973 A P]
        change pairAtI M codeW (actionAtI M q b r (A.add (sc M (num M 5)) (num M l))) _
        rw [hm,h1]
        have hv:(branchActions3013 w).getD (6+l) 0=1:=by
          have h:l=1∨l=2∨l=3∨l=4:=by omega
          rcases h with rfl|rfl|rfl|rfl <;> rcases hwcases with rfl|rfl|rfl <;> rfl
        have ha1:=hA (6+l) (by omega)
        rw [hv] at ha1
        exact ha1

#print axioms branchFullStep3013
end ATG.PAResearch.L2781
