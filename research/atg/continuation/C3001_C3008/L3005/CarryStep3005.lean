import CarryLocal3005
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

include P in
theorem carryFullStep3005(n T x h i k W F:A.α)
    (hh:leP A h (A.succ n))(hk:ltP A k n)(hT:leP A (A.succ (A.succ k)) T)(hx:(M).bit k x)
    (hrank:∀j:Nat,j<476→((M).bit (num M j) W↔nativeRankMarked2981.getD j false=true))
    (hf:CarryFields3005 A P n T x h i k W):
    Eval M (stepEnvI M q b n T i A.zero) (stringsI M codeW W F)
      (dynStep .decision (free 4) 0):=by
  obtain ⟨hs0,hs1,hi0,hi1,hw0,hw1,hheads,hblanks,ht0,ht1⟩:=hf
  apply (dynStepExact M q b n T i codeW W F).mpr
  have hq:leP A (num M 6) q:=numMono2965 A P 6 66 (by decide)
  have hqs:leP A (num M 6) (sc M q):=by
    rw [scEq3005 A P];exact le_trans A C _ _ _ hq (lt_le A _ _ (lt_self_succ A C _))
  have hnon:¬leP A q (num M 6):=fun he=>by have :=(numLe2981 A P _ _).mp he;omega
  have h1:oneA A=num M 1:=(zero_add A C _).symm
  have h0T:leP A (A.succ k) T:=le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C _)) hT
  have hhi:leP A h (sc M n):=(scEq3005 A P n).symm ▸ hh
  refine ⟨num M 6,hqs,hs0,?_,fun he=>False.elim (hnon he)⟩
  intro _
  obtain ⟨a,ha,haSym⟩:=inputActual3005 A P n h F hh
  have ha3:leP A (num M a) (num M 3):=numMono2965 A P _ _ (by omega)
  let r:=num M (carryIndex3005 a)
  have hA(j:Nat)(hj:j<11):pairAtI M codeW
      (actionAtI M q b r (num M j)) (num M ([1,0,0,0,0,1,2,1,1,1,1].getD j 0)):=
    carryAction3005 A P a j ha hj
  have hread(j:Nat)(hj:0<j)(hj5:j<5):readI M q b n T i (num M j) A.zero W:=by
    have hpos:ltP A A.zero (num M j):=by
      obtain ⟨u,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hj)
      rw [numSucc2973 A P]
      exact succ_pos A C _
    have hlt:ltP A (num M j) (num M 5):=by
      rw [numSucc2973 A P 4]
      exact (lt_succ_le A C _ _).mpr (numMono2965 A P _ _ (by omega))
    exact ⟨A.zero,zero_le A C _,(hheads _ hpos hlt).1,(hblanks _ _ hpos hlt (zero_le A C _)).1⟩
  have hread0:readI M q b n T i (num M 0) (num M 2) W:=
    ⟨A.succ k,h0T,hw0,carryZeroRead3005 A P n T x i k W hk h0T hx ht0⟩
  refine ⟨h,hhi,hi0,num M a,ha3,haSym,num M 2,le_refl A C _,A.zero,zero_le A C _,
    A.zero,zero_le A C _,A.zero,zero_le A C _,A.zero,zero_le A C _,
    ⟨hread0,hread 1 (by decide) (by decide),hread 2 (by decide) (by decide),
      hread 3 (by decide) (by decide),hread 4 (by decide) (by decide)⟩,?_⟩
  rw [carryScanNumeral3005 A P]
  refine ⟨⟨num M 6,hqs,hs1,carryDestination3005 A P a ha W hrank⟩,?_,?_⟩
  · refine ⟨oneA A,?_,?_,h,hhi,hi1,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩
    · rw [h1];exact numMono2965 A P 1 2 (by decide)
    · rw [h1];exact hA 5 (by decide)
  · intro j hj hjlt
    have hj' : j≠num M 5:=hjlt.2
    obtain ⟨l,hl,rfl⟩:=finiteIndex2973 A P j 5 hj
    have hl':l<5:=Nat.lt_of_le_of_ne hl (fun he=>hj' (congrArg (num M) he))
    by_cases hz:l=0
    · subst l
      refine ⟨A.succ k,h0T,hw0,A.succ (A.succ k),hT,hw1,oneA A,?_,?_,
        num M 2,le_refl A C _,?_,Or.inr (Or.inr ⟨rfl,(scEq3005 A P _).symm⟩),
        carryTrueWork2957 A P q b n T i x k W hk ht0 ht1⟩
      · rw [h1];exact numMono2965 A P 1 2 (by decide)
      · rw [h1];exact hA 0 (by decide)
      · have hm:A.add (sc M (num M 5)) (num M 0)=num M 6:=by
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
      · have hv:[1,0,0,0,0,1,2,1,1,1,1].getD l 0=0:=by
          have h:l=1∨l=2∨l=3∨l=4:=by omega
          rcases h with rfl|rfl|rfl|rfl <;> rfl
        have ha0:=hA l (by omega)
        rw [hv] at ha0
        exact ha0
      · rw [h1];exact numMono2965 A P 1 2 (by decide)
      · have hm:A.add (sc M (num M 5)) (num M l)=num M (6+l):=by
          rw [show sc M (num M 5)=num M 6 from rfl,←numAdd2973 A P]
        change pairAtI M codeW (actionAtI M q b r (A.add (sc M (num M 5)) (num M l))) _
        rw [hm,h1]
        have hv:[1,0,0,0,0,1,2,1,1,1,1].getD (6+l) 0=1:=by
          have h:l=1∨l=2∨l=3∨l=4:=by omega
          rcases h with rfl|rfl|rfl|rfl <;> rfl
        have ha1:=hA (6+l) (by omega)
        rw [hv] at ha1
        exact ha1

#print axioms carryFullStep3005
end ATG.PAResearch.L2781
