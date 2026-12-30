import StrokeFormula3069
import FrameExtract3021
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.NativeDynamic2957
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.NativeSATCode
open Arithmetic (feval)
set_option maxHeartbeats 5000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "q" => num M 66
local notation "b" => num M 7
local notation "codeW" => embedWord2973 A nativeWord

noncomputable def strokeIndex3069(j r:A.α):A.α:=A.add (A.mul (num M 3) j) r
include P in
theorem strokeIndexInj3069(j r j' r':A.α)(hr:ltP A r (num M 3))(hr':ltP A r' (num M 3))
    (he:strokeIndex3069 A P j r=strokeIndex3069 A P j' r'):j=j'∧r=r':=by
  unfold strokeIndex3069 at he
  rw [mul_comm A C (num M 3) j,mul_comm A C (num M 3) j'] at he
  have he':rowAddr2965 A A.zero (num M 3) j r=rowAddr2965 A A.zero (num M 3) j' r':=by
    unfold rowAddr2965;rw [zero_add A C,zero_add A C];exact he
  exact rowAddrInject2965 A P _ _ _ _ _ _ hr hr' he'

-- One actual marked W containing every phase of every unary-name
-- stroke. No leaf of the row rule depends on external finite index.
include P in
theorem strokeGrid3069(n T x h0 p0 start:A.α)(m:Nat):
    ∃W,(M).length W=A.succ (A.add (rankSize2965 A P q b)
      (A.mul (A.succ T) (width2965 A P q n T)))∧
      Eval M (fun i=>num M (nativeStaticNums2981 i))
        (fun j=>if j=0 then codeW else W) (staticFormula .decision)∧
      (∀j:Nat,j<476→((M).bit (num M j) W↔nativeRankMarked2981.getD j false=true))∧
      (∀j r: A.α,ltP A r (num M 3)→leP A (A.add start (strokeIndex3069 A P j r)) T→
        ∀ (k : Nat), k < 3 → (r = num M k) →
        RowFrame3021 A P q b n T x W (A.add start (strokeIndex3069 A P j r))
          (A.add h0 (strokeIndex3069 A P j r)) (num M ([base m,first m 1,second m 2].getD k 0)) (A.add p0 j) A.zero):=by
  let rank:=embedWord2973 A nativeRankMarked2981
  let B:=cellBase2965 A P q n T
  let QB:=qSize2973 A P q
  let HB:=headBase2973 A P q n
  let ρ:=strokeEnv3069 A n x B QB HB (A.succ T) h0 p0 (num M (base m)) (num M (first m 1)) (num M (second m 2)) rank
  obtain ⟨W,hlen,hh,hr⟩:=shiftedGrid2989 A P strokeD3069 strokeRankD3069
    (rankSize2965 A P q b) (A.succ T) (width2965 A P q n T) start ρ
  have hR:rankSize2965 A P q b=num M 476:=rankAreaI2997 A P
  have hlen':leP A (num M 476) ((M).length W):=by
    rw [hlen,←hR]
    exact le_trans A C _ _ _ (add_ge_left A _ _) (lt_le A _ _ (lt_self_succ A C _))
  have hbit:∀j:Nat,j<476→((M).bit (num M j) W↔nativeRankMarked2981.getD j false=true):=by
    intro j hj
    have hj':ltP A (num M j) (rankSize2965 A P q b):=by
      rw [hR,show num M 476=A.succ (num M 475) from numSucc2973 A P 475]
      exact (lt_succ_le A C _ _).mpr (numMono2965 A P _ _ (by omega))
    rw [hh _ hj',strokeRankExact3069 A P]
    exact embedWordBit2973 A P _ _
  have hk0:ltP A A.zero (num M 3):=by rw [numSucc2973 A P 2];exact succ_pos A C _
  have hk1:ltP A (oneA A) (num M 3):=by
    rw [←show num M 1=oneA A from zero_add A C _,numSucc2973 A P 2]
    exact (lt_succ_le A C _ _).mpr (numMono2965 A P 1 2 (by decide))
  have hk2:ltP A (num M 2) (num M 3):=by rw [numSucc2973 A P 2];exact lt_self_succ A C _
  refine ⟨W,hlen,staticInPackedW2989 A P W hlen' hbit,hbit,?_⟩
  intro j r hr0 hj k hk hkr off hoff
  let i:=strokeIndex3069 A P j r
  rw [hr i off ((lt_succ_le A C _ _).mpr hj) hoff,
    strokeExact3069 A P n x B QB HB (A.succ T) h0 p0 (num M (base m)) (num M (first m 1)) (num M (second m 2)) rank i off]
  constructor
  · rintro ⟨j',⟨he,hf⟩|⟨he,hf⟩|⟨he,hf⟩⟩
    · have he':strokeIndex3069 A P j r=strokeIndex3069 A P j' A.zero:=he
      obtain ⟨hj',hr'⟩:=strokeIndexInj3069 A P _ _ _ _ hr0 hk0 he'
      have hk':k=0:=numInj2981 A P (hkr.symm.trans hr')
      subst j';subst k
      exact hf
    · have he':strokeIndex3069 A P j r=strokeIndex3069 A P j' (oneA A):=he
      obtain ⟨hj',hr'⟩:=strokeIndexInj3069 A P _ _ _ _ hr0 hk1 he'
      have hk':k=1:=numInj2981 A P (hkr.symm.trans (hr'.trans (zero_add A C _).symm))
      subst j';subst k
      exact hf
    · have he':strokeIndex3069 A P j r=strokeIndex3069 A P j' (num M 2):=he
      obtain ⟨hj',hr'⟩:=strokeIndexInj3069 A P _ _ _ _ hr0 hk2 he'
      have hk':k=2:=numInj2981 A P (hkr.symm.trans hr')
      subst j';subst k
      exact hf
  · intro hf
    have hk':k=0∨k=1∨k=2:=by omega
    rcases hk' with rfl|rfl|rfl
    · subst r;exact ⟨j,Or.inl ⟨rfl,hf⟩⟩
    · subst r
      exact ⟨j,Or.inr (Or.inl ⟨by unfold i strokeIndex3069;exact congrArg (A.add (A.mul (num M 3) j)) (zero_add A C _),hf⟩)⟩
    · subst r;exact ⟨j,Or.inr (Or.inr ⟨rfl,hf⟩)⟩

#print axioms strokeIndexInj3069
#print axioms strokeGrid3069
end ATG.PAResearch.L2781
