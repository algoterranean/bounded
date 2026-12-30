import CarryStep3005
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.NativeDynamic2957
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.NativeSATCode
open Arithmetic (feval)
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "q" => num M 66
local notation "b" => num M 7
local notation "codeW" => embedWord2973 A nativeWord

-- The actual fully packed shifted carry segment, with all true-prefix
-- transitions checked in the historical grammar at physical elapsed row.
include P in
theorem carrySegment3005(n T x h start F:A.α)(hn:leP A n T)(hh:leP A h (A.succ n))
    (hstart:leP A (oneA A) start):
    ∃W,(M).length W=A.succ (A.add (rankSize2965 A P q b)
      (A.mul (A.succ T) (width2965 A P q n T)))∧
      Eval M (fun i=>num M (nativeStaticNums2981 i))
        (fun j=>if j=0 then codeW else W) (staticFormula .decision)∧
      (∀k,leP A (A.add start k) T→ltP A k T→
        Eval M (stepEnvI M q b n T (A.add start k) A.zero) (stringsI M codeW W F)
          (dynShape .decision (free 4) 0))∧
      (∀k,ltP A k n→leP A (A.add start (A.succ k)) T→
        ltP A (A.succ k) T→(M).bit k x→
        Eval M (stepEnvI M q b n T (A.add start k) A.zero) (stringsI M codeW W F)
          (dynStep .decision (free 4) 0)):=by
  obtain ⟨W,hlen,hstatic,hrank,htape,hctrl,hblank⟩:=rankRetainedGrid3005 A P n T x h (num M 6) start hn
  have hstate:leP A (num M 6) (A.succ q):=by
    rw [←numSucc2973 A P 66];exact numMono2965 A P _ _ (by decide)
  have hsize(z:A.α):A.add z (num M 2)=A.succ (A.succ z):=by
    rw [show num M 2=A.succ (A.succ A.zero) by rw [numSucc2973 A P 1,numSucc2973 A P 0];rfl]
    change A.add z (A.succ (A.succ A.zero))=_
    rw [(C).addS,(C).addS,(C).add0]
  have hst:ltP A (num M 6) (qSize2973 A P q):=by
    rw [qSize2973,hsize];exact (lt_succ_le A C _ _).mpr hstate
  have hin:ltP A h (A.add n (num M 2)):=by
    rw [hsize];exact (lt_succ_le A C _ _).mpr hh
  have h5:ltP A A.zero (num M 5):=by rw [numSucc2973 A P 4];exact succ_pos A C _
  refine ⟨W,hlen,hstatic,?_,?_⟩
  · intro k hk hkT
    apply (shapeExact2997 M q b n T (A.add start k) codeW W F (C).add0 (add_assoc A C)).mpr
    exact shiftedShape2997 A P q b n T x W h (num M 6) start k hstate hh hstart hkT
      (fun off hoff=>hctrl k off hk hoff) (htape k hk) (fun j p hpos hj hp=>hblank k j p hk hpos hj hp)
  · intro k hkn hrow hkT hx
    have hrow0:leP A (A.add start k) T:=by
      exact le_trans A C _ _ _ (add_mono_left A C _ _ start (lt_le A _ _ (lt_self_succ A C k))) hrow
    have hT:leP A (A.succ (A.succ k)) T:=(succ_le_lt A C _ _).mpr hkT
    have hkT0:ltP A k T:=lt_le_trans A C _ _ _ (lt_self_succ A C _) (lt_le A _ _ hkT)
    obtain ⟨hs0,hi0,hh0⟩:=shiftedOneHot2989 A P q b n T x W h (num M 6) start k hst hin hkT0
      (fun off hoff=>hctrl k off hrow0 hoff)
    obtain ⟨hs1,hi1,hh1⟩:=shiftedOneHot2989 A P q b n T x W h (num M 6) start (A.succ k) hst hin hkT
      (fun off hoff=>hctrl (A.succ k) off hrow hoff)
    apply carryFullStep3005 A P n T x h (A.add start k) k W F hh hkn hT hx hrank
    unfold CarryFields3005
    rw [shiftedSucc2989 A P]
    refine ⟨(hs0 _ hst).mpr rfl,(hs1 _ hst).mpr rfl,(hi0 _ hin).mpr rfl,(hi1 _ hin).mpr rfl,
      (hh0 _ _ h5 (lt_le A _ _ hkT)).mpr (Or.inl ⟨rfl,rfl⟩),
      (hh1 _ _ h5 hT).mpr (Or.inl ⟨rfl,rfl⟩),?_,?_,htape k hrow0,htape (A.succ k) hrow⟩
    · intro j hj hj5
      exact ⟨(hh0 _ _ hj5 (zero_le A C _)).mpr (Or.inr ⟨hj,rfl⟩),
        (hh1 _ _ hj5 (zero_le A C _)).mpr (Or.inr ⟨hj,rfl⟩)⟩
    · exact fun j p hj hj5 hp=>⟨hblank k j p hrow0 hj hj5 hp,hblank (A.succ k) j p hrow hj hj5 hp⟩

#print axioms carrySegment3005
end ATG.PAResearch.L2781
