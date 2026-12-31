import StaticKeep3253
import Freeze3237
namespace ATG.PAResearch.L3253
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549
open ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3229
open ATG.TwoSorted PaperI.NativeFormula PaperI.RankFormula
open Arithmetic (feval)
set_option maxHeartbeats 5000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
include P in
theorem copyShape3253(q b n T i W V:A.α)
    (h:shapeI2997 M q b n T i W)
    (same:∀off,ltP A off (width2965 A P q n T)→
      ((M).bit (rowAddr2965 A (rankSize2965 A P q b) (width2965 A P q n T) (A.succ i) off) V↔
        (M).bit (rowAddr2965 A (rankSize2965 A P q b) (width2965 A P q n T) i off) W)):
    shapeI2997 M q b n T (A.succ i) V:=by
  obtain ⟨⟨s,hs,hsb⟩,⟨h,hH,hHb⟩,hWork⟩:=h
  have hw:leP A (headBase2973 A P q n) (width2965 A P q n T):=by
    rw [widthExact2965 A P];exact le_trans A C _ _ _ (headBaseLe2973 A P q n T) (add_ge_left A _ _)
  refine ⟨⟨s,hs,?_⟩,⟨h,hH,?_⟩,?_⟩
  · intro j hj
    have hv:=same j (lt_le_trans A C _ _ _ (stateOffBelow3245 A P q n T j hj) hw)
    rw [←stateAddr2973 A P q b n T (A.succ i) j,←stateAddr2973 A P q b n T i j] at hv
    exact hv.trans (hsb j hj)
  · intro j hj
    have hv:=same (A.add (qSize2973 A P q) j) (lt_le_trans A C _ _ _ (inputOffBelow3245 A P q n T j hj) hw)
    rw [←inputAddr2973 A P q b n T (A.succ i) j,←inputAddr2973 A P q b n T i j] at hv
    exact hv.trans (hHb j hj)
  · intro j hj hj'
    have hJ:ltP A j (num M 5):=(strictPA3085 A P _ _).mp hj'
    obtain ⟨⟨p,hpi,hpT,hPb⟩,hc⟩:=hWork j hj hj'
    refine ⟨⟨p,le_trans A C _ _ _ hpi (lt_le A _ _ (lt_self_succ A C i)),hpT,?_⟩,?_⟩
    · intro r hr
      have hv:=same (headOff3245 A (headBase2973 A P q n) (A.succ T) j r)
        (headOffBound3245 A P q n T j r hJ hr)
      rw [←headAddress3245 A P q b n T (A.succ i) j r,←headAddress3245 A P q b n T i j r] at hv
      exact hv.trans (hPb r hr)
    · intro r hr
      obtain ⟨v,hv,hpair⟩:=hc r hr
      have h0:=same (cellOff3245 A P (cellBase2965 A P q n T) (A.succ T) j r A.zero)
        (cellOffBound3245 A P q n T j r A.zero hJ hr (Or.inl rfl))
      have h1:=same (cellOff3245 A P (cellBase2965 A P q n T) (A.succ T) j r (oneA A))
        (cellOffBound3245 A P q n T j r (oneA A) hJ hr (Or.inr rfl))
      rw [←cellAddress3245 A P q b n T (A.succ i) j r,←cellAddress3245 A P q b n T i j r] at h0
      rw [←cellLowAddress3245 A P q b n T (A.succ i) j r,←cellLowAddress3245 A P q b n T i j r] at h1
      exact ⟨v,hv,(pairTransport3245 A P W V _ _ v h0.symm h1.symm).mp hpair⟩
include P in
theorem freezeGood3253(q b n T W F i s code:A.α)
    (hStatic:Static3229 A P q b code W)(hShape:shapeI2997 M q b n T i W)
    (hi:ltP A i T)(hs:leP A s (sc M q))(ht:leP A q s)
    (hb:(M).bit (stateAtI M q b n T i s) W):
    ∃V,(M).length V=A.succ (A.add (rankSize2965 A P q b) (A.mul (A.succ T) (width2965 A P q n T)))∧
      (∀a,ltP A a (rankSize2965 A P q b)→((M).bit a V↔(M).bit a W))∧
      (∀r off,leP A r T→ r ≠A.succ i→ ltP A off (width2965 A P q n T)→
        ((M).bit (rowAddr2965 A (rankSize2965 A P q b) (width2965 A P q n T) r off) V↔
          (M).bit (rowAddr2965 A (rankSize2965 A P q b) (width2965 A P q n T) r off) W))∧
      shapeI2997 M q b n T (A.succ i) V∧Static3229 A P q b code V∧
      Eval M (stepEnvI M q b n T i A.zero) (stringsI M code V F) (dynStep .decision (free 4) 0):=by
  let base:=rankSize2965 A P q b
  let width:=width2965 A P q n T
  obtain ⟨V,hV,hRank,hRows⟩:=patchWholeRow3237 A P copyRowD3237 base width (A.succ T) (A.succ i) W
      (copyParams3237 A base width i W)
  have keep(r off:A.α)(hr:leP A r T)(hne:r≠A.succ i)(hoff:ltP A off width):
      (M).bit (rowAddr2965 A base width r off) V↔(M).bit (rowAddr2965 A base width r off) W:=by
    have hh:=hRows r off ((lt_succ_le A C _ _).mpr hr) hoff
    simpa [hne] using hh
  have hsi:leP A (A.succ i) T:=(succ_le_lt A C _ _).mpr hi
  have same(off:A.α)(hoff:ltP A off width):
      (M).bit (rowAddr2965 A base width i off) V↔(M).bit (rowAddr2965 A base width (A.succ i) off) V:=by
    have hh:=hRows (A.succ i) off ((lt_succ_le A C _ _).mpr hsi) hoff
    have hh':((M).bit (rowAddr2965 A base width (A.succ i) off) V↔
          feval E (Arithmetic.push off (Arithmetic.push (A.succ i) (copyParams3237 A base width i W))) copyRowD3237):=by
      simpa using hh
    exact (keep i off (lt_le A _ _ hi) (fun he=>by have hh:=lt_self_succ A C i; rw [←he] at hh; exact ATG.PAResearch.L2525.lt_irrefl A C i hh) hoff).trans
      ((hh'.trans (copyRowExact3237 A P base width i (A.succ i) off W)).symm)
  have sameOld(off:A.α)(hoff:ltP A off width):
      (M).bit (rowAddr2965 A base width (A.succ i) off) V↔(M).bit (rowAddr2965 A base width i off) W:=
    (same off hoff).symm.trans (keep i off (lt_le A _ _ hi) (fun he=>by
      have hh:=lt_self_succ A C i;rw [←he] at hh;exact ATG.PAResearch.L2525.lt_irrefl A C i hh) hoff)
  have hvShape:=copyShape3253 A P q b n T i W V hShape sameOld
  have hvStatic:=staticKeep3253 A P q b code W V hStatic
    (by rw [hV];exact le_trans A C _ _ _ (add_ge_left A _ _) (lt_le A _ _ (lt_self_succ A C _))) hRank
  refine ⟨V,hV,hRank,keep,hvShape,hvStatic,?_⟩
  have hsw:ltP A s width:=by
    have hq:A.add q (num M 2)=A.succ (sc M q):=by
      rw [numSucc2973 A P 1,show num M 1=oneA A from zero_add A C _,(C).addS];rfl
    have h1:ltP A s (A.add q (num M 2)):=hq.symm ▸ (lt_succ_le A C _ _).mpr hs
    have hwidth:leP A (A.add q (num M 2)) width:=by
      unfold width
      rw [widthExact2965 A P]
      unfold cellBase2965
      exact le_trans A C _ _ _ (add_ge_left A _ _) (le_trans A C _ _ _ (add_ge_left A _ _) (add_ge_left A _ _))
    exact lt_le_trans A C _ _ _ h1 hwidth
  have hkeep:((M).bit (stateAtI M q b n T i s) V↔(M).bit (stateAtI M q b n T i s) W):=
    keep i s (lt_le A _ _ hi) (fun he=>by have hh:=lt_self_succ A C i; rw [←he] at hh; exact ATG.PAResearch.L2525.lt_irrefl A C i hh) hsw
  apply (dynStepExact M q b n T i code V F).mpr
  refine ⟨s,hs,hkeep.mpr hb,fun h=>False.elim (lt_not_le A C _ _ ((strictPA3085 A P _ _).mp h) ht),?_⟩
  intro _ j _ hj
  have hw:ltP A j width:=(strictPA3085 A P _ _).mp hj
  rw [scEq3005 A P]
  exact same j hw

#print axioms copyShape3253
#print axioms freezeGood3253
end ATG.PAResearch.L3253
