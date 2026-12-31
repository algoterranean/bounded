import RowPatch3237
namespace ATG.PAResearch.L3237
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549
open ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open Arithmetic (feval)
set_option maxHeartbeats 4000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "Q" => expanded_half A C
-- Copy the complete physical row i into a chosen next row.
def copyParams3237(base width i W:A.α):A.Env
  | 0=>base | 1=>width | 2=>i | _=>W
def copyRowD3237:DFormula:=bitD (.var 5) (.add (.add (.var 2) (.mul (.var 4) (.var 3))) (.var 0))
include P in
theorem copyRowExact3237(base width i row off W:A.α):
    feval E (Arithmetic.push off (Arithmetic.push row (copyParams3237 A base width i W))) copyRowD3237↔
      (M).bit (rowAddr2965 A base width i off) W:=by
  unfold copyRowD3237
  rw [bitD_internal E H Q]
  rfl
include P in
theorem freezePatch3237(q b n T W F i s code:A.α)
    (hi:ltP A i T)(hs:leP A s (sc M q))(ht:leP A q s)
    (hb:(M).bit (stateAtI M q b n T i s) W):
    ∃V,(M).length V=A.succ (A.add (rankSize2965 A P q b) (A.mul (A.succ T) (width2965 A P q n T)))∧
      (∀a,ltP A a (rankSize2965 A P q b)→((M).bit a V↔(M).bit a W))∧
      (∀r off,leP A r T→ r ≠A.succ i→ ltP A off (width2965 A P q n T)→
        ((M).bit (rowAddr2965 A (rankSize2965 A P q b) (width2965 A P q n T) r off) V↔
          (M).bit (rowAddr2965 A (rankSize2965 A P q b) (width2965 A P q n T) r off) W))∧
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
  refine ⟨V,hV,hRank,keep,?_⟩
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

#print axioms copyRowExact3237
#print axioms freezePatch3237
end ATG.PAResearch.L3237
