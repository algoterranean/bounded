import CoreStep3436
namespace ATG.PAResearch.D3444
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2781
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3379 ATG.PAResearch.Z3387
open ATG.PAResearch.A3369 ATG.PAResearch.A3377 ATG.PAResearch.A3385 ATG.PAResearch.Z3395 ATG.PAResearch.A3401 ATG.PAResearch.L3229
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

-- The actual route is numeric and the old source's terminal sign is not
-- a terminal flag of W_e itself. Source YES emits zero; NO goes to flip.
include P in
theorem routeYes3436(c d out:A.α)(h:Route A P c c d out):
    d=num M 13∧out=num M 1:=by
  rcases h with ⟨hl,_,_⟩|⟨_,hd,ho⟩|⟨he,_,_⟩
  · exact False.elim (lt_irrefl A C _ hl)
  · exact ⟨hd,ho⟩
  · have hh:=lt_self_succ A C c
    rw [←he] at hh;exact False.elim (lt_irrefl A C _ hh)

include P in
theorem routeNo3436(c d out:A.α)(h:Route A P c (A.succ c) d out):
    d=num M 24∧out=A.zero:=by
  rcases h with ⟨hl,_,_⟩|⟨he,_,_⟩|⟨_,hd,ho⟩
  · exact False.elim (lt_irrefl A C _ (lt_trans A C _ _ _ (lt_self_succ A C _) hl))
  · have hh:=lt_self_succ A C c
    rw [he] at hh;exact False.elim (lt_irrefl A C _ hh)
  · exact ⟨hd,ho⟩

include P in
theorem routeYesBits3436(q b n T i W k c d out:A.α)
    (h:Route A P c c d out)
    (hUpd:((out=A.zero∧(M).bit (sOutLen M q b n T (sc M i) k) W)∨
      (out≠A.zero∧leP A (sc M k) T∧(M).bit (sOutLen M q b n T (sc M i) (sc M k)) W∧
        ((M).bit (sOutBit M q b n T (sc M i) k) W↔out=num M 2)))∧
      ∀j,ltP A j k→((M).bit (sOutBit M q b n T i j) W↔(M).bit (sOutBit M q b n T (sc M i) j) W)):
    d=num M 13 ∧ leP A (sc M k) T∧(M).bit (sOutLen M q b n T (sc M i) (sc M k)) W∧
    ¬(M).bit (sOutBit M q b n T (sc M i) k) W∧
    ∀j,ltP A j k→((M).bit (sOutBit M q b n T i j) W↔(M).bit (sOutBit M q b n T (sc M i) j) W):=by
  obtain ⟨hd,ho⟩:=routeYes3436 A P c d out h
  rcases hUpd.1 with ⟨hz,_⟩|⟨_,hb,hl,hu⟩
  · rw [ho] at hz
    have he:num M 1=num M 0:=hz
    have hh:=numInj2981 A P he;omega
  · refine ⟨hd,hb,hl,?_,hUpd.2⟩
    intro hbit
    have he:num M 1=num M 2:=ho.symm.trans (hu.mp hbit)
    have hh:=numInj2981 A P he;omega

include P in
theorem routeNoBits3436(q b n T i W k c d out:A.α)
    (h:Route A P c (A.succ c) d out)
    (hUpd:((out=A.zero∧(M).bit (sOutLen M q b n T (sc M i) k) W)∨
      (out≠A.zero∧leP A (sc M k) T∧(M).bit (sOutLen M q b n T (sc M i) (sc M k)) W∧
        ((M).bit (sOutBit M q b n T (sc M i) k) W↔out=num M 2)))∧
      ∀j,ltP A j k→((M).bit (sOutBit M q b n T i j) W↔(M).bit (sOutBit M q b n T (sc M i) j) W)):
    d=num M 24 ∧(M).bit (sOutLen M q b n T (sc M i) k) W∧
      ∀j,ltP A j k→((M).bit (sOutBit M q b n T i j) W↔(M).bit (sOutBit M q b n T (sc M i) j) W):=by
  obtain ⟨hd,ho⟩:=routeNo3436 A P c d out h
  rcases hUpd.1 with ⟨_,hs⟩|⟨hn,_⟩
  · exact ⟨hd,hs,hUpd.2⟩
  · exact False.elim (hn ho)
#print axioms routeYes3436
#print axioms routeNo3436
#print axioms routeYesBits3436
#print axioms routeNoBits3436
end ATG.PAResearch.D3444
