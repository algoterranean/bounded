import WidthStableSyntax3426
namespace ATG.PAResearch.L3426
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3253 ATG.PAResearch.L3370 ATG.PAResearch.L3346
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open Arithmetic (feval)
set_option maxHeartbeats 5000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "E" => expanded A C
local notation "M" => actual_PA_words A P
local notation "J" => num M 3

-- Whole arbitrary internal phase of one known state with actual echo/stay
-- fields. Coverage can come from another literal induction, not assumed
-- from standard machine behavior. All represented cells compared.
include P in
theorem widthStableVary3426(raw:List Bool)(q b:Nat)
    (s n T start W F h:A.α)
    (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
    (hEnd:leP A (A.add start s) T)(ho:leP A h T)
    (hState:∀k,ltP A k s→∃z:Nat,z<q∧StdWidthUntouched3426 raw q b z∧(M).bit (stateAtI M (num M q) (num M b) n T (A.add start k) (num M z)) W)
    (hHead:(M).bit (headAtI M (num M q) (num M b) n T start J h) W):
    StableWidth3426 A P (num M q) (num M b) n T start (A.add start s) W h:=by
  let q':=num M q
  let b':=num M b
  let ρ:=widthStableEnv3426 A s q' b' n T start W h
  have hBase:StableWidth3426 A P q' b' n T start (A.add start A.zero) W h:=by
    rw [(C).add0]
    exact ⟨hHead,fun _ _=>⟨Iff.rfl,Iff.rfl⟩⟩
  have hb:feval E (Arithmetic.push A.zero ρ) widthStableD3426:=
    (widthStableExact3426 A P _ _ _ _ _ _ _ _ _).mpr (fun _=>hBase)
  have hs(k:A.α)(hp:feval E (Arithmetic.push k ρ) widthStableD3426):
      feval E (Arithmetic.push (A.succ k) ρ) widthStableD3426:=by
    apply (widthStableExact3426 A P _ _ _ _ _ _ _ _ _).mpr
    intro hk
    have hlt:ltP A k s:=(succ_le_lt A C _ _).mp hk
    have hi:ltP A (A.add start k) T:=lt_le_trans A C _ _ _ (add_lt_mono_left A C _ _ start hlt) hEnd
    obtain ⟨hOld,hEq⟩:=(widthStableExact3426 A P _ _ _ _ _ _ _ _ _).mp hp (lt_le A _ _ hlt)
    obtain ⟨z,hz,hTable,hzbit⟩:=hState k hlt
    obtain ⟨hNew,hKeep⟩:=widthUntouched3426 A P raw q b z hz n T (A.add start k) h W F hTrace hi ho hzbit hOld hTable
    rw [shiftedSucc2989 A P start k] at hNew hKeep
    refine ⟨hNew,fun p hp=>?_⟩
    exact ⟨(hEq p hp).1.trans (hKeep p hp).1,(hEq p hp).2.trans (hKeep p hp).2⟩
  exact (widthStableExact3426 A P _ _ _ _ _ _ _ _ _).mp (expanded_induction A C widthStableD3426 ρ hb hs s) (le_refl A C _)

#print axioms widthStableVary3426
end ATG.PAResearch.L3426
