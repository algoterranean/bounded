import PhysicalAdapter
import PhysicalSelectorFamily2454
import PhysicalCookAdapter2454
namespace G2452
open ATG.PhysicalRun2455 ATG.PhysicalVerifier2455 ATG.PaperII.PhysicalSelectorFamily2454
open ATG.C2438 ATG.C2430 ATG.BinaryPVFormation ATG.BinaryPVCut
open G2444 G2436 G2428 ATG.AdviceNative2431 PNP.TM PNP.Strings PNP.Complexity
noncomputable section

/-- Actual fixed formed raw SAT reduction. All query, lift, projection,
physical verifier and raw parser preservation are kernel-checked. No
compiler, selector, semantic row-correctness, or representation premise
remains. Accepted witnesses pay their explicit formed bound. -/
theorem actualPhysicalMarked : ATG.PaperII.FormedStrictCook2454.PhysicalBuilderMarked := by
 intro n W q hb
 obtain ⟨k,tm,width,time,hwidth,ha⟩:=actual_fixed_verifier W q hb
 let query : Term (n+1):=physicalQueryTerm tm width time
 let C := physicalCook_assemble W q tm width time query hwidth ha
    (physicalQueryTerm_exact tm width time)
    (fun x z h=>physical_project tm time (rawTuple x) (width.eval (rawTuple x).length) z h)
 refine ⟨C,fun x=>?_⟩
 change (evalTerm query x).bits≠[]
 rw [physicalQueryTerm_exact]
 simp [ATG.PaperII.encodeCNF]

theorem actualPhysicalCook {n : Nat} (W : Term (n+1)) (q : Term (n+2))
 (hb : ∀ x w,evalTerm q (push w x)=1→w<evalTerm W x) : Nonempty (PhysicalCook q) := by
 obtain ⟨C,_⟩:=actualPhysicalMarked W q hb
 exact ⟨C⟩

/-- Actual fixed Cook for the same physical solver used in the native
terminal-computation sentence. The compiler interface is eliminated. -/
theorem actualFixedCook (U : Ultrafilter Nat) (D : NativeSolverData U) :
 FixedCook (fullG U) (sameSolver U D) :=
 fixedCook_of_physical U D (fun W q h=>actualPhysicalCook W q h)

theorem actualS2Model (U : Ultrafilter Nat) (D : NativeSolverData U) :
 ATG.SevenNativeTheory2423.Models (fullHull U).model ATG.SevenNativeTheory2423.S2PlusExtra :=
 fullS2Cook U (actualFixedCook U D)

#print axioms actualPhysicalMarked
#print axioms actualPhysicalCook
#print axioms actualFixedCook
#print axioms actualS2Model
end
end G2452
