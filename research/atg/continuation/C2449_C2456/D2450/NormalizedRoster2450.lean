import RecipeRoster2450
import GuardedBRCP2449

/-! Exact linkage to R2449 normalization; raw recipe names correspond
to the full numeric-advice represented hull on canonical marked words.
Legality is restricted only to the query roster, not to raw names. -/
namespace ATG.PaperII.NormalizedRoster2450
open ATG.AdviceNative2431 ATG.BinaryPVFormation ATG.BinaryPVCut
open ATG.PaperII.NativeRoster2450 ATG.PaperII.RecipeRoster2450
open ATG.PaperII.BatchModel Filter PaperI.Native
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

theorem R_legal_generator_eq :
    NativeRoster2450.legalGenerator = BatchRuntime2449.legalGenerator := rfl

theorem R_guarded_roster_coverage (g : Nat→FlatRecipe) :
    RosterCoverage BatchRuntime2449.legalGenerator (fun i=>guardedFlatRecipe (g i)) :=
  guarded_roster_coverage g

theorem R_raw_represented_legal_coverage (g : Nat→FlatRecipe) (U : Large Nat)
    (F : Nat→Raw) (hF : Rep U (fun i=>rawFlatRecipe (g i)) F)
    (hlegal : U.mem (fun m=>(RawParser.parse (F m)).isSome=true)) :
    ∃ i, U.mem (fun m=>F m∈BatchRuntime2449.legalGenerator i m) :=
  raw_represented_legal_coverage g U F hF hlegal

/-- Any unrestricted raw recipe name is canonical on its large equality
set, including the empty raw word. It need not be a formula. -/
theorem rawRep_canonical (g : Nat→FlatRecipe) (U : Ultrafilter Nat)
    (F : Nat→Raw) (hF : Rep (PCMFiniteModel.asLarge U) (fun i=>rawFlatRecipe (g i)) F) :
    ∀ᶠ m in (U : Filter Nat), (decodeBits (F m)).bits=F m := by
  obtain ⟨i,a,ha,he⟩:=hF
  change ∀ᶠ m in (U : Filter Nat), F m=(rawFlatRecipe (g i)).eval m (a m) at he
  apply he.mono
  intro m hm
  rw [hm]
  exact congrArg Nat.bits (decode_bits _)

/-- Reverse bridge for the actual advice name family: use the same
fixed formed recipe and actual bounded coordinate functions. -/
theorem rawRep_to_represented (g : Nat→FlatRecipe) (U : Ultrafilter Nat)
    (F : Nat→Raw) (hF : Rep (PCMFiniteModel.asLarge U) (fun i=>rawFlatRecipe (g i)) F) :
    represented U (fun m=>decodeBits (F m)) := by
  obtain ⟨i,a,ha,he⟩:=hF
  let x : Seq := fun m=> evalFlat (g i) m (fun j=>(a m).getD j.val 0)
  let z : Fin ((g i).n+1)→Seq := Fin.cases seed (fun j m=>(a m).getD j.val 0)
  have hz : ∀ j,CoreRep (z j) := by
    intro j
    cases j using Fin.cases with
    | zero=>exact CoreRep.seed
    | succ j=>
      exact CoreRep.advice _ ⟨(g i).exp j,fun m=>admissible_bound_at m (g i).n (g i).exp (a m) (ha m) j⟩
  have hEq : x=(fun m=>evalCode (.compose (g i).term) (fun j=>z j m)) := by
    funext m
    change evalTerm (g i).term (push (seed m) (fun j=>(a m).getD j.val 0)) =
      evalTerm (g i).term (fun j=>z j m)
    congr 1
    funext j
    cases j using Fin.cases <;> rfl
  have hx : CoreRep x := by
    rw [hEq]
    exact CoreRep.formed _ _ hz
  refine ⟨x,hx,?_⟩
  change ∀ᶠ m in (U : Filter Nat), F m=(rawFlatRecipe (g i)).eval m (a m) at he
  apply he.mono
  intro m hm
  change decodeBits (F m)=_
  rw [hm]
  exact decode_bits _

#print axioms R_legal_generator_eq
#print axioms R_guarded_roster_coverage
#print axioms R_raw_represented_legal_coverage
#print axioms rawRep_canonical
#print axioms rawRep_to_represented
end
end ATG.PaperII.NormalizedRoster2450
