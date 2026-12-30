import GuardedVerdict2449
import TripleRoster2450

namespace ATG.PaperII.BatchNativeConflict2449
open ATG.AdviceNative2431 (FlatRecipe)
open ATG.PaperII.RecipeRoster2450 (rawFlatRecipe)
open ATG.PaperII.TripleRoster2450 (native_selectionInput raw_triples_subset fullTriples)
open BatchModel (GlobalSafety Rep Raw val Unbounded)
open PCMEnum (Routine)
open BatchRuntime2443 (nativeChecker)

/-- Full raw formed-term recipe families satisfy the concrete physical
conflict roster coverage, including witnesses/receipts that are not CNFs. -/
theorem actual_flat_search_coverage (g : Nat → FlatRecipe) :
    CoversTriples (fun i=>rawFlatRecipe (g i)) := by
  intro i j k
  obtain ⟨f,hf,he⟩ := native_selectionInput (g i) (g j) (g k)
  exact ⟨fullTriples (g i) (g j) (g k),f,hf,he,fun m t ht=>raw_triples_subset _ _ _ _ ht⟩

theorem actual_flat_safe (r : Routine) (g : Nat → FlatRecipe)
    (safe : GlobalSafety (nativeChecker r) PCMClockedChecker.H)
    (U : Large Nat) (uu : Unbounded U) (F C W : Nat → Raw)
    (rF : Rep U (fun i=>rawFlatRecipe (g i)) F)
    (rC : Rep U (fun i=>rawFlatRecipe (g i)) C)
    (rW : Rep U (fun i=>rawFlatRecipe (g i)) W)
    (hR : U.mem (fun m=>nativeChecker r m (F m) (C m) = true)) :
    ¬ U.mem (fun m=>val (F m) (W m) = true) :=
  native_represented_safety r _ safe (actual_flat_search_coverage g) U uu F C W rF rC rW hR

open ATG.AdviceNative2431 (CoreRep PolyMag Seq represented seed evalFlat)
open ATG.BinaryPVFormation (Code evalCode push)
open Filter
noncomputable section

theorem rawRep_to_actual (g : Nat → FlatRecipe) (U : Ultrafilter Nat)
    (F : Nat → Raw) (hF : Rep (PCMFiniteModel.asLarge U) (fun i=>rawFlatRecipe (g i)) F) :
    ∃ x : Seq, represented U x ∧ ∀ᶠ m in (U : Filter Nat), F m = (x m).bits := by
  obtain ⟨i,a,ha,he⟩ := hF
  let f := g i
  let b : Fin f.n → Seq := fun j m => (a m).getD j.val 0
  have hb (j : Fin f.n) : PolyMag (b j) :=
    ⟨f.exp j,fun m=>RecipeRoster2450.admissible_bound_at m f.n f.exp (a m) (ha m) j⟩
  let x : Seq := fun m=>evalFlat f m (fun j=>b j m)
  have hx : CoreRep x := by
    let y : Fin (f.n+1) → Seq := Fin.cases seed b
    have hY : ∀ j, CoreRep (y j) := by
      intro j
      cases j using Fin.cases
      · exact CoreRep.seed
      · exact CoreRep.advice _ (hb _)
    have hy := CoreRep.formed (.compose f.term) y hY
    have hxy : x = (fun m=>evalCode (.compose f.term) (fun j=>y j m)) := by
      funext m
      unfold x evalFlat
      change ATG.BinaryPVFormation.evalTerm f.term (push (seed m) (fun j=>b j m)) =
        ATG.BinaryPVFormation.evalTerm f.term (fun j=>y j m)
      congr 1
      funext j
      cases j using Fin.cases <;> rfl
    rwa [hxy]
  exact ⟨x,ATG.AdviceNative2431.core_represented U hx,he⟩

theorem actual_flat_sat_iff (g : Nat → FlatRecipe) (hg : Function.Surjective g)
    (U : Ultrafilter Nat) (F : Nat → Raw) :
    BatchModel.HullSAT (PCMFiniteModel.asLarge U) (fun i=>rawFlatRecipe (g i)) F ↔
      ∃ x : Seq, represented U x ∧
        ∀ᶠ m in (U : Filter Nat), val (F m) (x m).bits = true := by
  constructor
  · rintro ⟨W,hW,hval⟩
    obtain ⟨x,hx,he⟩ := rawRep_to_actual g U W hW
    change ∀ᶠ m in (U : Filter Nat), val (F m) (W m) = true at hval
    exact ⟨x,hx,(he.and hval).mono (fun m h=>by simpa only [←h.1] using h.2)⟩
  · rintro ⟨x,hx,hval⟩
    exact ⟨fun m=>(x m).bits,RecipeRoster2450.represented_to_rawRep g hg U x hx,hval⟩

#print axioms rawRep_to_actual
#print axioms actual_flat_sat_iff
end
#print axioms actual_flat_search_coverage
#print axioms actual_flat_safe
end ATG.PaperII.BatchNativeConflict2449
