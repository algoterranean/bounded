import NativeRoster2450

/-! Match actual finite formed recipes with the prior BatchModel.Recipe
interface. Raw witness/certificate recipes are unrestricted. Only the
roster's query coverage is guarded by actual raw CNF legality. -/
namespace ATG.PaperII.RecipeRoster2450
open ATG.AdviceNative2431 ATG.BinaryPVFormation ATG.BinaryPVCut
open ATG.PaperII.NativeRoster2450
open ATG.PaperII.BatchModel
open PaperI.Native Filter
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

def rawFlatRecipe (r : FlatRecipe) : Recipe Raw where
  exponents := List.ofFn r.exp
  eval := fun m a=>(evalFlat r m (fun j=>a.getD j.val 0)).bits

/-- Fully marked outputs of a formed recipe are left literal. The
guarded family is only for queries, never for witness/receipt names. -/
def guardedFlatRecipe (r : FlatRecipe) : Recipe Raw where
  exponents := (rawFlatRecipe r).exponents
  eval := fun m a=>
    let w:=(rawFlatRecipe r).eval m a
    if (RawParser.parse w).isSome then w else [true]

theorem admissible_bound_at (m : Nat) :
    ∀ (n : Nat) (e : Fin n→Nat) (a : List Nat),
      admissible m (List.ofFn e) a →
      ∀ j : Fin n, a.getD j.val 0 ≤ (m+2)^(e j)
  | 0,e,a,h,j => Fin.elim0 j
  | n+1,e,a,h,j => by
    cases a with
    | nil => simp [List.ofFn_succ,admissible] at h
    | cons b a =>
      rw [List.ofFn_succ] at h
      change b≤adviceBound m (e 0) ∧ admissible m (List.ofFn (fun j=>e j.succ)) a at h
      cases j using Fin.cases with
      | zero=>exact h.1
      | succ j=>exact admissible_bound_at m n (fun j=>e j.succ) a h.2 j

theorem ofFn_admissible (m : Nat) :
    ∀ (n : Nat) (e a : Fin n→Nat),
      (∀ j,a j≤(m+2)^(e j)) →
      admissible m (List.ofFn e) (List.ofFn a)
  | 0,e,a,h => by simp [admissible]
  | n+1,e,a,h => by
    rw [List.ofFn_succ,List.ofFn_succ]
    exact ⟨h 0,ofFn_admissible m n (fun j=>e j.succ)
      (fun j=>a j.succ) (fun j=>h j.succ)⟩

theorem ofFn_getD_at {n : Nat} (a : Fin n→Nat) (j : Fin n) :
    (List.ofFn a).getD j.val 0 = a j := by
  simp [List.getD_eq_getElem?_getD,j.isLt]

/-- Exact coverage for legal members of arbitrary raw flattened recipes.
An invalid witness/receipt name is not silently interpreted as a CNF. -/
theorem raw_recipe_legal_coverage (r : FlatRecipe) (m : Nat) (a : List Nat)
    (ha : admissible m (rawFlatRecipe r).exponents a)
    (hl : (RawParser.parse ((rawFlatRecipe r).eval m a)).isSome=true) :
    (rawFlatRecipe r).eval m a ∈ framedRoster r m := by
  let x := evalFlat r m (fun j=>a.getD j.val 0)
  have hb := admissible_bound_at m r.n r.exp a ha
  obtain ⟨i,hi,he⟩:=flatRow_covers r m (fun j=>a.getD j.val 0) hb
  exact framedRoster_covers r m x ⟨i,hi,he.symm⟩ hl

theorem guarded_recipe_coverage (r : FlatRecipe) (m : Nat) (a : List Nat)
    (ha : admissible m (guardedFlatRecipe r).exponents a) :
    (guardedFlatRecipe r).eval m a ∈ framedRoster r m := by
  let x := evalFlat r m (fun j=>a.getD j.val 0)
  obtain ⟨i,hi,he⟩:=flatRow_covers r m (fun j=>a.getD j.val 0)
    (admissible_bound_at m r.n r.exp a ha)
  apply List.mem_map.mpr
  refine ⟨i,List.mem_range.mpr hi,?_⟩
  have hi' : i<flatCount r m := hi
  simp only [legalRow,hi',if_pos,he,guardedFlatRecipe,rawFlatRecipe]
  split <;> simp_all [Nat.one_bits]

/-- Exact RosterCoverage for the legal query family. This does not
constrain the raw witness/certificate family. -/
theorem guarded_roster_coverage (g : Nat→FlatRecipe) :
    RosterCoverage legalGenerator (fun i=>guardedFlatRecipe (g i)) := by
  intro i
  obtain ⟨k,hk⟩:=exact_legal_roster_descriptor (g i)
  refine ⟨k,fun m a ha=>?_⟩
  rw [hk]
  exact guarded_recipe_coverage (g i) m a ha

/-- The corrected full-raw-recipe coverage statement uses legality only
on the query, not on its represented witnesses, certificates or lifts. -/
theorem raw_represented_legal_coverage (g : Nat→FlatRecipe) (U : Large Nat)
    (F : Nat→Raw) (hF : Rep U (fun i=>rawFlatRecipe (g i)) F)
    (hlegal : U.mem (fun m=>(RawParser.parse (F m)).isSome=true)) :
    ∃ i, U.mem (fun m=>F m∈legalGenerator i m) := by
  obtain ⟨i,a,ha,he⟩:=hF
  obtain ⟨k,hk⟩:=exact_legal_roster_descriptor (g i)
  refine ⟨k,U.mono ?_ (U.inter he hlegal)⟩
  intro m hm
  rw [hk,hm.1]
  exact raw_recipe_legal_coverage (g i) m (a m) (ha m) (by simpa [hm.1] using hm.2)

/-- Forward encoding into the actual unrestricted raw recipe family.
This uses one fixed flattened recipe index and actual numerical advice
functions, not a coordinate-specific choice of programs. -/
theorem represented_to_rawRep (g : Nat→FlatRecipe) (hg : Function.Surjective g)
    (U : Ultrafilter Nat) (F : Seq) (hF : represented U F) :
    Rep (PCMFiniteModel.asLarge U) (fun i=>rawFlatRecipe (g i)) (fun m=>(F m).bits) := by
  obtain ⟨r,a,ha,he⟩:=represented_flat U hF
  obtain ⟨i,hi⟩:=hg r
  subst r
  refine ⟨i,fun m=>List.ofFn (fun j=>a j m),?_,?_⟩
  · intro m
    change admissible m (List.ofFn (g i).exp) (List.ofFn fun j=>a j m)
    exact ofFn_admissible m (g i).n (g i).exp (fun j=>a j m) (fun j=>ha j m)
  · change ∀ᶠ m in (U : Filter Nat), (F m).bits=(rawFlatRecipe (g i)).eval m (List.ofFn fun j=>a j m)
    apply he.mono
    intro m hm
    rw [hm]
    change (evalFlat (g i) m (fun j=>a j m)).bits =
      (evalFlat (g i) m (fun j=>(List.ofFn fun j=>a j m).getD j.val 0)).bits
    congr 1
    apply congrArg (evalFlat (g i) m)
    funext j
    exact (ofFn_getD_at (fun k=>a k m) j).symm

#print axioms admissible_bound_at
#print axioms ofFn_admissible
#print axioms ofFn_getD_at
#print axioms raw_recipe_legal_coverage
#print axioms guarded_recipe_coverage
#print axioms guarded_roster_coverage
#print axioms raw_represented_legal_coverage
#print axioms represented_to_rawRep
end
end ATG.PaperII.RecipeRoster2450
