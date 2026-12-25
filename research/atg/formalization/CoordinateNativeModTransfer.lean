import CoordinateResourceModel
import PaperIIINativeOnly

/-! Exact transfer to the actual specialized single-string physical native
scanner grants (not an unverified standard-equivalence assertion). -/
namespace ATG.CoordinateResourcePrograms
open ATG.TwoSorted FullFormula ATG.CanonicalStrings ATG.StandardV0
open ATGPaperIIIModTheory ATGPaperIIINativeOnly
noncomputable section

def NativeModTheory (m : Nat) (p : FullFormula) : Prop := V0.Axiom p ∨ p=nativeOnly m

theorem actual_satisfies_native (G : Seed) (hm : 0<G.m) :
    Satisfies (hull G) (NativeModTheory G.m) := by
  intro p hp n s
  rcases hp with h | rfl
  · exact actual_satisfies_V0 G p h n s
  · exact (nativeOnly_iff _ (actual_satisfies_V0 G) G.m hm n s).mpr (actual_MOD G hm n s)

theorem standard_satisfies_native (m : Nat) (hm : 0<m) :
    Satisfies stdCanonical (NativeModTheory m) := by
  intro p hp n s
  rcases hp with h | rfl
  · exact std_satisfies_V0 p h n s
  · exact (nativeOnly_iff _ std_satisfies_V0 m hm n s).mpr (std_MOD_holds m hm n s)

/-- The actual finite-program omission condition gives the identical
two-sided independence for the specialized *single physical native trace*
syntax relative to V0 plus the source native trace grant. -/
theorem native_independence_of_avoidance (m q : Nat) (hm : 0<m) (hq : 0<q)
    (h : FiniteAvoidance m q) :
    ¬ Provable (NativeModTheory m) (nativeOnly q) ∧
      ¬ Provable (NativeModTheory m) (.not (nativeOnly q)) := by
  obtain ⟨G,hG,hfail⟩ := actual_seed_of_avoidance m q h
  constructor
  · have hmodel : Satisfies (hull G) (NativeModTheory m) := by
      rw [←hG]
      exact actual_satisfies_native G (by rwa [hG])
    let n : NEnv (hull G) := fun _=>baseNum G
    let s : SEnv (hull G) := fun _=>inputStr G
    apply countermodel_nonproof _ hmodel n s
    intro hn
    exact actual_omit_mod G q hq hfail
      ((nativeOnly_iff _ (actual_satisfies_V0 G) q hq n s).mp hn)
  · let n : NEnv stdCanonical := fun _=>stdCanonical.zero
    let s : SEnv stdCanonical := fun _=>⟨[],Or.inl rfl⟩
    exact countermodel_nonproof _ (standard_satisfies_native m hm) n s
      (fun hn=>hn ((nativeOnly_iff _ std_satisfies_V0 q hq n s).mpr (std_MOD_holds q hq n s)))

#print axioms actual_satisfies_native
#print axioms standard_satisfies_native
#print axioms native_independence_of_avoidance
end
end ATG.CoordinateResourcePrograms
