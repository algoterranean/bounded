import PaperIIPCM
import Mathlib.ModelTheory.Satisfiability

/-!
Paper II Rev941 §5: actual nonprincipal ultrafilter from nested infinite
coverage regions. Combined with PaperIIPCM's finite-prefix theorem, gives
LCC under the explicit learner event, tailoring/checker, and FP closure
interfaces. It is not a concrete native learner or canonical arithmetic
model realization.
-/
namespace ATG.PaperII.PCMFiniteModel
open Set Filter
open PCMFinite

theorem descending_subset (S : Nat → Nat → Prop)
    (desc : ∀ i m, S (i+1) m → S i m) {i j : Nat} (hij : i ≤ j) :
    ∀ m, S j m → S i m := by
  intro m hm
  induction j using Nat.strongRecOn with
  | ind j ih =>
    by_cases he : i = j
    · simpa [he] using hm
    · have hlt : i < j := by omega
      have hpos : 0 < j := by omega
      have hj : j-1+1 = j := by omega
      have hprev : S (j-1) m := desc (j-1) m (by rw [hj]; exact hm)
      exact ih (j-1) (by omega) (by omega) hprev

def regionTail (S : Nat → Nat → Prop) (i n : Nat) : Set Nat :=
  {m | S i m ∧ n < m}

def nestedBasis (S : Nat → Nat → Prop)
    (desc : ∀ i m, S (i+1) m → S i m) : FilterBasis Nat where
  sets := {z | ∃ i n, z = regionTail S i n}
  nonempty := ⟨regionTail S 0 0,0,0,rfl⟩
  inter_sets := by
    intro x y hx hy
    obtain ⟨i,n,rfl⟩ := hx
    obtain ⟨j,k,rfl⟩ := hy
    refine ⟨regionTail S (max i j) (max n k),⟨max i j,max n k,rfl⟩,?_⟩
    intro m hm
    change S (max i j) m ∧ max n k < m at hm
    exact ⟨⟨descending_subset S desc (by omega : i ≤ max i j) m hm.1,by omega⟩,
      ⟨descending_subset S desc (by omega : j ≤ max i j) m hm.1,by omega⟩⟩

theorem nested_neBot (S : Nat → Nat → Prop)
    (desc : ∀ i m, S (i+1) m → S i m) (hi : ∀ i, InfiniteOn (S i)) :
    (nestedBasis S desc).filter.NeBot := by
  constructor
  intro hb
  have hempty : (∅ : Set Nat) ∈ (nestedBasis S desc).filter := by
    rw [hb]
    exact Filter.mem_bot
  obtain ⟨z,⟨i,n,rfl⟩,hsub⟩ :=
    ((nestedBasis S desc).mem_filter_iff).mp hempty
  obtain ⟨m,hm,hs⟩ := hi i n
  exact hsub ⟨hs,hm⟩

/-- Genuine Mathlib ultrafilter on every selected neighborhood and every
    cofinite length tail. No effective common good set is assumed. -/
theorem nested_ultrafilter (S : Nat → Nat → Prop)
    (desc : ∀ i m, S (i+1) m → S i m) (hi : ∀ i, InfiniteOn (S i)) :
    ∃ U : Ultrafilter Nat, (∀ i, {m | S i m} ∈ (U : Filter Nat)) ∧
      (∀ n, {m : Nat | n < m} ∈ (U : Filter Nat)) := by
  let C := nestedBasis S desc
  have hc : C.filter.NeBot := nested_neBot S desc hi
  obtain ⟨U,hU⟩ := Filter.exists_ultrafilter_iff.mpr hc
  refine ⟨U,?_,?_⟩
  · intro i
    apply hU
    apply Filter.mem_of_superset (C.mem_filter_of_mem
      (show regionTail S i 0 ∈ C from ⟨i,0,rfl⟩))
    exact fun _ hm => hm.1
  · intro n
    apply hU
    apply Filter.mem_of_superset (C.mem_filter_of_mem
      (show regionTail S 0 n ∈ C from ⟨0,n,rfl⟩))
    exact fun _ hm => hm.2

/-- Actual Mathlib Ultrafilter realizes the earlier core's Large laws. -/
def asLarge (U : Ultrafilter Nat) : Large Nat where
  mem p := {m | p m} ∈ (U : Filter Nat)
  whole := Filter.univ_mem
  proper := Filter.empty_notMem _
  mono h hp := Filter.mem_of_superset hp h
  inter h₁ h₂ := Filter.inter_mem h₁ h₂
  split := by
    intro p q h
    exact Ultrafilter.union_mem_iff.mp h

variable {conflict : Nat → Nat → Nat → Prop}
variable {bound : Nat → Nat → Option Nat}
variable (E : Events conflict bound)
variable {W : Type}
variable (S : Nat → Nat → Bool) (V : W → W → Bool)
variable (g h : Nat → Nat → W) (Q : Nat → Nat → W → W → Bool)
variable (R : Nat → W → W → Bool)
variable (FP : (Nat → W) → Prop) (PSet : (Nat → Prop) → Prop)
variable (PartialComputable : (Nat → Option Nat) → Prop)

/-- PCM implies representative LCC in a real nonprincipal ultrafilter,
    conditional on the actual effective learner/certificate interfaces
    and routine closure displayed in the arguments. -/
theorem pcm_lcc_actual_ultrafilter
    (pcm : PCM V FP PSet h PartialComputable)
    (gFP : ∀ i, FP (g i))
    (tailored : Tailoring (conflict:=conflict) (bound:=bound) S V g h Q PSet PartialComputable)
    (certifies : CertificateCompleteness E S V g h Q R)
    (positiveP : ∀ N i j, PSet N → PSet (fun m => N m ∧ V (g i m) (h j m) = true))
    (permitP : ∀ r, PSet (fun m => permit E S r m = true))
    (tailP : ∀ S n, PSet S → PSet (fun m => S m ∧ n < m))
    (initP : PSet (fun _ => True))
    (conflictExact : ∀ r j m, conflict r j m ↔
      S r m = true ∧ ∃ F c, Q r m F c = true ∧ V F (h j m) = true)
    (checker_sound : ∀ m F cert, R m F cert = true →
      ∃ r c, permit E S r m = true ∧ Q r m F c = true ∧
        ∀ j, j < r → V F (h j m) = false) :
    ∃ U : Ultrafilter Nat, (∀ n, {m : Nat | n < m} ∈ (U : Filter Nat)) ∧
      LCC (asLarge U) g h V R := by
  let steps := selectSteps V g h R PSet
    (pcm_has_steps E S V g h Q R FP PSet PartialComputable pcm gFP tailored
      certifies positiveP permitP tailP)
  let initial : Region PSet := ⟨fun _ => True,initP,fun n => ⟨n+1,by omega,trivial⟩⟩
  let regions := fun i => (buildChain V g h R PSet steps initial i).pred
  obtain ⟨U,hregions,htails⟩ := nested_ultrafilter regions
    (chain_subset V g h R PSet steps initial)
    (fun i => (buildChain V g h R PSet steps initial i).infinite)
  refine ⟨U,htails,?_⟩
  exact chain_lcc V g h R PSet steps initial (asLarge U) hregions htails
    (uniform_eventual_compatibility E S V h Q R conflictExact checker_sound)

#print axioms descending_subset
#print axioms nested_neBot
#print axioms nested_ultrafilter
#print axioms asLarge
#print axioms pcm_lcc_actual_ultrafilter

end ATG.PaperII.PCMFiniteModel
