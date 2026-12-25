import GuardedCompactExactEffectivity
import GuardedCompactFiber
import Mathlib.Analysis.SpecificLimits.Basic

set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
namespace ATG.GuardedResourcePrograms
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATGPaperIII
open Set Filter
open scoped Topology
noncomputable section

/-- Explicit isolated rational frontier parameters, all accumulating at
the lower fixed endpoint. Compare the actual theorem sets, not just
abstract compact profiles. -/
def fiberIndex (n : Nat) : ℝ := 1/4 + (1/40:ℝ)/(n+1)

theorem fiberIndex_bounds (n : Nat) : (1/4:ℝ)<fiberIndex n ∧ fiberIndex n<3/10 := by
  have hpos : 0<(n:ℝ)+1 := by positivity
  have h₁ : 0<(1/40:ℝ)/(n+1) := div_pos (by norm_num) hpos
  have h₂ : (1/40:ℝ)/(n+1)≤1/40 := (div_le_iff₀ hpos).mpr (by
    have hn : 0≤(n:ℝ) := Nat.cast_nonneg n
    nlinarith)
  unfold fiberIndex
  exact ⟨by linarith,by linarith⟩

theorem fiberIndex_strictAnti : StrictAnti fiberIndex := by
  intro i j hij
  unfold fiberIndex
  have h : (i:ℝ)+1<(j:ℝ)+1 := by exact_mod_cast Nat.add_lt_add_right hij 1
  exact add_lt_add_right ((div_lt_div_iff_of_pos_left (by norm_num : (0:ℝ)<1/40) (by positivity) (by positivity)).mpr h) _

theorem fiberIndex_tendsto : Tendsto fiberIndex atTop (𝓝 (1/4:ℝ)) := by
  have h : Tendsto (fun n : Nat=>1/((n:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h' := (tendsto_const_nhds (x:=(1/40:ℝ))).mul h
  convert (tendsto_const_nhds (x:=(1/4:ℝ))).add h' using 1
  · funext n
    simp [fiberIndex,div_eq_mul_inv]
  · simp

def cantorFiber (S : Set Nat) : Set ResourcePoint :=
  {frontierPoint (1/4),frontierPoint (3/10)} ∪ frontierPoint '' (fiberIndex '' S)

theorem cantorFiber_endpoint_lo (S : Set Nat) : frontierPoint (1/4)∈cantorFiber S := by simp [cantorFiber]
theorem cantorFiber_endpoint_hi (S : Set Nat) : frontierPoint (3/10)∈cantorFiber S := by simp [cantorFiber]
theorem cantorFiber_point (S : Set Nat) (n : Nat) :
    frontierPoint (fiberIndex n)∈cantorFiber S ↔ n∈S := by
  constructor
  · rintro (h|h)
    · have hh := fiberIndex_bounds n
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
      rcases h with h|h
      · have he : fiberIndex n=(1/4:ℝ):=congrArg Prod.snd h
        linarith
      · have he : fiberIndex n=(3/10:ℝ):=congrArg Prod.snd h
        linarith
    · obtain ⟨x,⟨j,hj,rfl⟩,he⟩:=h
      have hval : fiberIndex j=fiberIndex n := congrArg Prod.snd he
      exact (fiberIndex_strictAnti.injective hval) ▸ hj
  · intro h
    exact Or.inr ⟨_,⟨n,h,rfl⟩,rfl⟩

theorem cantorFiber_proper (S : Set Nat) : ∀ u∈cantorFiber S,properPoint u := by
  intro u hu
  rcases hu with hu|⟨x,⟨n,hn,rfl⟩,rfl⟩
  · simp at hu
    rcases hu with rfl|rfl <;> norm_num [properPoint,frontierPoint]
  · have h:=fiberIndex_bounds n
    unfold properPoint frontierPoint
    dsimp
    exact ⟨by linarith [h.2],by linarith [h.1],by linarith [h.1],by linarith [h.2]⟩

theorem cantorFiber_compact (S : Set Nat) : IsCompact (cantorFiber S) := by
  classical
  let f : Nat→ResourcePoint := fun n=>if n∈S then frontierPoint (fiberIndex n) else frontierPoint (1/4)
  have hc : Continuous frontierPoint := (continuous_const.sub continuous_id).prodMk continuous_id
  have hf : Tendsto (fun n=>frontierPoint (fiberIndex n)) atTop (𝓝 (frontierPoint (1/4))) :=
    hc.continuousAt.tendsto.comp fiberIndex_tendsto
  have h : Tendsto f atTop (𝓝 (frontierPoint (1/4))) := by
    rw [Filter.tendsto_def]
    intro U hU
    have hmem : frontierPoint (1/4)∈U := mem_of_mem_nhds hU
    have hev : ∀ᶠ n in atTop,frontierPoint (fiberIndex n)∈U := hf hU
    filter_upwards [hev] with n hn
    change f n∈U
    by_cases hs:n∈S
    · simpa only [f,hs,if_pos] using hn
    · simpa only [f,hs,if_neg] using hmem
  have hk : IsCompact (insert (frontierPoint (1/4)) (range f)) := h.isCompact_insert_range
  have he : cantorFiber S=insert (frontierPoint (3/10)) (insert (frontierPoint (1/4)) (range f)) := by
    ext u
    constructor
    · rintro (hu|⟨x,⟨n,hn,rfl⟩,rfl⟩)
      · simpa using hu.elim (fun h=>Or.inr (Or.inl h)) (fun h=>Or.inl h)
      · exact Or.inr (Or.inr ⟨n,by simp [f,hn]⟩)
    · rintro (rfl|rfl|⟨n,rfl⟩)
      · exact cantorFiber_endpoint_hi S
      · exact cantorFiber_endpoint_lo S
      · by_cases hn:n∈S
        · simpa [f,hn] using (cantorFiber_point S n).mpr hn
        · simpa [f,hn] using cantorFiber_endpoint_lo S
  rw [he]
  exact hk.insert _

def cantorFiberTheory (p q : Nat) (S : Set Nat) : Theory := compactCommon p q (cantorFiber S)

/-- Exact order of actual theories is reverse inclusion of the arbitrary
subset of isolated coordinates. Fixed endpoint spectra unchanged. -/
theorem cantorFiberTheory_order (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q)
    (S T : Set Nat) : Incl (cantorFiberTheory p q S) (cantorFiberTheory p q T) ↔ T⊆S := by
  constructor
  · intro H n hn
    obtain ⟨u,hu,hd⟩:=((actual_compact_order p q hpq (cantorFiber S) (cantorFiber T)
      (cantorFiber_compact S) (cantorFiber_proper S) (cantorFiber_proper T)).mp H)
      (frontierPoint (fiberIndex n)) ((cantorFiber_point T n).mpr hn)
    have he : u=frontierPoint (fiberIndex n) := by
      rcases hu with h|⟨x,⟨j,hj,rfl⟩,rfl⟩
      · have hb:=fiberIndex_bounds n
        simp at h
        rcases h with rfl|rfl
        · have h:=frontierPoint_dominates_eq hd; linarith
        · have h:=frontierPoint_dominates_eq hd; linarith
      · rw [frontierPoint_dominates_eq hd]
    exact (cantorFiber_point S n).mp (he ▸ hu)
  · intro he z hz u hu
    apply hz u
    rcases hu with h|⟨x,⟨n,hn,rfl⟩,rfl⟩
    · exact Or.inl h
    · exact (cantorFiber_point S n).mpr (he hn)

theorem cantorFiberTheory_injective (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q) :
    Function.Injective (cantorFiberTheory p q) := by
  intro S T h
  apply Set.Subset.antisymm
  · exact (cantorFiberTheory_order p q hpq T S).mp (by rw [h];exact fun _ h=>h)
  · exact (cantorFiberTheory_order p q hpq S T).mp (by rw [h];exact fun _ h=>h)

#print axioms fiberIndex_strictAnti
#print axioms cantorFiber_point
#print axioms cantorFiber_compact
#print axioms cantorFiberTheory_order
#print axioms cantorFiberTheory_injective
end
end ATG.GuardedResourcePrograms
