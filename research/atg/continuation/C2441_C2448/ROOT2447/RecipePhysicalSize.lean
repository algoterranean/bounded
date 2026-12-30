import RecipeCountable
import LengthBound
import PaperII

/-! Actual finite roster bounds, including the sum of all raw bit
lengths (not just number of rows). A recipe can have arbitrarily large
fixed degree but each individual recipe has a fixed polynomial bound. -/
namespace ATG.AdviceNative2431
open ATG.BinaryPVFormation ATG.BinaryPVCut Filter
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 2000000

/-- Uniform coordinate output-size bound for every advice choice in a
fixed actual formed recipe. -/
theorem roster_size : ∀ r : RecipeTree, ∃ k : Nat, ∀ m x, x∈roster m r → x.size≤(m+2)^k
  | .seed => by
    obtain ⟨k,hk⟩ := seed_size
    exact ⟨k,fun m x h => by simp [roster] at h; subst x; exact hk m⟩
  | .advice k => by
    refine ⟨k,fun m x h => ?_⟩
    exact (size_self_le x).trans (Nat.le_of_lt_succ (Finset.mem_range.mp h))
  | .formed c r => by
    obtain ⟨d,hd⟩:=G2436.code_size_bound c
    choose k hk using fun j => roster_size (r j)
    obtain ⟨K,hK⟩ := G2436.finite_max k
    let K' := K+1
    refine ⟨K'*d,fun m x hx => ?_⟩
    unfold roster at hx
    obtain ⟨a,ha,he⟩ := Finset.mem_image.mp hx
    rw [←he,Nat.pow_mul]
    refine hd _ ?_ _ ?_
    · have hp : 0<(m+2)^K := Nat.pow_pos (by omega)
      change 2≤(m+2)^(K+1)
      rw [Nat.pow_succ]
      exact (by omega : 2≤m+2).trans (Nat.le_mul_of_pos_left _ hp)
    · intro j
      exact (hk j m _ (Finset.mem_pi.mp ha j (Finset.mem_univ j))).trans
        (Nat.pow_le_pow_right (by omega) ((hK j).trans (by omega)))

def rawRoster (m : Nat) (r : RecipeTree) : Finset (List Bool) :=
  ((roster m r).image Nat.bits).filter (fun w =>
    (ATG.PaperII.RawParser.parse w).isSome)

theorem rawRoster_card (m : Nat) (r : RecipeTree) :
    (rawRoster m r).card≤(m+2)^(recipeExponent r) :=
  (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans (roster_card m r))

theorem rawRoster_size (r : RecipeTree) :
    ∃ k : Nat, ∀ m w, w∈rawRoster m r → w.length≤(m+2)^k := by
  obtain ⟨k,hk⟩:=roster_size r
  refine ⟨k,fun m w hw=>?_⟩
  obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp (Finset.mem_filter.mp hw).1
  rw [Nat.size_eq_bits_len]
  exact hk m x hx

theorem rawRoster_total_size (r : RecipeTree) :
    ∃ k : Nat, ∀ m, ∑ w ∈ rawRoster m r, (w.length+1) ≤ (m+2)^k := by
  obtain ⟨k,hk⟩:=rawRoster_size r
  refine ⟨recipeExponent r+k+1,fun m => ?_⟩
  rw [Nat.pow_succ,Nat.pow_add]
  have h : ∀ w ∈ rawRoster m r, w.length+1≤(m+2)^k*2 := by
    intro w hw
    have hh:=hk m w hw
    have hp : 1≤(m+2)^k:=Nat.one_le_pow _ _ (by omega)
    omega
  calc
    ∑ w ∈ rawRoster m r,(w.length+1) ≤ ∑ _w ∈ rawRoster m r, (m+2)^k*2 := Finset.sum_le_sum h
    _ = (rawRoster m r).card*((m+2)^k*2) := by simp
    _ ≤ (m+2)^(recipeExponent r)*((m+2)^k*2) :=
      Nat.mul_le_mul_right _ (rawRoster_card m r)
    _ ≤ (m+2)^(recipeExponent r)*(m+2)^k*(m+2) := by
      rw [←Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (by omega)

theorem enumerated_raw_coverage (U : Ultrafilter Nat) (g : Nat→RecipeTree)
    (hg : Function.Surjective g) {x : Seq} (hx : represented U x)
    (hlegal : ∀ᶠ m in (U : Filter Nat), (ATG.PaperII.RawParser.parse (x m).bits).isSome = true) :
    ∃ i : Nat, ∀ᶠ m in (U : Filter Nat), (x m).bits ∈ rawRoster m (g i) := by
  obtain ⟨r,hr,_⟩:=represented_roster U hx
  obtain ⟨i,rfl⟩:=hg r
  exact ⟨i,(hr.and hlegal).mono (fun m h => Finset.mem_filter.mpr
    ⟨Finset.mem_image.mpr ⟨x m,h.1,rfl⟩,h.2⟩)⟩

#print axioms roster_size
#print axioms rawRoster_card
#print axioms rawRoster_size
#print axioms rawRoster_total_size
#print axioms enumerated_raw_coverage
end
end ATG.AdviceNative2431
