import PaperII
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Factorization.Basic
namespace A3078
open ATG.PaperII

theorem infinite_cell {C : Type} [Fintype C]
    (S : Nat → Prop) (classify : Nat → C) (hS : InfiniteOn S) :
    ∃ c, InfiniteOn (fun m => S m ∧ classify m = c) := by
  classical
  by_contra hn
  push_neg at hn
  have hb : ∀ c : C, ∃ n, ∀ m, n < m → ¬ (S m ∧ classify m = c) := by
    intro c
    have h := hn c
    unfold InfiniteOn at h
    push_neg at h
    exact h
  choose b hb using hb
  let N := Finset.univ.sup b
  obtain ⟨m,hm,hs⟩ := hS N
  have hm' : b (classify m) ≤ N := Finset.le_sup (f := b) (Finset.mem_univ _)
  exact hb (classify m) m (lt_of_le_of_lt hm' hm) ⟨hs,rfl⟩

/-- A proof-certified finite classifier of the *generator* suffices.
    The positive finder is not required to occur among clocked replay rows.
    No completion/coherence condition on the actual challenger is assumed. -/
theorem adaptive_cell_count {C W : Type} [Fintype C]
    (V : W → W → Bool) (g : Nat → W) (h : Nat → Nat → W)
    (candidate : Nat → Nat → W) (S : Nat → Prop) (classify : Nat → C)
    (hS : InfiniteOn S) (B : C → Nat)
    (localCert : ∀ c, (∃ k N, ∀ m, S m → classify m = c → N ≤ m →
          V (g m) (candidate k m) = true) ∨
       ∃ E : Finset Nat, E.card ≤ B c ∧
          ∀ j m, S m → classify m = c → V (g m) (h j m) = true → m ∈ E) :
    (∃ k, InfiniteOn (fun m => S m ∧ V (g m) (candidate k m) = true)) ∨
    ∃ c, InfiniteOn (fun m => S m ∧ classify m = c) ∧
      CountModulus V h g (fun m => S m ∧ classify m = c)
        (fun _ => some (B c)) := by
  obtain ⟨c,hc⟩ := infinite_cell S classify hS
  rcases localCert c with ⟨k,N,hk⟩ | ⟨E,hE,hmem⟩
  · left
    refine ⟨k,?_⟩
    intro n
    obtain ⟨m,hm,hs,he⟩ := hc (max n N)
    exact ⟨m,lt_of_le_of_lt (Nat.le_max_left ..) hm,hs,
      hk m hs he (le_of_lt (lt_of_le_of_lt (Nat.le_max_right ..) hm))⟩
  · right
    refine ⟨c,hc,?_⟩
    intro j _
    refine ⟨B c, rfl, E.toList, Finset.nodup_toList _, ?_, ?_⟩
    · simpa using hE
    · intro m hm hv
      rw [Finset.mem_toList]
      exact hmem j m hm.1 hm.2 hv

/-- Aggregate local precision permits the active prime to switch with length,
    tags, or history. Only the actual retained precisions are charged. -/
theorem aggregate_precision_zero {I : Type} [Fintype I]
    (p x t q e b : I → Nat)
    (hp : ∀ i, (p i).Prime)
    (hd : ∀ i, p i ^ q i ∣ x i ^ t i + e i)
    (he : ∀ i, p i ^ q i ∣ e i)
    (hb : ∀ i, x i ≠ 0 → (x i).factorization (p i) ≤ b i)
    (hbig : (∑ i, t i * b i) < ∑ i, q i) :
    ∃ i, x i = 0 := by
  classical
  by_contra hn
  push_neg at hn
  have hi : ∀ i, q i ≤ t i * b i := by
    intro i
    have hpow : p i ^ q i ∣ x i ^ t i := (Nat.dvd_add_iff_left (he i)).mpr (hd i)
    have hnon : x i ^ t i ≠ 0 := pow_ne_zero _ (hn i)
    have hv := ((hp i).pow_dvd_iff_le_factorization hnon).mp hpow
    rw [Nat.factorization_pow] at hv
    simp only [Finsupp.smul_apply, smul_eq_mul] at hv
    exact hv.trans (Nat.mul_le_mul_left _ (hb i (hn i)))
  exact (Nat.not_le_of_lt hbig) (Finset.sum_le_sum fun i _ => hi i)

#print axioms infinite_cell
#print axioms adaptive_cell_count
#print axioms aggregate_precision_zero
end A3078
