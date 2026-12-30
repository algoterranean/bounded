import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range
import Mathlib.Data.Nat.Basic
import Lean.Elab.Tactic.Omega

namespace OracleDiagonal2599

/-- Finite adaptive oracle execution. Leaves contain the entire checked output,
not just the producer's claimed response. -/
inductive QueryTree (Q Out : Type) where
  | leaf : Out → QueryTree Q Out
  | query : Q → QueryTree Q Out → QueryTree Q Out → QueryTree Q Out

namespace QueryTree
variable {Q Out : Type}
def run (a : Q → Bool) : QueryTree Q Out → Out
  | .leaf o => o
  | .query q t f => if a q then run a t else run a f

def trace (a : Q → Bool) : QueryTree Q Out → List Q
  | .leaf _ => []
  | .query q t f => q :: (if a q then trace a t else trace a f)

/-- Adaptive replay is unchanged by modifications outside its actual query path. -/
theorem replay (a b : Q → Bool) (t : QueryTree Q Out)
    (h : ∀ q ∈ trace a t, a q = b q) :
    run a t = run b t ∧ trace a t = trace b t := by
  induction t with
  | leaf o => simp [run, trace]
  | query q t f it iff =>
    have hq : a q = b q := h q (by simp [trace])
    cases ha : a q with
    | false =>
      have hb : b q = false := hq.symm.trans ha
      have hsub : ∀ z ∈ trace a f, a z = b z := by
        intro z hz
        exact h z (by simp [trace, ha, hz])
      obtain ⟨hr, ht⟩ := iff hsub
      simp [run, trace, ha, hb, hr, ht]
    | true =>
      have hb : b q = true := hq.symm.trans ha
      have hsub : ∀ z ∈ trace a t, a z = b z := by
        intro z hz
        exact h z (by simp [trace, ha, hz])
      obtain ⟨hr, ht⟩ := it hsub
      simp [run, trace, ha, hb, hr, ht]

/-- A fresh address among the first q+1 candidates is sufficient, even
if the full witness space is exponential. -/
theorem fresh_small (queried : Finset Nat) (q : Nat)
    (h : queried.card ≤ q) : ∃ x ≤ q, x ∉ queried := by
  have hc : queried.card < (Finset.range (q+1)).card := by simp; omega
  obtain ⟨x,hx,hn⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
  exact ⟨x, by have h := Finset.mem_range.mp hx; omega, hn⟩

/-- The stage's single flip cannot invalidate any simulated prefix of
producer plus actual receipt-checker executions. -/
theorem preserve_prefix {Q Out : Type} [DecidableEq Q]
    (a : Q → Bool) (ts : List (QueryTree Q Out)) (x : Q)
    (fresh : ∀ t ∈ ts, x ∉ trace a t) :
    ∀ t ∈ ts, let b := fun q => if q = x then true else a q
      run a t = run b t ∧ trace a t = trace b t := by
  intro t ht b
  apply replay
  intro q hq
  have hn : q ≠ x := by
    intro e
    subst q
    exact fresh t ht hq
  simp [b, hn]

end QueryTree

/-- Priority diagonalization: safety against each fixed witness program
removes each least surviving producer, hence removes all fixed producers
eventually on the designated cofinal region. -/
theorem eliminate_all (active : Nat → Prop) (success : Nat → Nat → Prop)
    (selected : Nat → Option Nat) (cap : Nat → Nat)
    (cap_event : ∀ j, ∃ b, ∀ m ≥ b, j ≤ cap m)
    (minimal : ∀ j m, active m → j ≤ cap m →
      (∀ i < j, ¬ success i m) → success j m → selected m = some j)
    (safe : ∀ j, ∃ b, ∀ m ≥ b, active m → selected m ≠ some j) :
    ∀ j, ∃ b, ∀ m ≥ b, active m → ¬ success j m := by
  have induction : ∀ j, ∃ b, ∀ m ≥ b, active m → ∀ i < j, ¬success i m := by
    intro j
    induction j with
    | zero => exact ⟨0, by omega⟩
    | succ j ih =>
      obtain ⟨b, hb⟩ := ih
      obtain ⟨c, hc⟩ := cap_event j
      obtain ⟨d, hd⟩ := safe j
      refine ⟨max b (max c d), ?_⟩
      intro m hm ha i hi
      have hb' : b ≤ m := by omega
      have hc' : c ≤ m := by omega
      have hd' : d ≤ m := by omega
      by_cases hj : i = j
      · subst i
        intro hs
        exact hd m hd' ha (minimal j m ha (hc m hc') (hb m hb' ha) hs)
      · exact hb m hb' ha i (by omega)
  intro j
  obtain ⟨b,hb⟩ := induction (j+1)
  exact ⟨b, fun m hm ha => hb m hm ha j (by omega)⟩

/-- If the stage index is reconstructed from its preserved transcript,
acceptance of its actual receipt and the inserted witness defeats the
fixed routine's eventual safety bound. -/
theorem safe_excludes_min (selected : Nat → Option Nat)
    (accept val : Nat → Nat → Prop)
    (active : Nat → Prop)
    (conflict : ∀ j m, active m → selected m = some j →
      accept j m ∧ val j m)
    (safety : ∀ j, ∃ b, ∀ m ≥ b, ¬(accept j m ∧ val j m)) :
    ∀ j, ∃ b, ∀ m ≥ b, active m → selected m ≠ some j := by
  intro j
  obtain ⟨b,hb⟩ := safety j
  exact ⟨b, fun m hm ha hs => hb m hm (conflict j m ha hs)⟩

#print axioms QueryTree.replay
#print axioms QueryTree.fresh_small
#print axioms QueryTree.preserve_prefix
#print axioms eliminate_all
#print axioms safe_excludes_min

end OracleDiagonal2599
