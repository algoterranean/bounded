import Std

namespace ATG.C2417.L2421

def InfiniteOn (p : Nat → Prop) : Prop := ∀ n, ∃ m, n < m ∧ p m

/-- No compactness or target-model agreement hypothesis: the masked generator and
    row safety are the precise inputs of the finite-exception step. -/
theorem accepted_receipts_eventually_unsat {W : Type}
    (V : W → W → Bool) (F M : Nat → W) (H : Nat → Nat → W)
    (gate : Nat → Prop)
    (mask : ∀ m w, V (M m) w = true ↔ gate m ∧ V (F m) w = true)
    (io : InfiniteOn (fun m => ∃ w, V (M m) w = true) →
      ∃ j, InfiniteOn (fun m => V (M m) (H j m) = true))
    (safe : ∀ j, ∃ n, ∀ m, n < m → gate m → V (F m) (H j m) ≠ true) :
    ∃ n, ∀ m, n < m → gate m → ¬ ∃ w, V (F m) w = true := by
  classical
  by_cases h : ∃ n, ∀ m, n < m → gate m → ¬ ∃ w, V (F m) w = true
  · exact h
  · exfalso
    have inf : InfiniteOn (fun m => ∃ w, V (M m) w = true) := by
      intro n
      by_cases hn : ∃ m, n < m ∧ ∃ w, V (M m) w = true
      · exact hn
      · exfalso
        apply h
        refine ⟨n, ?_⟩
        intro m hnm hg hw
        obtain ⟨w, hw⟩ := hw
        exact hn ⟨m, hnm, w, (mask m w).mpr ⟨hg, hw⟩⟩
    obtain ⟨j, hj⟩ := io inf
    obtain ⟨n, hn⟩ := safe j
    obtain ⟨m, hm, hw⟩ := hj n
    exact hn m hm ((mask m _).mp hw).1 ((mask m _).mp hw).2

structure Large where
  mem : (Nat → Prop) → Prop
  proper : ¬ mem (fun _ => False)
  mono : ∀ {p q}, (∀ m, p m → q m) → mem p → mem q
  inter : ∀ {p q}, mem p → mem q → mem (fun m => p m ∧ q m)
  split : ∀ {p q}, mem (fun m => p m ∨ q m) → mem p ∨ mem q
  tails : ∀ n, mem (fun m => n < m)

/-- Correctness of the existential step, restricted to an enumerated witness
    hull and a single same-filter packet for every formula. -/
theorem ambient_exists_iff_hull {W : Type} (U : Large)
    (V : W → W → Bool) (F : Nat → W) (H : Nat → Nat → W)
    (gate : Nat → Nat → Prop)
    (coverage : ∃ a b, U.mem (fun m => V (F m) (H a m) = true ∨ gate b m))
    (negative_tail : ∀ b, ∃ n, ∀ m, n < m → gate b m → ¬ ∃ w, V (F m) w = true) :
    U.mem (fun m => ∃ w, V (F m) w = true) ↔
      ∃ a, U.mem (fun m => V (F m) (H a m) = true) := by
  constructor
  · intro hamb
    obtain ⟨a,b,hcov⟩ := coverage
    rcases U.split hcov with hp | hn
    · exact ⟨a,hp⟩
    · obtain ⟨n, ht⟩ := negative_tail b
      have hbad : U.mem (fun _ => False) := U.mono
        (fun m hm => ht m hm.2.1 hm.2.2 hm.1)
        (U.inter hamb (U.inter (U.tails n) hn))
      exact False.elim (U.proper hbad)
  · rintro ⟨a,ha⟩
    exact U.mono (fun m hm => ⟨H a m,hm⟩) ha

/-- A represented decoder is sufficient to transfer a strict bounded
    existential after the primitive native SAT agreement. No assumption of
    the final existential agreement. This instance works without choice. -/
theorem strict_exists_projection {W : Type}
    (U : Large) (V : W → W → Bool) (F : Nat → W) (H : Nat → Nat → W)
    (gate : Nat → Nat → Prop)
    (coverage : ∃ a b, U.mem (fun m => V (F m) (H a m) = true ∨ gate b m))
    (negative_tail : ∀ b, ∃ n, ∀ m, n < m → gate b m → ¬ ∃ w, V (F m) w = true)
    (bound : Nat → Nat) (matrix : Nat → Nat → Prop)
    (rep : (Nat → Nat) → Prop)
    (complete : ∀ m, (∃ y, y ≤ bound m ∧ matrix m y) →
      ∃ w, V (F m) w = true)
    (decode : ∀ a, ∃ y : Nat → Nat, rep y ∧
      U.mem (fun m => V (F m) (H a m) = true → y m ≤ bound m ∧ matrix m (y m))) :
    U.mem (fun m => ∃ y, y ≤ bound m ∧ matrix m y) ↔
      ∃ y : Nat → Nat, rep y ∧ U.mem (fun m => y m ≤ bound m ∧ matrix m (y m)) := by
  constructor
  · intro h
    have hA := U.mono complete h
    obtain ⟨a,ha⟩ := (ambient_exists_iff_hull U V F H gate coverage negative_tail).mp hA
    obtain ⟨y,hy,hd⟩ := decode a
    exact ⟨y,hy,U.mono (fun _ h => h.2 h.1) (U.inter ha hd)⟩
  · rintro ⟨y,hy,h⟩
    exact U.mono (fun m hm => ⟨y m,hm⟩) h

#print axioms strict_exists_projection
#print axioms accepted_receipts_eventually_unsat
#print axioms ambient_exists_iff_hull
end ATG.C2417.L2421
