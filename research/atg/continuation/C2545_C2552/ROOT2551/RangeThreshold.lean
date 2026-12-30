import Std
namespace Range2551

/-- A finite KPT strategy cannot have all its literal proposals hit.
If each attempted recovery is complete on the range, a failed attempt is
an actual omitted truth-table prefix. -/
theorem collapse_false_recovery {I C Y : Type}
    (Hit : C → Y → Prop) (ask : I → Y) (reply : I → C)
    (winning : ¬ ∀ i, Hit (reply i) (ask i))
    (recover : ∀ i, (∃ c, Hit c (ask i)) → Hit (reply i) (ask i)) :
    ∃ i, ∀ c, ¬ Hit c (ask i) := by
  classical
  apply Classical.byContradiction
  intro h
  apply winning
  intro i
  apply recover i
  apply Classical.byContradiction
  intro hnone
  apply h
  exact ⟨i, fun c hc => hnone ⟨c,hc⟩⟩

/-- The actual sequence can be scanned with a decidable hit test: if all
computed candidate replies pass, no failure is returned. -/
def firstFail {Y C : Type} (hit : C → Y → Bool) : List (Y × C) → Option Y
  | [] => none
  | (y,c)::xs => if hit c y then firstFail hit xs else some y

theorem firstFail_none {Y C : Type} (hit : C → Y → Bool) (xs : List (Y×C))
    (h : firstFail hit xs = none) :
    ∀ p ∈ xs, hit p.2 p.1 = true := by
  induction xs with
  | nil => simp
  | cons p ps ih =>
    rcases p with ⟨y,c⟩
    simp only [firstFail] at h
    split at h
    · rename_i hc
      intro q hq
      simp only [List.mem_cons] at hq
      cases hq with
      | inl he => simpa [he] using hc
      | inr hr => exact ih h q hr
    · contradiction

theorem firstFail_sound {Y C : Type} (hit : C → Y → Bool)
    (xs : List (Y×C)) (y : Y)
    (h : firstFail hit xs = some y) :
    ∃ c, (y,c) ∈ xs ∧ hit c y = false := by
  induction xs with
  | nil => simp [firstFail] at h
  | cons p ps ih =>
    rcases p with ⟨z,d⟩
    simp only [firstFail] at h
    split at h
    · obtain ⟨c,hc,hf⟩ := ih h
      exact ⟨c, List.mem_cons_of_mem _ hc,hf⟩
    · rename_i hc
      have he : z = y := Option.some.inj h
      subst z
      exact ⟨d,by simp, Bool.not_eq_true _ |>.mp hc⟩

theorem firstFail_actual_avoid {Y C : Type} (hit : C → Y → Bool)
    (xs : List (Y×C)) (y : Y)
    (h : firstFail hit xs = some y)
    (recover : ∀ z c, (z,c) ∈ xs → (∃ d, hit d z = true) → hit c z = true) :
    ∀ d, hit d y = false := by
  obtain ⟨c,hc,hf⟩ := firstFail_sound hit xs y h
  intro d
  cases hd : hit d y with
  | false => rfl
  | true => exact False.elim (Bool.noConfusion (hf.symm.trans (recover y c hc ⟨d,hd⟩)))

/-- Embedding a small truth-table circuit into an actual prefix circuit
costs no extra gates; a missing actual prefix transfers hardness. -/
theorem embed_missing {S T : Type} (sizeS : S → Nat) (sizeT : T → Nat)
    (hitS : S → Prop) (hitT : T → Prop) (embed : S → T)
    (cost : ∀ c, sizeT (embed c) ≤ sizeS c)
    (sem : ∀ c, hitS c → hitT (embed c))
    (budget : Nat) (missing : ∀ c, sizeT c ≤ budget → ¬ hitT c) :
    ∀ c, sizeS c ≤ budget → ¬ hitS c := by
  intro c hc hs
  exact missing (embed c) (Nat.le_trans (cost c) hc) (sem c hs)

/-- Restricting high input bits to zero may cost one explicit zero gate
in the literal circuit encoding. -/
theorem restrict_hard {S T : Type} (sizeS : S → Nat) (sizeT : T → Nat)
    (hitS : S → Prop) (hitT : T → Prop) (restrict : T → S)
    (cost : ∀ c, sizeS (restrict c) ≤ sizeT c + 1)
    (sem : ∀ c, hitT c → hitS (restrict c))
    (budget : Nat) (hard : ∀ c, sizeS c ≤ budget+1 → ¬ hitS c) :
    ∀ c, sizeT c ≤ budget → ¬ hitT c := by
  intro c hc ht
  apply hard (restrict c)
  · exact Nat.le_trans (cost c) (Nat.add_le_add_right hc _)
  · exact sem c ht

/-- With a collected word for the missing-prefix bit oracle, the compact
mismatch-index oracle gives a direct range-avoidance witness. -/
theorem mismatch_collection {C Y J : Type}
    (Hit : C → Y → Prop) (bit : Y → J → Bool) (out : C → J → Bool)
    (B : J → Bool) (refute : C → J)
    (mismatch : ∀ c, out c (refute c) ≠ B (refute c))
    (evalHit : ∀ c y, Hit c y → ∀ j, out c j = bit y j)
    (y : Y) (collect : ∀ j, bit y j = B j) :
    ∀ c, ¬ Hit c y := by
  intro c hc
  exact mismatch c ((evalHit c y hc (refute c)).trans (collect (refute c)))

#print axioms collapse_false_recovery
#print axioms firstFail_none
#print axioms firstFail_sound
#print axioms firstFail_actual_avoid
#print axioms embed_missing
#print axioms restrict_hard
#print axioms mismatch_collection
end Range2551
