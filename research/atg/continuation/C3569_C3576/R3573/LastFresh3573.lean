import Std
namespace R3573

/-- Signed semantic part of actual Q after its physical checks pass.
    The reply Val and submitted challenge Val are distinct fields. -/
def Signed (yes reply challenge : Bool) : Prop :=
  (yes = true ∧ reply = true) ∨ (yes = false ∧ challenge = false)

theorem truthful (yes reply challenge : Bool)
    (hY : yes = true → reply = true)
    (hN : yes = false → challenge = false) :
    Signed yes reply challenge := by
  cases h : yes
  · exact Or.inr ⟨rfl, hN h⟩
  · exact Or.inl ⟨rfl, hY h⟩

theorem lastFresh (challenge : Bool) :
    Signed challenge challenge challenge := by
  cases challenge <;> simp [Signed]

theorem failedNo (yes reply challenge : Bool)
    (hY : yes = true → reply = true)
    (hf : ¬ Signed yes reply challenge) :
    yes = false ∧ challenge = true := by
  cases hy : yes <;> cases hc : challenge <;> simp_all [Signed]

/-- First occurrence is protected when small; otherwise it returns YES
    exactly on the original submitted witness. The same real sign on a
    later failure requires a large first occurrence and a new valid
    submitted witness, not failure of the fresh-query branch. -/
theorem failedReuse (small yes reply original current : Bool)
    (hY : yes = true → reply = true)
    (smallNo : small = true → yes = false → current = false)
    (largeFresh : small = false → yes = original)
    (hf : ¬ Signed yes reply current) :
    small = false ∧ yes = false ∧ original = false ∧ current = true := by
  obtain ⟨hn,hc⟩ := failedNo yes reply current hY hf
  have hs : small = false := by
    cases he : small
    · rfl
    · simp [he] at smallNo
      have hz := smallNo hn
      simp [hc] at hz
  exact ⟨hs,hn,(largeFresh hs).symm.trans hn,hc⟩

/-- Exact integer-root/padding side: if header has fixed polynomial
    bound and physical test size dominates d's larger power. -/
theorem paidPad (d b C N header : Nat)
    (hd : 1≤d) (hb : b≤C) (hcap : d^C≤N) (hh : header≤d^b) :
    header≤N := by
  exact Nat.le_trans hh (Nat.le_trans (Nat.pow_le_pow_right hd hb) hcap)

theorem paidRecord (d h t n : Nat) (hh : h≤d) (ht : t≤2^h) :
    t≤(n+2)^d := by
  exact Nat.le_trans ht (Nat.le_trans (Nat.pow_le_pow_right (by decide) hh)
    (Nat.pow_le_pow_left (by omega) d))

#print axioms truthful
#print axioms lastFresh
#print axioms failedNo
#print axioms failedReuse
#print axioms paidPad
#print axioms paidRecord
end R3573
