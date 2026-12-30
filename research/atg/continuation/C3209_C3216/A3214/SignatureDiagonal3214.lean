import NativeOuter2998
namespace A3214
open ATG.PaperII (Word)
open ATG.PaperII
open PaperI.Native
open ATG.PaperII.SaturatedSourceHull
open A2966 A2990 A2998
open ATG.PaperII.Loader ATG.PaperII.CanonicalRecords

theorem yes_withheld (E F u : Word) (A : Code) (raw : Word)
    (ha : parseMarked .decision E = some A) (hf : unmark F = some raw)
    (sign : ∀ r : NativeReply, NativeVerdict A r.degree raw r.elapsed r.trace r.clock r.yes → r.yes = true)
    (hmiss : ∀ a, RawParser.verify F a = false) :
    ∀ w z, nativeQ E F u w z = false := by
  intro w z
  cases h : nativeQ E F u w z
  · rfl
  · obtain ⟨r,B,g,_,_,hb,hg,hv,hs⟩ := nativeQ_sound E F u w z h
    rw [ha] at hb; cases hb
    rw [hf] at hg; cases hg
    have t := sign r hv
    simp [t,hmiss] at hs

theorem no_revealed (E F u w : Word) (A : Code) (raw : Word)
    (ha : parseMarked .decision E = some A) (hf : unmark F = some raw)
    (sign : ∀ r : NativeReply, NativeVerdict A r.degree raw r.elapsed r.trace r.clock r.yes → r.yes = false)
    (witness : RawParser.verify F w = true) :
    ∀ z, nativeQ E F u w z = false := by
  intro z
  cases h : nativeQ E F u w z
  · rfl
  · obtain ⟨r,B,g,_,_,hb,hg,hv,hs⟩ := nativeQ_sound E F u w z h
    rw [ha] at hb; cases hb
    rw [hf] at hg; cases hg
    have t := sign r hv
    simp [t,witness] at hs

theorem no_terminal (E F u : Word) (A : Code) (raw : Word)
    (ha : parseMarked .decision E = some A) (hf : unmark F = some raw)
    (noterm : ∀ r : NativeReply, ¬ NativeVerdict A r.degree raw r.elapsed r.trace r.clock r.yes) :
    ∀ w z, nativeQ E F u w z = false := by
  intro w z
  cases h : nativeQ E F u w z
  · rfl
  · obtain ⟨r,B,g,_,_,hb,hg,hv,_⟩ := nativeQ_sound E F u w z h
    rw [ha] at hb; cases hb
    rw [hf] at hg; cases hg
    exact (noterm r hv).elim

/-- Dominating clock and output-independent retained-size bound. -/
theorem clock_excludes (X k c t len : Nat)
    (hX : 1 ≤ X) (hc : c ≤ k)
    (timeout : X^k < t) (physical : t ≤ len) (paid : len ≤ X^c) : False := by
  have h := Nat.pow_le_pow_right hX hc
  omega

#print axioms yes_withheld
#print axioms no_revealed
#print axioms no_terminal
#print axioms clock_excludes
end A3214
