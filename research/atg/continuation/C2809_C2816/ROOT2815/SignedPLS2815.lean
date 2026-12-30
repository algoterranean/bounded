import PaperIIPCMNativeCert
namespace ATG.PaperII.SignedPLS2815
open PCMNativeCert
abbrev Checker := Word → Word → Bool

def Legal (F : Word) : Prop := ∃ c, RawParser.parse F = some c
def Sat (F : Word) : Prop := ∃ w, RawParser.verify F w = true
def Comp (P : Checker) : Prop := ∀ F, Legal F → ¬Sat F → ∃ p, P F p = true
def Signed (P : Checker) (F : Word) (b : Bool) (w : Word) : Prop :=
  if b then RawParser.verify F w = true else P F w = true

def Sound (P : Checker) : Prop := ∀ F p, P F p = true → ¬Sat F

/-- Ordinary completeness of a fixed proof system is precisely total signed
certificate search on legal CNFs, before any proof-length upper bound. -/
theorem complete_iff_signed (P : Checker) : Comp P ↔
    ∀ F, Legal F → ∃ b w, Signed P F b w := by
  constructor
  · intro h F hl
    by_cases hs : Sat F
    · obtain ⟨w,hw⟩ := hs
      exact ⟨true,w,by simp [Signed,hw]⟩
    · obtain ⟨p,hp⟩ := h F hl hs
      exact ⟨false,p,by simp [Signed,hp]⟩
  · intro h F hl hn
    obtain ⟨b,w,hw⟩ := h F hl
    cases b
    · exact ⟨w,by simpa [Signed] using hw⟩
    · exact False.elim (hn ⟨w,by simpa [Signed] using hw⟩)

theorem signed_decides (P : Checker) (hs : Sound P) (F w : Word) (b : Bool)
    (h : Signed P F b w) : (b = true ↔ Sat F) := by
  cases b
  · have hp : P F w = true := by simpa [Signed] using h
    simp [hs F w hp]
  · have hv : RawParser.verify F w = true := by simpa [Signed] using h
    simp [show Sat F from ⟨w,hv⟩]

/-- A true correct Boolean label with polynomially checked total certificates
is itself a sound and complete ordinary refutation verifier when label false. -/
def negativeChecker (isSol : Word → Word → Bool) (label : Word → Word → Bool)
    (F w : Word) : Bool := isSol F w && !label F w

theorem negative_sound (isSol label : Word → Word → Bool)
    (correct : ∀ F w, isSol F w = true → (label F w = true ↔ Sat F)) :
    Sound (negativeChecker isSol label) := by
  intro F w h
  simp only [negativeChecker,Bool.and_eq_true] at h
  intro hs
  have hv := (correct F w h.1).2 hs
  simp [hv] at h

theorem negative_complete (isSol label : Word → Word → Bool)
    (total : ∀ F, Legal F → ∃ w, isSol F w = true)
    (correct : ∀ F w, isSol F w = true → (label F w = true ↔ Sat F)) :
    Comp (negativeChecker isSol label) := by
  intro F hl hn
  obtain ⟨w, hw⟩ := total F hl
  have hv : label F w = false := by
    cases h : label F w
    · rfl
    · exact False.elim (hn ((correct F w hw).1 h))
  exact ⟨w,by simp [negativeChecker,hw,hv]⟩

-- Standard PLS composition potential. Each phase stores all previously
-- verified answer witnesses in its feasible state; advance only at an optimum.
def phaseCost (remaining radix inner : Nat) : Nat := remaining*radix+inner

theorem same_phase_decrease (remaining radix a b : Nat) (h : b < a) :
    phaseCost remaining radix b < phaseCost remaining radix a := by
  simp [phaseCost,h]

theorem next_phase_decrease (remaining radix old new : Nat) (hr : 0 < remaining)
    (hn : new < radix) : phaseCost (remaining-1) radix new < phaseCost remaining radix old := by
  unfold phaseCost
  have h : (remaining-1)*radix + radix = remaining*radix := by
    rw [← Nat.succ_mul,show (remaining-1).succ=remaining by omega]
  omega

/-- The logical induction shape of constructing a paid polynomial-length
query transcript from a bounded signed-query totality premise. The object
formula `OK` must be Sigma1^b; the Lean theorem does not assert this by itself. -/
theorem bounded_transcript {S : Type} (n bound : Nat) (len : S → Nat)
    (OK : Nat → S → Prop) (init : ∃ s, OK 0 s ∧ len s ≤ bound)
    (advance : ∀ i, i<n → ∀ s, OK i s → len s ≤ bound →
      ∃ t, OK (i+1) t ∧ len t ≤ bound) : ∃ s, OK n s ∧ len s ≤ bound := by
  have main : ∀ i, i≤n → ∃ s, OK i s ∧ len s ≤ bound := by
    intro i hi
    induction i with
    | zero => exact init
    | succ i ih =>
      obtain ⟨s,hs,hl⟩ := ih (by omega)
      exact advance i (by omega) s hs hl
  exact main n (by omega)

#print axioms bounded_transcript
#print axioms complete_iff_signed
#print axioms signed_decides
#print axioms negative_sound
#print axioms negative_complete
#print axioms same_phase_decrease
#print axioms next_phase_decrease
end ATG.PaperII.SignedPLS2815
