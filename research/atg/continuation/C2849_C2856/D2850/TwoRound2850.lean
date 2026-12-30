import PaperIIPCMNativeCert

namespace D2850
open ATG.PaperII ATG.PaperII.PCMNativeCert
open PaperI.Native

def Sat (F : Word) : Prop := ∃ a, RawParser.verify F a = true

def good (E F w : Word) (c : Cert) : Prop :=
  (decision E F c = some true ∧ Sat F) ∨
  (decision E F c = some false ∧ RawParser.verify F w = false)

theorem true_first_passes (E F : Word) (c : Cert) (b : Bool)
    (hd : decision E F c = some b)
    (h : b=true ↔ Sat F) : ∀ w, good E F w c := by
  intro w
  cases b with
  | true => exact Or.inl ⟨hd,h.mp rfl⟩
  | false =>
    right
    refine ⟨hd,?_⟩
    cases hw : RawParser.verify F w
    · rfl
    · have ht := h.mpr ⟨w,hw⟩
      contradiction

theorem fresh_submitted_passes (E F w : Word) (c : Cert)
    (hd : decision E F c = some (RawParser.verify F w)) :
    good E F w c := by
  cases hw : RawParser.verify F w
  · exact Or.inr ⟨by simpa [hw] using hd,hw⟩
  · exact Or.inl ⟨by simpa [hw] using hd,⟨w,hw⟩⟩

theorem two_round_passes (E F1 F2 w1 w2 : Word) (c1 c2 : Cert)
    (b : Bool)
    (h1 : decision E F1 c1 = some b)
    (hs : b=true ↔ Sat F1)
    (hrep : F2=F1 → c2=c1)
    (hfresh : F2≠F1 → decision E F2 c2 = some (RawParser.verify F2 w2)) :
    good E F1 w1 c1 ∧ good E F2 w2 c2 := by
  refine ⟨true_first_passes E F1 c1 b h1 hs w1,?_⟩
  by_cases he : F2=F1
  · have hc := hrep he
    rw [he,hc]
    exact true_first_passes E F1 c1 b h1 hs w2
  · exact fresh_submitted_passes E F2 w2 c2 (hfresh he)

theorem clock_budget (n d A elapsed : Nat) (hA : A≤d)
    (h : elapsed ≤ 2^(d-A)*(n+2)^A) : elapsed ≤ (n+2)^d := by
  calc
    elapsed ≤ 2^(d-A)*(n+2)^A := h
    _ ≤ (n+2)^(d-A)*(n+2)^A := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)
    _ = (n+2)^d := by rw [←Nat.pow_add]; congr 1; omega

#print axioms true_first_passes
#print axioms fresh_submitted_passes
#print axioms two_round_passes
#print axioms clock_budget
end D2850
