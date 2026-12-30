import PaperIIPCMNativeCert
namespace ATG.PaperII.SourceInfo2799
open PCMNativeCert

abbrev Query := Word × Word
/-- The decoder's enumerated challenge envelope need not supply a witness for
all satisfiable raws. It contains precisely hypothetical submitted challenges. -/
def choose (F : Word) : List Query → Option Word
 | [] => none
 | (G,w)::qs => if F == G && RawParser.verify F w then some w else choose F qs

theorem choose_sound (F : Word) (qs : List Query) (a : Word)
    (h : choose F qs = some a) : RawParser.verify F a = true := by
  induction qs with
  | nil => simp [choose] at h
  | cons q qs ih =>
    rcases q with ⟨G,w⟩
    by_cases hc : (F == G && RawParser.verify F w) = true
    · have both := hc
      simp only [Bool.and_eq_true] at both
      have hv := both.2
      simp [choose,hc] at h
      simpa [h] using hv
    · simp [choose,hc] at h
      exact ih h

theorem no_valid_if_none (F w : Word) (qs : List Query)
    (hm : (F,w) ∈ qs) (hn : choose F qs = none) : RawParser.verify F w = false := by
  induction qs with
  | nil => simp at hm
  | cons q qs ih =>
    rcases q with ⟨G,a⟩
    by_cases hc : (F == G && RawParser.verify F a) = true
    · simp [choose,hc] at hn
    · simp [choose,hc] at hn
      simp only [List.mem_cons,Prod.mk.injEq] at hm
      rcases hm with ⟨hF,hw⟩ | ht
      · subst G; subst a
        cases hv : RawParser.verify F w <;> simp_all
      · exact ih ht hn

def sign (F : Word) (qs : List Query) : Bool := (choose F qs).isSome

/-- Exact original marked-query polarity: the actual first YES certificate
has a separate genuine Val witness; a first NO needs the submitted challenge
not to verify. Static legality, degree, and marking handled by native cert. -/
def good (E F w : Word) (c : Cert) : Prop :=
  (decision E F c = some true ∧ ∃ a, RawParser.verify F a = true) ∨
  (decision E F c = some false ∧ RawParser.verify F w = false)

theorem every_listed_query_passes (E F w : Word) (qs : List Query) (c : Cert)
    (hm : (F,w) ∈ qs) (hd : decision E F c = some (sign F qs)) : good E F w c := by
  cases hc : choose F qs with
  | none =>
    right
    exact ⟨by simpa [sign,hc] using hd,no_valid_if_none F w qs hm hc⟩
  | some a =>
    left
    exact ⟨by simpa [sign,hc] using hd,⟨a,choose_sound F qs a hc⟩⟩

theorem clock_budget (n d A elapsed : Nat) (hA : A ≤ d)
    (h : elapsed ≤ 2^(d-A)*(n+2)^A) : elapsed ≤ (n+2)^d := by
  calc
    elapsed ≤ 2^(d-A)*(n+2)^A := h
    _ ≤ (n+2)^(d-A)*(n+2)^A := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)
    _ = (n+2)^d := by rw [← Nat.pow_add]; congr 1; omega

#print axioms choose_sound
#print axioms no_valid_if_none
#print axioms every_listed_query_passes
#print axioms clock_budget
end ATG.PaperII.SourceInfo2799
