import PaperIIConePack

/-! Actual literal polynomial size of the packed one-word disjunction,
including malformed components (each is replaced by fixed contradiction).
This is a size result; native runtime for the decoder and fold remains
a separate implementation/FP closure argument. -/
namespace ATG.PaperII.ConeSize
open RawParser Selector ConeNative ConePack

theorem normalized_size (w : Word) :
    (encodeCNF (normalized w)).length ≤ w.length+7 := by
  unfold normalized
  cases h : parse w with
  | none =>
    simp
    have : (encodeCNF ([[]] : CNF)).length = 7 := by decide
    omega
  | some f =>
    simp
    rw [parse_sound h]
    omega

theorem normalized_budget (ws : List Word) :
    budget (ws.map normalized) ≤ (ws.map List.length).sum+7*ws.length := by
  induction ws with
  | nil => simp [budget]
  | cons w ws ih =>
    have h := normalized_size w
    simp only [List.map_cons,budget,List.sum_cons,List.length_cons]
    omega

theorem normalized_budget_packed (ws : List Word) :
    budget (ws.map normalized) ≤ 4*(encode ws).length := by
  have h := normalized_budget ws
  rw [encode_exact]
  omega

def poly (n : Nat) : Nat := 4*n+7+4*n*((4*n+3)*(3*(4*n+1)+6)+6)

theorem Dword_poly (z : Word) :
    (Dword z).length ≤ poly z.length := by
  cases h : decode z with
  | none =>
    simp [Dword,h,D,family,poly]
    have : (encodeCNF ([[]] : CNF)).length = 7 := by decide
    omega
  | some ws =>
    have he := decode_sound z ws h
    have hb := normalized_budget_packed ws
    rw [he] at hb
    have h1 := family_polynomial_size (ws.map normalized)
    have h2 := Nat.mul_le_mul (show budget (ws.map normalized)+3 ≤ 4*z.length+3 by omega)
      (show 3*(budget (ws.map normalized)+1)+6 ≤ 3*(4*z.length+1)+6 by omega)
    have h3 := Nat.mul_le_mul hb (show (budget (ws.map normalized)+3)*
        (3*(budget (ws.map normalized)+1)+6)+6 ≤ (4*z.length+3)*(3*(4*z.length+1)+6)+6 by omega)
    simp [Dword,h,D,poly]
    omega

#print axioms normalized_size
#print axioms normalized_budget
#print axioms normalized_budget_packed
#print axioms Dword_poly
end ATG.PaperII.ConeSize
