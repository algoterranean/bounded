import Std
namespace Z1859
/-- Genuine overflow adds only a projected row exclusion to the original checker. -/
def Overflow {W A : Type} (Val : W → Prop) (row : W → A)
    (D : A → Prop) (w : W) : Prop := Val w ∧ ¬ D (row w)

theorem overflow_lift {W A : Type} (Val : W → Prop) (row : W → A)
    (D : A → Prop) (w : W) (h : Overflow Val row D w) : Val w := h.1

theorem missing_project {W A : Type} (Val : W → Prop) (row : W → A)
    (D : A → Prop) (w : W) (h : Val w) (hm : ¬ D (row w)) :
    Overflow Val row D w := ⟨h,hm⟩

/-- One stable owner has at most Q discoveries and Q solves. -/
theorem progress_discover (Q d p : Nat) (hd : d < Q) (hp : p ≤ d) :
    d+p < (d+1)+p ∧ (d+1)+p ≤ 2*Q := by omega

theorem progress_solve (Q d p : Nat) (hd : d ≤ Q) (hp : p < d) :
    d+p < d+(p+1) ∧ d+(p+1) ≤ 2*Q := by omega

/-- A retained row action factors through projection, regardless witness bytes. -/
theorem row_factor {W A S : Type} (row : W → A) (update : A → S)
    (u v : W) (h : row u = row v) : update (row u) = update (row v) := congrArg update h

#print axioms overflow_lift
#print axioms missing_project
#print axioms progress_discover
#print axioms progress_solve
#print axioms row_factor
end Z1859
