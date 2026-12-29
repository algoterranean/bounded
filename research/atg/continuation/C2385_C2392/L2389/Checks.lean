import Std
namespace L2389
def shiftAssign (w : List Bool) := false::w
def Lit := Nat × Bool
def valLit (w : List Bool) (l : Lit) : Bool :=
  w[l.1]? == some l.2
def shiftLit (l : Lit) : Lit := (l.1+1,l.2)
theorem shiftLiteral (w : List Bool) (l : Lit) :
    valLit (shiftAssign w) (shiftLit l)=valLit w l := by
  rcases l with ⟨i,b⟩
  rfl
theorem dropLiteral (a : Bool) (w : List Bool) (l : Lit) :
    valLit (a::w) (shiftLit l)=valLit w l := by
  rcases l with ⟨i,b⟩
  rfl
def valClause (w : List Bool) (c : List Lit) := c.any (valLit w)
def valCNF (w : List Bool) (f : List (List Lit)) := f.all (valClause w)
def shCNF (f : List (List Lit)) := f.map (List.map shiftLit)
theorem shiftClause (a : Bool) (w : List Bool) (c : List Lit) :
    valClause (a::w) (c.map shiftLit)=valClause w c := by
  induction c with
  | nil => rfl
  | cons l cs ih =>
    change (valLit (a::w) (shiftLit l) || valClause (a::w) (cs.map shiftLit)) =
      (valLit w l || valClause w cs)
    rw [dropLiteral, ih]
theorem shiftCNF (a : Bool) (w : List Bool) (f : List (List Lit)) :
    valCNF (a::w) (shCNF f)=valCNF w f := by
  induction f with
  | nil => rfl
  | cons c cs ih =>
    change (valClause (a::w) (c.map shiftLit) && valCNF (a::w) (shCNF cs)) =
      (valClause w c && valCNF w cs)
    rw [shiftClause, ih]
theorem exactWidth (w : List Bool) (v : Nat) (h : w.length=v) :
    (shiftAssign w).length=v+1 := by simp [shiftAssign,h]
theorem rawExpansion (m l : Nat) (h : 3*l≤m) : m+3*l≤2*m := by omega
theorem baseExpansion (m k : Nat) (h : k≤2*m) :
    k+2≤(m+2)^2 := by
  have h2 : 2*(m+2)≤(m+2)*(m+2) := Nat.mul_le_mul_right (m+2) (by omega)
  rw [Nat.pow_succ, Nat.pow_one]
  omega
#print axioms shiftLiteral
#print axioms dropLiteral
#print axioms shiftClause
#print axioms shiftCNF
#print axioms exactWidth
#print axioms rawExpansion
#print axioms baseExpansion
end L2389
