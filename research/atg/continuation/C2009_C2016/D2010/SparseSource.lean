import Std
namespace D2010

def aux : Bool → List Bool → List Bool
  | _,[] => []
  | p,a::as => let z:=p && !a; z::aux z as

def chain : Bool → List Bool → List Bool → Bool
  | p,[],[] => !p
  | p,a::as,z::zs => (!p || a || z) && chain z as zs
  | _,_,_ => false

theorem chain_forward (p : Bool) (as : List Bool) :
    chain p as (aux p as) = (!p || as.any id) := by
  induction as generalizing p with
  | nil => cases p <;> rfl
  | cons a as ih =>
    cases p <;> cases a <;> simp [chain,aux,ih]

theorem chain_backward (p : Bool) (as zs : List Bool) :
    chain p as zs = true → (!p || as.any id) = true := by
  induction as generalizing p zs with
  | nil => cases zs <;> cases p <;> simp [chain]
  | cons a as ih =>
    cases zs with
    | nil => simp [chain]
    | cons z zs =>
      cases p with
      | false => simp
      | true =>
        cases a with
        | true => simp
        | false =>
          cases z with
          | false => simp [chain]
          | true =>
            intro h
            have h2 : chain true as zs = true := by simpa [chain] using h
            simpa using ih true zs h2

theorem implications_transitive (a b c : Bool)
    (h₁ : a=true → b=true) (h₂ : b=true → c=true) :
    a=true → c=true := fun h => h₂ (h₁ h)

theorem two_way_copy (a b : Bool)
    (h₁ : a=true → b=true) (h₂ : b=true → a=true) : a=b := by
  cases a <;> cases b <;> simp at *

theorem occurrence_cap (a b c : Nat) (ha:a≤1) (hb:b≤1) (hc:c≤1) : a+b+c≤3 := by omega

theorem dense_aux_disjoint (i j L : Nat) (hi:i<L) (hj:j<L) :
    i ≠ L+j := by omega

theorem reverse_sign_count (xs : List Bool) :
    (xs.reverse.filter id).length = (xs.filter id).length := by
  simp [List.filter_reverse]

#print axioms chain_forward
#print axioms chain_backward
#print axioms implications_transitive
#print axioms two_way_copy
#print axioms occurrence_cap
#print axioms dense_aux_disjoint
#print axioms reverse_sign_count
end D2010
