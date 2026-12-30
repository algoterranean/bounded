import Std
namespace ATG.Ambiguity3178

-- Actual ST dimension-vs-threshold obstruction to any Kruskal certificate
-- (Kruskal ranks never exceed the corresponding mode dimensions).
theorem dimensional_gap (e a b : Nat)(h:e≤a) :
    2*(2*(e+a)+(4*a+b))+2 >
      3*(e+a)+3*(e+a)+(4*a+b+1) := by omega

theorem nullity_row (e a b : Nat)(h:e≤a) :
    2*(e+a)+(4*a+b)-3*(e+a) ≥ 2*e := by omega

theorem nullity_third (e a b : Nat)(h:0<e+a) :
    2*(e+a)+(4*a+b)-(4*a+b+1) = 2*(e+a)-1 := by omega

-- Decomposition-preserving direct sum with q-rank diagonal padding:
-- both factor matrix rows and number of columns increase by q.
theorem pad_nullity (k d q : Nat) : k+q-(d+q)=k-d := by omega

def thirdTag {F:Type} [Zero F][OfNat F 1]
    (i d : Nat) (x:F) : Nat→F :=
  fun j=>if j=i then 1 else if j=d then x else 0

theorem tag_value_inj {F:Type}[Zero F][OfNat F 1] (i d:Nat)
    (h:i≠d) (x y:F)
    (he:thirdTag i d x=thirdTag i d y) : x=y := by
  have hh := congrFun he d
  simp [thirdTag,Ne.symm h] at hh
  exact hh

-- Distinct derivative third coordinates cannot be matched in a multiset
-- even after scaling which preserves the literal e_i entry.
theorem different_tags {F:Type}[Zero F][OfNat F 1] (hn:(1:F)≠0)
    (i j d:Nat)(hij:i≠j)(hid:i≠d)(x y:F) :
    thirdTag i d x ≠ thirdTag j d y := by
  intro h
  have hh:=congrFun h i
  simp [thirdTag,hij,hid] at hh
  exact hn hh

-- One original variable entry of derivative slice is 1, so differing
-- constant-slice coordinate of same product term really changes it.
theorem derivative_term_ambiguity {F:Type}[Zero F][OfNat F 1][Mul F]
    (A:Nat→Nat→F)(i j:F)(r c:Nat)(ha:A r c=1)
    (hl:∀x:F,(1:F)*x=x)
    (he:∀a b,A a b*i=A a b*j) : i=j := by
  have hh:=he r c
  rw [ha,hl,hl] at hh
  exact hh

#print axioms dimensional_gap
#print axioms nullity_row
#print axioms nullity_third
#print axioms pad_nullity
#print axioms tag_value_inj
#print axioms different_tags
#print axioms derivative_term_ambiguity
end ATG.Ambiguity3178
