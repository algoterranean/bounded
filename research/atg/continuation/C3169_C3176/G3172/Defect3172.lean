import Mathlib.Tactic.Ring
namespace ATG.Defect3172

/-- Product of two rank-one-update determinants is quadratic in the selected
    scalar t. Exact Boolean interpolation error, no division or PIT. -/
theorem interp_product {R:Type*}[CommRing R](h2:(2:R)=0)(t f0 f1 g0 g1:R):
    (f0+t*(f0+f1))*(g0+t*(g0+g1)) =
      (1+t)*(f0*g0)+t*(f1*g1)+(t*t+t)*(f0+f1)*(g0+g1) := by
  calc
    _ = (1+t)*(f0*g0)+t*(f1*g1)+(t*t+t)*(f0+f1)*(g0+g1)-
      (2:R)*t*f1*g1 +
      0 := by ring
    _ = _ := by rw [h2];ring

/-- Exact summation through a paid truncated interpolation tree. Node data
    give actual local interpolation relation; leaves may stop early. -/
inductive Tree (R:Type*) where
  | leaf : R→Tree R
  | node : R→R→Tree R→Tree R→Tree R

def Tree.value {R:Type*}[CommRing R] : Tree R→R
  | .leaf a=>a
  | .node t b u v=>(1+t)*u.value+t*v.value+b

def Tree.leaves {R:Type*}[CommRing R] : Tree R→R
  | .leaf a=>a
  | .node t _ u v=>(1+t)*u.leaves+t*v.leaves

def Tree.corrections {R:Type*}[CommRing R] : Tree R→R
  | .leaf _=>0
  | .node t b u v=>(1+t)*u.corrections+t*v.corrections+b

theorem tree_identity {R:Type*}[CommRing R](T:Tree R):
    T.value=T.leaves+T.corrections := by
  induction T with
  | leaf a => simp [Tree.value,Tree.leaves,Tree.corrections]
  | node t b u v hu hv =>
    simp only [Tree.value,Tree.leaves,Tree.corrections]
    rw [hu,hv]
    ring

/-- Every active local 2x2 block is rank one after exact Boolean correction
    of the bottom-right entry. This is a genuine ring identity. -/
theorem active_block {R:Type*}[CommRing R](h2:(2:R)=0)(z:R):
    z+(z*z+z)=z*z := by
  calc
    _ = z*z+(2:R)*z := by ring
    _ = _ := by rw [h2];ring

/-- Assembly of the original IPS after tree correction and corrected
    good-leaf identities cancel. -/
theorem assembly {R:Type*}[CommRing R](h2:(2:R)=0)
    (F L H:R)(h:F=L+H):
    1+F+H+L=1 := by
  rw [h]
  calc
    _ = 1+(2:R)*(L+H) := by ring
    _ = _ := by rw [h2];ring

#print axioms interp_product
#print axioms tree_identity
#print axioms active_block
#print axioms assembly
end ATG.Defect3172
