import Std
namespace R2273

-- Coordinate count from rank-nullity of the relation space and its
-- projection to each side. All dimensions are explicit hypotheses.
theorem cut_dimension (nI nJ rI rJ r aI aJ a j : Nat)
    (hI:aI+r=nI+rJ) (hJ:aJ+r=nJ+rI)
    (ha:a+r=nI+nJ) (hj:j+a=aI+aJ) :
    j+r=rI+rJ := by omega

-- A decomposed boundary point admits consistent evaluation whenever
-- the two local functionals agree on their common difference.
theorem eval_glue (u v u' v' fu fv fu' fv' : Int)
    (_hy:u+v=u'+v') (h:fu-fu'=fv'-fv) :
    fu+fv=fu'+fv' := by omega

theorem boundary_split (x y z : Int) (h:x+y=z) :
    x=z-y ∧ y=z-x := by omega

def dot : List Int → List Int → Int
| a::as,b::bs=>a*b+dot as bs
| _,_=>0

theorem dot_scale (c:Int)(a b:List Int) :
    dot (a.map (c*·)) b=c*dot a b := by
  induction a generalizing b with
  | nil=>simp [dot]
  | cons x xs ih=>
    cases b with
    | nil=>simp [dot]
    | cons y ys=>simp [dot,ih,Int.mul_add,Int.mul_assoc]

def vadd : List Int→List Int→List Int
| a::as,b::bs => (a+b)::vadd as bs
| _,_=>[]

theorem dot_add (a b z:List Int) (h:a.length=b.length) :
    dot (vadd a b) z=dot a z+dot b z := by
  induction a generalizing b z with
  | nil=>cases b <;> simp_all [dot,vadd]
  | cons x xs ih=>
    cases b with
    | nil=>simp at h
    | cons y ys=>
      cases z with
      | nil=>simp [dot,vadd]
      | cons w ws=>
        simp only [List.length_cons,Nat.succ.injEq] at h
        simp only [dot,vadd,ih ys ws h,Int.add_mul]
        omega

theorem coherent_mode_count (p m r h : Nat) (hh : h+r=m) :
    p^h*p^r=p^m := by rw [←Nat.pow_add,hh]

theorem parity_square (a t : Bool) : (a.xor t).xor t=a := by
  cases a <;> cases t <;> decide

theorem full_count_support (x B q : Nat) (hx:x≤2^B) (hq:2^B<q) :
    x%q=x := Nat.mod_eq_of_lt (by omega)

#print axioms cut_dimension
#print axioms eval_glue
#print axioms boundary_split
#print axioms dot_scale
#print axioms dot_add
#print axioms coherent_mode_count
#print axioms parity_square
#print axioms full_count_support
end R2273
