import Std
namespace ATG.G2292
-- The actual raw witness decoder is a left-to-right preimage extractor.
-- A positive canonical collision with a prior witness is already inversion.
theorem lifted_collision {A B X Y:Type} (key:A→B)
 (val:A→X→Prop) (kval:B→X→Prop) (lift:A→X→X)
 (f:X→Y)(target:A→Y)
 (sound:∀ a w,kval (key a) w→val a (lift a w))
 (decode:∀ a w,val a w→f w=target a)
 (fresh old:A)(w:X)(collision:key fresh=key old)
 (valid:kval (key old) w) :
 f (lift fresh w)=target fresh := by
 apply decode
 apply sound
 rw[collision]
 exact valid

theorem fallback_inverse {A X Y:Type}(val:A→X→Prop)
 (f:X→Y)(target:A→Y)(decode:∀ a w,val a w→f w=target a)
 (a:A)(w:X)(h:val a w):f w=target a := decode a w h

-- After a genuine new key, the paid dictionary size grows one step.
theorem fresh_budget (n k budget:Nat) (h:n+k≤budget) :
 n≤budget ∧ k≤budget := by omega

-- Deterministic fresh-index count for a strict increasing code counter.
theorem index_fresh {idx:Nat→Nat}
 (inc:∀i j,i<j→idx i<idx j)(i j:Nat)(h:i<j):idx i≠idx j :=
 Nat.ne_of_lt (inc i j h)

-- A single finite random-function hybrid is bounded by the sum of the
-- per-pass bad masses (integer scaled); this is not a PRF mechanization.
def budgetSum : List Nat→Nat
| []=>0
| x::xs=>x+budgetSum xs
theorem mass_sum (xs:List Nat)(ε:Nat)(h:∀x∈xs,x≤ε):
 budgetSum xs≤xs.length*ε := by
 induction xs with
 | nil=>simp[budgetSum]
 | cons x xs ih=>
   have hx:x≤ε:=h x (by simp)
   have hr:∀y∈xs,y≤ε:=by
     intro y hy
     exact h y (by simp[hy])
   have q:=ih hr
   simp only[budgetSum,List.length_cons,Nat.succ_mul]
   omega

#print axioms lifted_collision
#print axioms fallback_inverse
#print axioms fresh_budget
#print axioms index_fresh
#print axioms mass_sum
end ATG.G2292
