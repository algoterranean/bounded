import Std
namespace ATG.Succinct3274

/-- Over F₂ a one-factor mutation changes the tensor by exactly one
rank-one product, even though the supplied term count is unchanged. -/
theorem one_factor_delta (x t y z : Bool) :
    Bool.xor (x && y && z) ((Bool.xor x t) && y && z) = (t && y && z) := by
  cases x <;> cases t <;> cases y <;> cases z <;> decide

theorem delta_zero_iff {I J K:Type} (f:I→Bool) (g:J→Bool) (h:K→Bool)
    (j:J)(k:K)(hg:g j=true)(hh:h k=true) :
    (∀ i u v, (f i && g u && h v)=false) ↔ ∀ i,f i=false := by
  constructor
  · intro hp i
    simpa [hg,hh] using hp i j k
  · intro hp i u v
    simp [hp i]

/-- A physically paid coordinate range containing a full low-bit period
makes the mutation zero exactly when all assignment-index bits are zero. -/
theorem covering_range (f:Nat→Bool) (m N:Nat) (hN:2^m≤N) :
    (∀i,i<N→f (i%2^m)=false) ↔ ∀a,a<2^m→f a=false := by
  constructor
  · intro h a ha
    have hlt:a<N:=Nat.lt_of_lt_of_le ha hN
    simpa [Nat.mod_eq_of_lt ha] using h a hlt
  · intro h i _
    exact h _ (Nat.mod_lt _ (Nat.two_pow_pos m))

theorem unchanged_prefix_of_terms (xs:List Bool)(i:Nat)(h:i<xs.length):
    xs[i]?=some xs[i] := by
  simp [List.getElem?_eq_getElem h]

#print axioms one_factor_delta
#print axioms delta_zero_iff
#print axioms covering_range
#print axioms unchanged_prefix_of_terms
end ATG.Succinct3274
