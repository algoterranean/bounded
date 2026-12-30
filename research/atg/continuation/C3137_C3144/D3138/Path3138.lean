import Std
namespace ATG.Path3138

-- A query index becomes a fixed constant after preceding observations match.
theorem fixed_index {X : Type} {read : X → Nat → Bool} (x y : X)
    (i : X → Nat) (h : i x=i y)
    (exact : read x (i x)=read y (i x)) :
    read x (i x)=read y (i y) := by
  rw [←h]
  exact exact

-- Conditional-on-prefix observations (including index computations) have
-- exactly the common target fiber, without preserving unchosen branches.
def Match {V : Type} (a : Nat→V) (target : Nat→V) (n : Nat) :=
  ∀ j<n, a j=target j

theorem path_fiber {V : Type} (a s target : Nat→V) (n : Nat)
    (h : ∀ i<n, Match a target i → a i=s i) :
    Match a target n ↔ Match s target n := by
  constructor
  · intro ha i hi
    rw [←h i hi (fun j hj => ha j (Nat.lt_trans hj hi))]
    exact ha i hi
  · intro hs i hi
    induction i using Nat.strongRecOn with
    | ind i ih =>
      have hpre : Match a target i := fun j hj => ih j hj (Nat.lt_trans hj hi)
      rw [h i hi hpre]
      exact hs i hi

-- Exact absolute clock cut into stable residual offset.
theorem offset_same (p u t : Nat) (h : t=p+u) :
    t-p=u := by omega

-- Piecewise affine router coordinate run, translation by new prep time.
theorem affine_offset (p a j : Nat) (x d : Int) :
    x+d*((p+a+j-p-a : Nat):Int)=x+d*(j:Int) := by
  have h : p+a+j-p-a=j := by omega
  rw [h]

-- Unique gate evaluation + path predicate degree budget after eliminating
-- gate variables. This is degree bookkeeping, not Warning proof itself.
theorem lifted_budget (h s rho degrees : Nat) :
    2*s+rho+degrees<h+s ↔ s+rho+degrees<h := by omega

#print axioms fixed_index
#print axioms path_fiber
#print axioms offset_same
#print axioms affine_offset
#print axioms lifted_budget
end ATG.Path3138
