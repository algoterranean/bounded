import Std
namespace A1805

def add (a b : Bool) : Bool := Bool.xor a b

theorem gauge_cancel (base authentic filler : Bool)
    (h : authentic = filler) :
    add (add base authentic) filler = base := by
  cases base <;> cases authentic <;> cases filler <;> simp_all [add]

theorem residual_lift (base d z target : Bool)
    (h : z = add target d) :
    add (add base d) z = add base target := by
  cases base <;> cases d <;> cases z <;> cases target <;> simp_all [add]

theorem affine_stack_cancel {I : Type} (base authentic filler : I → Bool)
    (h : ∀ i, authentic i = filler i) :
    ∀ i, add (add (base i) (authentic i)) (filler i) = base i := by
  intro i
  exact gauge_cancel _ _ _ (h i)

theorem fiber_remains (Fiber Child : Bool → Prop) (b : Bool → Bool)
    (old : Bool) (hsub : ∀ h, Child h → Fiber h)
    (hconst : ∀ h, Fiber h → b h = old) :
    ∀ h, Child h → b h = old := by
  intro h hh
  exact hconst h (hsub h hh)

theorem branch_available {K R : Type} (feasible : K → Prop)
    (observe : K → R) (child : R → K → Prop)
    (h : ∀ k, feasible k → child (observe k) k) :
    ∀ k, feasible k → ∃ r, child r k := by
  intro k hk
  exact ⟨observe k,h k hk⟩

end A1805
