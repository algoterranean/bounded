import CubeCharge
import SparseReceipt
open scoped BigOperators
namespace ATG.Degree2638

/-- Every label has its actual Boolean polynomial system after fixing
the label bits. A uniform hidden-degree certificate and a genuine
fiber-collision denial imply no true source witness. This is the
exact arithmetic+ambiguity rule, not a claim of an object-PV proof. -/
theorem source_fiber_safe {n:Nat}{Y:Type}
    (E:Y→List (List (Finset (Fin n)))) (b D s k:Nat)
    (hD:0<D) (hdeg:∀ y,PaidDegrees D (E y) b)
    (hk:k=0 ∨ (k-1)*D<n-b) (hgap:s<2^k)
    (hcollision:∀y,¬∃f:Fin (s+1)→(Fin n→Bool),
      Function.Injective f ∧ ∀j,∀p∈E y,xorBit (f j) p=false) :
    ∀(x:Fin n→Bool)(y:Y),¬∀p∈E y,xorBit x p=false:=by
  classical
  let V: (Fin n→Bool)→Y→Prop := fun x y=>∀p∈E y,xorBit x p=false
  have hcount (y:Y): 2^k∣Fintype.card {x // V x y}:=by
    have hh:=actual_fiber_count_divisible hD (hdeg y) hk
    have hc := Fintype.card_of_subtype
      (p:=fun a:Fin n→Bool=>V a y)
      (Finset.univ.filter (fun a:Fin n→Bool=>∀f∈E y,xorBit a f=false))
      (by intro a; simp [V])
    rw [hc]
    exact_mod_cast hh
  exact fiber_safe V s k hgap hcollision hcount

#print axioms source_fiber_safe
end ATG.Degree2638
