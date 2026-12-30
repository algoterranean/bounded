import MissedFamily3145
import FaultQuotient3158
namespace A3158
open ATG.PaperII
def rawKey {h : Nat} (x : Fin h→Bool) : Word :=
  MissedFamily3145.raw (List.ofFn x)

theorem rawKey_injective {h : Nat} : Function.Injective (@rawKey h) := by
  intro x y eq
  have he : List.ofFn x=List.ofFn y:=MissedFamily3145.raw_injective eq
  exact List.ofFn_injective he

theorem actual_raw_menu_bound {h c r : Nat}
    (summary : (Fin h→Bool)→Fin c) (paths : Fin c→List Word)
    (bound : ∀ i,(paths i).length≤r) (cover : ∀ x,rawKey x∈paths (summary x)) :
    2^h≤c*r := bit_cube_menu_bound rawKey rawKey_injective summary paths bound cover

theorem actual_raw_all_action_injective {h : Nat} {S : Type}
    (summary : (Fin h→Bool)→S) (passed : (Fin h→Bool)→Word→Bool)
    (unique : ∀ (x z : Fin h→Bool),passed x (rawKey z)=false ↔ rawKey x=rawKey z)
    (same : ∀ (x y : Fin h→Bool),summary x=summary y→∀ (z : Fin h→Bool),passed x (rawKey z)=passed y (rawKey z)) :
    Function.Injective summary := by
  intro x y eq
  have hx := (unique x x).mpr rfl
  have hy : passed y (rawKey x)=false := (same x y eq x).symm.trans hx
  exact rawKey_injective ((unique y x).mp hy).symm

#print axioms rawKey_injective
#print axioms actual_raw_menu_bound
#print axioms actual_raw_all_action_injective
end A3158
