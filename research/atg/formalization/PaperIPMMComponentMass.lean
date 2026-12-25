import PaperIPMMSeparationBound
import Mathlib.Order.Interval.Finset.Fin

/-! For genuine disjoint contiguous partial paths, the occupancy vertices
are exactly one more per component than the prescribed edges. This is
the explicit accounting premise of the quantitative separation bound. -/
namespace PaperI.PMM
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

variable {l p k : Nat}

def edgeMass (a b : Fin p→Layer k) : Nat := ∑ c : Fin p, ((b c).val-(a c).val)

theorem component_vertex_mass (C : ComponentData l p k) (a b : Fin p→Layer k)
    (hab : ∀ c,a c≤b c)
    (hocc : ∀ j c,c∈C.occupied j↔a c≤j ∧ j≤b c) : vertexMass C=edgeMass a b+p := by
  classical
  have h1 (j : Layer k) : (C.occupied j).card=∑ c : Fin p, if c∈C.occupied j then 1 else 0 := by
    rw [←Finset.sum_filter]
    have he : Finset.univ.filter (fun c=>c∈C.occupied j)=C.occupied j := by ext c;simp
    rw [he];simp
  have h2 (c : Fin p) : (∑ j : Layer k, if c∈C.occupied j then 1 else 0)=(b c).val-(a c).val+1 := by
    simp only [hocc]
    rw [←Finset.sum_filter]
    have he : Finset.univ.filter (fun j=>a c≤j ∧ j≤b c)=Finset.Icc (a c) (b c) := by ext j;simp
    rw [he]
    simp [Fin.card_Icc]
    have hle : (a c).val≤(b c).val := hab c
    omega
  unfold vertexMass edgeMass
  simp only [h1]
  rw [Finset.sum_comm]
  simp only [h2,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  simp

theorem contiguous_separation_lower (C : ComponentData l p k) (a b : Fin p→Layer k)
    (hab : ∀ c,a c≤b c) (hocc : ∀ j c,c∈C.occupied j↔a c≤j ∧ j≤b c)
    (e : Nat) (he : edgeMass a b≤e) (hl:0<l) (hp:p≤l) (hroom:2*p*p≤l) :
    Fintype.card (Graph l k)≤2*l^e*Fintype.card (NormalSeparated C) := by
  apply separation_probability_lower C e hl hp hroom
  rw [component_vertex_mass C a b hab hocc]
  omega

#print axioms component_vertex_mass
#print axioms contiguous_separation_lower
end
end PaperI.PMM
