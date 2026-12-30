import Coordinate2660
namespace ATG.G2660
structure Leaf where
  fixed : Nat→Option Bool
  output : List Lit

def candidateList (ls : List Leaf) : List (List Bool) :=
  ls.flatMap (fun l=>outputs l.fixed l.output)

theorem candidate_mem (ls : List Leaf) (leaf : Leaf) (z : Nat→Bool)
    (hm:leaf∈ls) (hc:compatible leaf.fixed z) :
    leaf.output.map (Lit.val z)∈candidateList ls :=
  List.mem_flatMap.mpr ⟨leaf,hm,outputs_contains leaf.fixed leaf.output z hc⟩

theorem candidate_bound (ls : List Leaf) (r : Nat)
    (hr : ∀ l∈ls,(support l.fixed l.output).length≤r) :
    (candidateList ls).length≤ls.length*2^r := by
  induction ls with
  | nil => simp [candidateList]
  | cons a ls ih =>
    have ha:=hr a (by simp)
    have hb:=ih (fun l hl=>hr l (by simp [hl]))
    have hpow:=Nat.pow_le_pow_right (by decide : 0<2) ha
    simp only [candidateList,List.flatMap_cons,List.length_append,outputs_size,
       List.length_cons,Nat.add_mul,Nat.one_mul] at *
    omega

theorem combined_budget (ls : List Leaf) (k r : Nat)
    (hk:ls.length≤2^k) (hr:∀ l∈ls,(support l.fixed l.output).length≤r) :
    (candidateList ls).length≤2^(k+r) := by
  exact Nat.le_trans (candidate_bound ls r hr) (by rw [Nat.pow_add];exact Nat.mul_le_mul_right _ hk)

theorem solve_from_real_path (W : List Bool→Bool) (ls : List Leaf)
    (cover:(∃ w,W w=true)→∃ l∈ls,∃ z,compatible l.fixed z ∧
      W (l.output.map (Lit.val z))=true) :
    (candidateList ls).any W=true ↔ ∃ w,W w=true := by
  constructor
  · intro h
    obtain ⟨w,_,hw⟩:=List.any_eq_true.mp h
    exact ⟨w,hw⟩
  · intro h
    obtain ⟨l,hl,z,hc,hw⟩:=cover h
    exact List.any_eq_true.mpr ⟨_,candidate_mem ls l z hl hc,hw⟩

/-- The cardinality proof counts output choices, not input choices. An
injective reconstruction premise would be strictly stronger than solving W. -/
theorem some_witness_noninjective :
    let l : Leaf := ⟨fun _=>none,[.constant true]⟩
    (outputs l.fixed l.output).length=1 ∧
      ∃ x y : Nat→Bool,x 0≠y 0 ∧
        l.output.map (Lit.val x)=l.output.map (Lit.val y) := by
  refine ⟨rfl,fun _=>false,fun _=>true,by decide,rfl⟩

#print axioms candidate_mem
#print axioms candidate_bound
#print axioms combined_budget
#print axioms solve_from_real_path
#print axioms some_witness_noninjective
end ATG.G2660
