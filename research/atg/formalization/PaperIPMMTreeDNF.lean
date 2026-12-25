import PaperIPMMResidualTree
import PaperIPMMScale

/-! Each true leaf of a vertex query tree gives a positive conjunction
of actual edge literals along its transcript. This works also for false
leaves, hence produces both signs as DNFs with the same width. -/
namespace PaperI.PMM
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 1600000
variable {N k : Nat}

def treeDNF (wanted : Bool) : QueryTree N k→DNF N k
  | .leaf b=>if b=wanted then [[]] else []
  | .forward j v f=> (List.ofFn fun w : Fin N=>(treeDNF wanted (f w)).map (List.cons ⟨j,v,w⟩)).flatten
  | .backward j v f=> (List.ofFn fun w : Fin N=>(treeDNF wanted (f w)).map (List.cons ⟨j,w,v⟩)).flatten

theorem treeDNF_eval (G : Graph N k) (wanted : Bool) (T : QueryTree N k) :
    (∃ t∈treeDNF wanted T,Contained (edges G) t)↔evaluate G T=wanted := by
  induction T with
  | leaf b=>
    by_cases h:b=wanted <;> simp [treeDNF,h,evaluate,Contained]
  | forward j v f ih=>
    simp only [treeDNF,List.mem_flatten,List.mem_ofFn]
    constructor
    · rintro ⟨t,⟨L,⟨w,rfl⟩,hm⟩,hc⟩
      obtain ⟨u,hu,rfl⟩:=List.mem_map.mp hm
      have hh:= (mem_edges _ _).mp (hc ⟨j,v,w⟩ (by simp))
      change G j v=w at hh
      rw [evaluate,hh]
      exact (ih w).mp ⟨u,hu,fun e he=>hc e (List.mem_cons_of_mem _ he)⟩
    · intro h
      obtain ⟨t,ht,hc⟩:=(ih (G j v)).mpr h
      refine ⟨⟨j,v,G j v⟩::t,⟨_,⟨G j v,rfl⟩,List.mem_map.mpr ⟨t,ht,rfl⟩⟩,?_⟩
      intro e he
      rcases List.mem_cons.mp he with rfl|he
      · exact (mem_edges _ _).mpr rfl
      · exact hc _ he
  | backward j v f ih=>
    simp only [treeDNF,List.mem_flatten,List.mem_ofFn]
    constructor
    · rintro ⟨t,⟨L,⟨w,rfl⟩,hm⟩,hc⟩
      obtain ⟨u,hu,rfl⟩:=List.mem_map.mp hm
      have hh:= (mem_edges _ _).mp (hc ⟨j,w,v⟩ (by simp))
      change G j w=v at hh
      have hw:w=(G j).symm v:=(Equiv.eq_symm_apply _).mpr hh
      rw [evaluate,←hw]
      exact (ih w).mp ⟨u,hu,fun e he=>hc e (List.mem_cons_of_mem _ he)⟩
    · intro h
      obtain ⟨t,ht,hc⟩:=(ih ((G j).symm v)).mpr h
      refine ⟨⟨j,(G j).symm v,v⟩::t,⟨_,⟨(G j).symm v,rfl⟩,List.mem_map.mpr ⟨t,ht,rfl⟩⟩,?_⟩
      intro e he
      rcases List.mem_cons.mp he with rfl|he
      · exact (mem_edges _ _).mpr (Equiv.apply_symm_apply _ _)
      · exact hc _ he

theorem treeDNF_width (wanted : Bool) (T : QueryTree N k) (d : Nat) (hd:HeightLE d T) :
    ∀ t∈treeDNF wanted T,t.length≤d := by
  induction T generalizing d with
  | leaf b=>
    intro t ht
    by_cases h:b=wanted <;> simp [treeDNF,h] at ht
    subst t;simp
  | forward j v f ih=>
    cases d with
    | zero=>contradiction
    | succ d=>
      intro t ht
      simp only [treeDNF,List.mem_flatten,List.mem_ofFn] at ht
      obtain ⟨L,⟨w,rfl⟩,hm⟩:=ht
      obtain ⟨u,hu,rfl⟩:=List.mem_map.mp hm
      simpa using Nat.succ_le_succ (ih w d (hd w) u hu)
  | backward j v f ih=>
    cases d with
    | zero=>contradiction
    | succ d=>
      intro t ht
      simp only [treeDNF,List.mem_flatten,List.mem_ofFn] at ht
      obtain ⟨L,⟨w,rfl⟩,hm⟩:=ht
      obtain ⟨u,hu,rfl⟩:=List.mem_map.mp hm
      simpa using Nat.succ_le_succ (ih w d (hd w) u hu)

#print axioms treeDNF_eval
#print axioms treeDNF_width
end
end PaperI.PMM
