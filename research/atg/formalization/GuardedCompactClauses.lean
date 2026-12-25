import GuardedCompactPresentation
import GuardedChoiceCNF

namespace ATG.GuardedResourcePrograms
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATG.GuardedDualPrograms ATG.PaperIIICatalan
open Set
noncomputable section

def probeChoices : List (List SideProbe)→List (List SideProbe)
  | []=>[[]]
  | r::rs=>r.flatMap (fun a=>(probeChoices rs).map (List.cons a))

theorem probeChoices_mapped (p q : Nat) (rows : List (List SideProbe)) (C : List FullFormula)
    (hC : C∈choiceClauses (rows.map (List.map (sideGrant p q)))) :
    ∃ L∈probeChoices rows,L.map (sideGrant p q)=C := by
  induction rows generalizing C with
  | nil=>
    have h' : C=[] := by simpa [choiceClauses] using hC
    exact ⟨[],by simp [probeChoices],by simp [h']⟩
  | cons r rs ih=>
    obtain ⟨a,ha,hC'⟩:=List.mem_flatMap.mp hC
    obtain ⟨z,hz,rfl⟩:=List.mem_map.mp ha
    obtain ⟨D,hD,rfl⟩:=List.mem_map.mp hC'
    obtain ⟨L,hL,hmap⟩:=ih D hD
    exact ⟨z::L,List.mem_flatMap.mpr ⟨z,hz,List.mem_map_of_mem hL⟩,by simp [hmap]⟩

theorem probeChoice_hits {rows : List (List SideProbe)} {C row : List SideProbe}
    (hC : C∈probeChoices rows) (hr : row∈rows) : ∃ a∈row,a∈C := by
  induction rows generalizing C row with
  | nil=>simp at hr
  | cons r rs ih=>
    obtain ⟨a,ha,hC'⟩:=List.mem_flatMap.mp hC
    obtain ⟨D,hD,rfl⟩:=List.mem_map.mp hC'
    rcases List.mem_cons.mp hr with rfl|hr
    · exact ⟨a,ha,by simp⟩
    · obtain ⟨b,hb,hb'⟩:=ih hD hr
      exact ⟨b,hb,by simp [hb']⟩

def commonClauseSeed (p q : Nat) (A : Set ResourcePoint) : Theory :=
  fun z=>closedSeed V0.Axiom z ∨ ∃ L : List SideProbe,
    (∀ u∈A,∃ a∈L,u∈probeRegion a) ∧ z=disjunction (L.map (sideGrant p q))

/-- Exact literal compact common-CLAUSE presentation over fixed closed
    V0, using actual finite support, Euclidean compactness, and the
    syntactic choice-CNF derivation, not first-order completeness. -/
theorem compact_common_clause_presentation (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq : p≠q)
    (A : Set ResourcePoint) (hA : IsCompact A) (hne : A.Nonempty)
    (hproper : ∀ u∈A,properPoint u) (z : FullFormula) :
    compactCommon p q A z ↔ fullScoped 0 0 z ∧ Provable (commonClauseSeed p q A) z := by
  constructor
  · intro hz
    have hs : fullScoped 0 0 z := by
      obtain ⟨u,hu⟩:=hne
      exact (hz u hu).1
    obtain ⟨rows,hcover,hL⟩:=compact_finite_support p q A hA z hz
    have hd : Provable (commonClauseSeed p q A) (usedDNF p q rows) := by
      have hshape : usedDNF p q rows = disjunction ((rows.map (List.map (sideGrant p q))).map conjunction) := by
        simp [usedDNF,List.map_map,Function.comp_def]; rfl
      rw [hshape]
      apply derive_DNF_of_choiceCNF (rows.map (List.map (sideGrant p q)))
      intro C hC
      obtain ⟨L,hLC,rfl⟩:=probeChoices_mapped p q rows C hC
      refine .axiomOf (Or.inr ⟨L,?_,rfl⟩)
      intro u hu
      obtain ⟨R,hR,hgood⟩:=hcover u hu
      obtain ⟨a,ha,hLa⟩:=probeChoice_hits hLC hR
      exact ⟨a,hLa,hgood a ha⟩
    refine ⟨hs,disjunction_imp_result (rows.map (usedConj p q)) z hd ?_⟩
    intro a ha
    obtain ⟨L,hL',rfl⟩:=List.mem_map.mp ha
    exact derives_mono (fun _ h=>Or.inl h) (hL L hL')
  · rintro ⟨hs,hd⟩ u hu
    refine ⟨hs,derives_replace ?_ hd⟩
    rintro w (hw|⟨L,hcover,rfl⟩)
    · obtain ⟨v,hv,rfl⟩:=hw
      exact .axiomOf ⟨v,Or.inl hv,rfl⟩
    · exact ((mixedPoint_clause p q hpq u (hproper u hu) L).mpr (hcover u hu)).2

#print axioms probeChoices_mapped
#print axioms probeChoice_hits
#print axioms compact_common_clause_presentation
end
end ATG.GuardedResourcePrograms
