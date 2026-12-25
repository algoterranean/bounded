import PaperIICommonRegion1072

namespace ATG.PaperII.RegionReduction1072
open Set Filter ConePackedFilter CommonRegion1072
variable {I : Type} (F : Filter I) (G : Set (Set I))
    (FP : (I→Word) → Prop) (T : (I→Word→Word) → Prop)
    (a : I→Word) (gen : Nat→I→Word)

def guardPred (s : I→Prop) : Prop := {x | s x} ∈ G

def good (n : Nat) : Set (Set I) :=
  {r | r∈G ∧
    ((∃ t,FP t ∧ ∀ x∈r,RawParser.verify (gen n x) (t x)=true) ∨
     (∃ t,T t ∧ ∀ x w,x∈r → RawParser.verify (gen n x) w=true →
       RawParser.verify (a x) (t x w)=true))}

theorem absent_iff (U : Ultrafilter I) (n : Nat)
    (successFP : ∀ t,FP t → {x | RawParser.verify (gen n x) (t x)=true} ∈ G) :
    (∀ r∈good G FP T a gen n,r∉(U : Filter I)) ↔
      neg U FP (gen n) ∧ ¬Red U (guardPred G) T (gen n) a := by
  constructor
  · intro h
    constructor
    · intro t ht
      let r := {x | RawParser.verify (gen n x) (t x)=true}
      have hGood : r∈good G FP T a gen n :=
        ⟨successFP t ht,Or.inl ⟨t,ht,fun _ hx=>hx⟩⟩
      have hC := Ultrafilter.compl_mem_iff_notMem.mpr (h r hGood)
      apply Filter.mem_of_superset hC
      intro x hx
      change RawParser.verify (gen n x) (t x)=false
      cases hv : RawParser.verify (gen n x) (t x)
      · rfl
      · exact False.elim (hx hv)
    · rintro ⟨r,t,hr,ht,hu,hv⟩
      exact h {x | r x} ⟨hr,Or.inr ⟨t,ht,hv⟩⟩ hu
  · rintro ⟨hn,hr⟩ r ⟨hg,hgood⟩ hu
    rcases hgood with ⟨t,ht,hv⟩|⟨t,ht,hv⟩
    · obtain ⟨x,hx⟩:=Filter.nonempty_of_mem (Filter.inter_mem hu (hn t ht))
      exact Bool.noConfusion ((hv x hx.1).symm.trans hx.2)
    · exact hr ⟨fun x=>x∈r,t,hg,ht,hu,hv⟩

theorem actual_region_refinement (s : Set I)
    (hs : s∈G) (hl : live F s)
    (hinter : ∀ a∈G,∀ b∈G,a∩b∈G)
    (successFP : ∀ n t,FP t → {x | RawParser.verify (gen n x) (t x)=true} ∈ G)
    (noTotal : ∀ U : Ultrafilter I, (U : Filter I)≤F → s∈(U : Filter I) →
      ∃ n,neg U FP (gen n) ∧ ¬ Red U (guardPred G) T (gen n) a) :
    ∃ t∈G,t⊆s ∧ live F t ∧ ∃ n,∀ U : Ultrafilter I,
      (U : Filter I)≤F → t∈(U : Filter I) →
      neg U FP (gen n) ∧ ¬Red U (guardPred G) T (gen n) a := by
  obtain ⟨t,ht,hsub,hbot,n,hab⟩:=region_refinement F G (good G FP T a gen) s hs hl hinter
    (fun _ _ h=>h.1) (fun U hF hS=>by
      obtain ⟨n,hn⟩:=noTotal U hF hS
      exact ⟨n,(absent_iff G FP T a gen U n (successFP n)).mpr hn⟩)
  exact ⟨t,ht,hsub,hbot,n,fun U hF hT=>
    (absent_iff G FP T a gen U n (successFP n)).mp (hab U hF hT)⟩

#print axioms absent_iff
#print axioms actual_region_refinement
end ATG.PaperII.RegionReduction1072
