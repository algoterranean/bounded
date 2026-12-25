import PaperIPMMBadLower
import PaperIPMMStageDecrease

/-! Maximal finite collection of tagged genuine terms. Independence is
specified in every completion of the selected partial graph, rather
than a chosen completion. Therefore adjoining an individually eligible
term cannot invalidate an old pair: a violation has to involve the new
term, furnishing an actual joint completion witnessing a linked pair. -/
namespace PaperI.PMM
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
variable {N k J l s r : Nat}

abbrev TermID (F : Family N k J) := Σ j : Fin J, Fin (F j).length
def idTerm (F : Family N k J) (i : TermID F) : Term N k := (F i.1).get i.2

theorem idTerm_member (F : Family N k J) (i : TermID F) : idTerm F i∈F i.1 := List.get_mem ..

def eligible (F : Family N k J) (E : Finset (Edge N k)) (i : TermID F) : Prop :=
  (∀ t∈F i.1,¬Contained E t) ∧ Consistent (E∪(idTerm F i).toFinset)

def selectedUnion (F : Family N k J) (S : Finset (TermID F)) : Finset (Edge N k) :=
  S.biUnion (fun i=>(idTerm F i).toFinset)

theorem selected_mem (F : Family N k J) (S : Finset (TermID F)) (i : TermID F) (hi:i∈S) (e : Edge N k) (he:e∈idTerm F i) :
    e∈selectedUnion F S := Finset.mem_biUnion.mpr ⟨i,hi,List.mem_toFinset.mpr he⟩

theorem selected_insert (F : Family N k J) (S : Finset (TermID F)) (i : TermID F) :
    selectedUnion F (insert i S)=selectedUnion F S∪(idTerm F i).toFinset := by
  ext e; simp [selectedUnion,or_comm]

structure Selection (F : Family N k J) (E : Finset (Edge N k)) (S : Finset (TermID F)) : Prop where
  elig : ∀ i∈S,eligible F E i
  consistent : Consistent (E∪selectedUnion F S)
  independent : ∀ H : Graph N k,(E∪selectedUnion F S)⊆edges H→
    ∀ i∈S,∀ j∈S,∀ e∈idTerm F i,∀ f∈idTerm F j,
    e∉E→f∉E→label H e=label H f→e.layer.val≤f.layer.val→BetweenKnown H E e f→i=j

theorem empty_selection (F : Family N k J) (E : Finset (Edge N k)) (hE:Consistent E) :
    Selection F E ∅ := by
  constructor
  · simp
  · simpa [selectedUnion] using hE
  · simp

theorem maximal_selection (F : Family N k J) (E : Finset (Edge N k)) (hE:Consistent E) :
    ∃ S : Finset (TermID F),Selection F E S ∧ ∀ T,Selection F E T→T.card≤S.card := by
  classical
  let P : Finset (Finset (TermID F)):=Finset.univ.filter (Selection F E)
  have hn : P.Nonempty:=⟨∅,Finset.mem_filter.mpr ⟨Finset.mem_univ _,empty_selection F E hE⟩⟩
  obtain ⟨S,hS,hmax⟩:=Finset.exists_max_image P Finset.card hn
  exact ⟨S,(Finset.mem_filter.mp hS).2,fun T ht=>hmax T (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht⟩)⟩

theorem maximal_alternative (F : Family N k J) (E : Finset (Edge N k)) (S : Finset (TermID F))
    (hS:Selection F E S) (hmax:∀ T,Selection F E T→T.card≤S.card) (i : TermID F) (hi:eligible F E i) :
    StageAlternative E (selectedUnion F S) (idTerm F i).toFinset := by
  classical
  by_cases hin:i∈S
  · left
    have he:=hi.1 _ (idTerm_member F i)
    unfold Contained at he
    push_neg at he
    obtain ⟨e,hem,hen⟩:=he
    exact ⟨e,selected_mem F S i hin e hem,List.mem_toFinset.mpr hem,hen⟩
  · by_cases hc:Consistent (E∪selectedUnion F S∪(idTerm F i).toFinset)
    · right;right
      have hbad : ¬Selection F E (insert i S) := by
        intro h
        have hh:=hmax _ h
        rw [Finset.card_insert_of_notMem hin] at hh
        omega
      have hnew : ∀ j∈insert i S,eligible F E j := by
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl|hj
        · exact hi
        · exact hS.elig _ hj
      have hcon : Consistent (E∪selectedUnion F (insert i S)) := by
        rw [selected_insert,←Finset.union_assoc];exact hc
      have hfail : ¬(∀ H : Graph N k,(E∪selectedUnion F (insert i S))⊆edges H→
        ∀ j∈insert i S,∀ j'∈insert i S,∀ e∈idTerm F j,∀ f∈idTerm F j',
        e∉E→f∉E→label H e=label H f→e.layer.val≤f.layer.val→BetweenKnown H E e f→j=j') :=
        fun h=>hbad ⟨hnew,hcon,h⟩
      push_neg at hfail
      obtain ⟨H,hH,j,hj,j',hj',e,he,f,hf,hen,hfn,hl,ho,hb,hneq⟩:=hfail
      rw [selected_insert,←Finset.union_assoc] at hH
      rcases Finset.mem_insert.mp hj with hji|hjS
      · rcases Finset.mem_insert.mp hj' with hj'i|hj'S
        · exact (hneq (hji.trans hj'i.symm)).elim
        · subst j
          exact ⟨H,hH,f,e,selected_mem F S _ hj'S _ hf,List.mem_toFinset.mpr he,hfn,hen,hl.symm,Or.inr ⟨ho,hb⟩⟩
      · rcases Finset.mem_insert.mp hj' with hj'i|hj'S
        · subst j'
          exact ⟨H,hH,e,f,selected_mem F S _ hjS _ he,List.mem_toFinset.mpr hf,hen,hfn,hl,Or.inl ⟨ho,hb⟩⟩
        · exact (hneq (hS.independent H (fun x hx=>hH (Finset.mem_union_left _ hx)) j hjS j' hj'S e he f hf hen hfn hl ho hb)).elim
    · exact Or.inr (Or.inl hc)

#print axioms idTerm_member
#print axioms selected_mem
#print axioms selected_insert
#print axioms empty_selection
#print axioms maximal_selection
#print axioms maximal_alternative
end
end PaperI.PMM
