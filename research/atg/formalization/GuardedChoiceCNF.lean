import GuardedMixedClauses

/-! Literal finite distributivity proof in the actual two-sorted
natural deduction calculus, not a reliance on semantic completeness.
Derived DNF from each choice disjunction (its elementary CNF). -/
namespace ATG.PaperIIICatalan
open ATG.TwoSorted ATG.TwoSorted.FullFormula

def choiceClauses : List (List FullFormula)→List (List FullFormula)
  | []=>[[]]
  | row::rows=>row.flatMap (fun a=>(choiceClauses rows).map (List.cons a))

theorem choice_cons {row : List FullFormula} {rows : List (List FullFormula)}
    {a : FullFormula} {C : List FullFormula} (ha : a∈row) (hC : C∈choiceClauses rows) :
    a::C∈choiceClauses (row::rows) := by
  exact List.mem_flatMap.mpr ⟨a,ha,List.mem_map_of_mem hC⟩

theorem choice_hits {rows : List (List FullFormula)} {C row : List FullFormula}
    (hC : C∈choiceClauses rows) (hr : row∈rows) : ∃ a∈row,a∈C := by
  induction rows generalizing C row with
  | nil=>simp at hr
  | cons r rs ih=>
    obtain ⟨a,ha,hC'⟩:=List.mem_flatMap.mp hC
    obtain ⟨D,hD,rfl⟩:=List.mem_map.mp hC'
    rcases List.mem_cons.mp hr with rfl|hr
    · exact ⟨a,ha,by simp⟩
    · obtain ⟨b,hb,hb'⟩:=ih hD hr
      exact ⟨b,hb,by simp [hb']⟩

theorem derive_add_hyp {T : Theory} {Γ : List FullFormula} {p a : FullFormula}
    (h : Derives T Γ p) : Derives T (a::Γ) p :=
  .weakening (fun z hz=>List.mem_cons_of_mem _ hz) h

theorem choice_neg_contradiction {T : Theory} (rows : List (List FullFormula))
    (Γ : List FullFormula)
    (hn : ∀ r∈rows,Derives T Γ (.not (conjunction r)))
    (hc : ∀ C∈choiceClauses rows,Derives T Γ (disjunction C)) :
    Derives T Γ .falsum := by
  induction rows generalizing Γ with
  | nil=>exact hc [] (by simp [choiceClauses])
  | cons r rs ih=>
    apply Derives.notE (hn r (by simp))
    apply conjunction_intro r
    intro a ha
    apply Derives.classicalE
    apply ih (a.not::Γ)
    · intro r' hr'
      exact derive_add_hyp (hn r' (by simp [hr']))
    · intro C hC
      have hd : Derives T (a.not::Γ) (.or a (disjunction C)) :=
        derive_add_hyp (hc (a::C) (choice_cons ha hC))
      apply Derives.orE hd
      · apply Derives.falseE
        exact Derives.notE (p:=a) (.hyp (by simp)) (.hyp (by simp))
      · exact .hyp (by simp)

/-- The exact literal CNF-to-DNF derivation sought in the compact
    common-theory presentation. Empty rows and empty DNF included. -/
theorem derive_DNF_of_choiceCNF {T : Theory} {Γ : List FullFormula}
    (rows : List (List FullFormula))
    (hc : ∀ C∈choiceClauses rows,Derives T Γ (disjunction C)) :
    Derives T Γ (disjunction (rows.map conjunction)) := by
  let D := disjunction (rows.map conjunction)
  apply Derives.classicalE
  apply choice_neg_contradiction rows (D.not::Γ)
  · intro r hr
    apply Derives.notI
    apply Derives.notE (p:=D) (.hyp (by simp))
    exact disjunction_insert _ (p:=conjunction r) (List.mem_map_of_mem hr) (.hyp (by simp))
  · intro C hC
    exact derive_add_hyp (hc C hC)

#print axioms choice_cons
#print axioms choice_hits
#print axioms derive_add_hyp
#print axioms choice_neg_contradiction
#print axioms derive_DNF_of_choiceCNF
end ATG.PaperIIICatalan
