import PaperIPMMMaxSelection

namespace PaperI.PMM
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 1600000
variable {N k J l s r : Nat}

theorem fixed_subset_compatible {R : Restriction N k l} (H : Completion R) (G : Graph N k)
    (h:fixedEdges H.val (freeChoice H)⊆edges G) : Compatible G R := by
  intro j v
  let e : Edge N k:=⟨j,v.val,H.val j v.val⟩
  have he : e∈edges H.val := (mem_edges _ _).mpr rfl
  have hf : e∈fixedEdges H.val (freeChoice H) := by
    rw [fixedEdges_exact,restriction_recovered H]
    exact ⟨he,v.property⟩
  exact ((mem_edges _ _).mp (h hf)).trans (H.property j v)

theorem selection_bound {R : Restriction N k l} (H0 : Completion R) (F : Family N k J)
    (E : Finset (Edge N k)) (hfixed:fixedEdges H0.val (freeChoice H0)⊆E)
    (S : Finset (TermID F)) (hS:Selection F E S) (hw:∀ j t,t∈F j→t.length≤r)
    (hbad:¬Bad F s r R) : S.card<s := by
  classical
  by_contra hn
  have hc : s≤S.card := by omega
  obtain ⟨G,hG⟩:=(consistent_iff_extension _).mp hS.consistent
  let H : Completion R:=⟨G,fixed_subset_compatible H0 G (fun x hx=>hG (Finset.mem_union_left _ (hfixed hx)))⟩
  have hc' : s≤Fintype.card {i : TermID F // i∈S} := by simpa using hc
  let a : Fin s↪{i : TermID F // i∈S}:=⟨fun i=>(Fintype.equivFin _).symm (Fin.castLE hc' i),by
    intro i j h
    have he:Fin.castLE hc' i=Fin.castLE hc' j:=(Fintype.equivFin _).symm.injective h
    exact Fin.ext (congrArg (fun z : Fin (Fintype.card {i : TermID F // i∈S})=>z.val) he)⟩
  let C : Fin s→Term N k:=fun i=>idTerm F (a i).val
  refine hbad ⟨⟨H,E,C,fun i=>(a i).val.1,fun i=>idTerm_member F (a i).val,?_,?_,hw,?_,?_⟩⟩
  · intro i e he
    exact hG (Finset.mem_union_right _ (selected_mem F S _ (a i).property _ he))
  · exact fun x hx=>hG (Finset.mem_union_left _ hx)
  · intro i t ht hcon
    apply (hS.elig _ (a i).property).1 t ht
    intro e he
    rcases Finset.mem_union.mp (hcon e he) with he'|he'
    · exact hfixed (by rw [fixed_complete_equal H0 H];exact he')
    · exact he'
  · intro i j e f he hf hue huf hl ho hb
    apply a.injective
    apply Subtype.ext
    exact hS.independent G hG _ (a i).property _ (a j).property e he f hf hue.1 huf.1 hl ho hb

theorem selectedUnion_bound (F : Family N k J) (S : Finset (TermID F)) (hw:∀ j t,t∈F j→t.length≤r) :
    (selectedUnion F S).card≤r*S.card := by
  unfold selectedUnion
  apply (Finset.card_biUnion_le (s:=S) (t:=fun i=>(idTerm F i).toFinset)).trans
  calc
    _ ≤ ∑ i∈S,r := Finset.sum_le_sum (fun i _=>(List.toFinset_card_le _).trans (hw i.1 _ (idTerm_member F i)))
    _ = _ := by simp [Nat.mul_comm]

theorem good_stage {R : Restriction N k l} (H0 : Completion R) (F : Family N k J)
    (E : Finset (Edge N k)) (hfixed:fixedEdges H0.val (freeChoice H0)⊆E) (he:Consistent E)
    (hw:∀ j t,t∈F j→t.length≤r) (hbad:¬Bad F s r R) :
    ∃ Q : Finset (VQuery N k),Q.card≤4*r*s ∧
      ∀ G : Graph N k,∀ i : TermID F,eligible F E i→eligible F (E∪answers G Q) i→
        unknownCount (E∪answers G Q) (idTerm F i).toFinset<unknownCount E (idTerm F i).toFinset := by
  obtain ⟨S,hS,hmax⟩:=maximal_selection F E he
  obtain ⟨H,hH⟩:=(consistent_iff_extension _).mp hS.consistent
  refine ⟨stageQueries H E (selectedUnion F S),?_,?_⟩
  · have hs:=selection_bound H0 F E hfixed S hS hw hbad
    have hc:=selectedUnion_bound F S hw
    have hq:=stageQueries_card H E (selectedUnion F S)
    have hh : S.card≤s:=Nat.le_of_lt hs
    have hh' : (selectedUnion F S).card≤r*s:=hc.trans (Nat.mul_le_mul_left r hh)
    simpa [Nat.mul_assoc] using hq.trans (Nat.mul_le_mul_left 4 hh')
  · intro G i hi hi'
    exact stage_alternative_decreases H G E _ _ hH hi.2 (maximal_alternative F E S hS hmax i hi) hi'.2

#print axioms fixed_subset_compatible
#print axioms selection_bound
#print axioms selectedUnion_bound
#print axioms good_stage
end
end PaperI.PMM
