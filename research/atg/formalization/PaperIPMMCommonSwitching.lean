import PaperIPMMBatchTree

/-! The actual simultaneous switching-tree theorem. Eligible terms are
uncontained terms of not-yet-true children, consistent with known data.
Eligibility can only disappear under additional observations; every
surviving eligible term loses at least one unknown edge per stage. The
tree branches on actual query answers, including arbitrary impossible
branches, so the height bound is worst-case, not just on observed runs. -/
namespace PaperI.PMM
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 2200000
set_option linter.unusedSimpArgs false
variable {N k J l s r : Nat}

def childTrue (F : Family N k J) (E : Finset (Edge N k)) (j : Fin J) : Prop :=
  ∃ t∈F j,Contained E t

theorem eligible_mono_back (F : Family N k J) (E D : Finset (Edge N k)) (h:E⊆D) (i : TermID F) :
    eligible F D i→eligible F E i := by
  intro hi
  constructor
  · intro t ht hc
    exact hi.1 t ht (fun e he=>h (hc e he))
  · intro e he f hf hcf
    exact hi.2 e (Finset.union_subset_union h (fun _ hx=>hx) he) f
      (Finset.union_subset_union h (fun _ hx=>hx) hf) hcf

theorem child_known_correct (F : Family N k J) (E : Finset (Edge N k)) (G : Graph N k)
    (hE:E⊆edges G) (hzero:∀ i,eligible F E i→unknownCount E (idTerm F i).toFinset≤0) (j : Fin J) :
    childTrue F E j↔childTrue F (edges G) j := by
  constructor
  · rintro ⟨t,ht,hc⟩
    exact ⟨t,ht,fun e he=>hE (hc e he)⟩
  · rintro ⟨t,ht,hc⟩
    by_contra hn
    obtain ⟨i,hi⟩:=List.mem_iff_get.mp ht
    let a : TermID F:=⟨j,i⟩
    have ha:idTerm F a=t:=hi
    have hcons : Consistent (E∪(idTerm F a).toFinset) := by
      apply extended_consistent G
      rw [ha]
      exact Finset.union_subset hE (fun e he=>hc e (List.mem_toFinset.mp he))
    have hel : eligible F E a:=⟨fun u hu h=>hn ⟨u,hu,h⟩,hcons⟩
    have hsub := (unknownCount_zero E _).mp (Nat.le_zero.mp (hzero a hel))
    apply hn
    exact ⟨t,ht,fun e he=>hsub (by rw [ha];exact List.mem_toFinset.mpr he)⟩

theorem common_switching_aux {R : Restriction N k l} (H0 : Completion R) (F : Family N k J)
    (hw:∀ j t,t∈F j→t.length≤r) (hbad:¬Bad F s r R) (d : Nat) :
    ∀ E : Finset (Edge N k), fixedEdges H0.val (freeChoice H0)⊆E→
    (∀ i,eligible F E i→unknownCount E (idTerm F i).toFinset≤d)→
    ∃ T : CommonTree N k (Fin J→Bool),CommonHeight (d*(4*r*s)) T ∧
      ∀ G : Graph N k,E⊆edges G→∀ j,commonEval G T j=true↔childTrue F (edges G) j := by
  induction d with
  | zero=>
    intro E hf hb
    refine ⟨.leaf (fun j=>decide (childTrue F E j)),by simp [CommonHeight],?_⟩
    intro G hg j
    change decide (childTrue F E j)=true↔_
    rw [decide_eq_true_eq]
    exact child_known_correct F E G hg hb j
  | succ d ih=>
    intro E hf hb
    by_cases hc:Consistent E
    · obtain ⟨Q,hQ,hprogress⟩:=good_stage H0 F E hf hc hw hbad
      have continuation : ∀ A : Finset (Edge N k),∃ T : CommonTree N k (Fin J→Bool),
          CommonHeight (d*(4*r*s)) T ∧
          ((fixedEdges H0.val (freeChoice H0)⊆A ∧ (∀ i,eligible F A i→unknownCount A (idTerm F i).toFinset≤d))→
          ∀ G : Graph N k,A⊆edges G→∀ j,commonEval G T j=true↔childTrue F (edges G) j) := by
        intro A
        by_cases h:A ⊇ fixedEdges H0.val (freeChoice H0) ∧ (∀ i,eligible F A i→unknownCount A (idTerm F i).toFinset≤d)
        · obtain ⟨T,hT,hcorr⟩:=ih A h.1 h.2
          exact ⟨T,hT,fun _=>hcorr⟩
        · exact ⟨.leaf (fun _=>false),by cases (d*(4*r*s)) <;> trivial,fun h' =>(h h').elim⟩
      let next : Finset (Edge N k)→CommonTree N k (Fin J→Bool):=fun A=>Classical.choose (continuation A)
      have hn : ∀ A,CommonHeight (d*(4*r*s)) (next A):=fun A=>(Classical.choose_spec (continuation A)).1
      refine ⟨batchTree Q.toList E next,?_,?_⟩
      · apply commonHeight_mono _ _ _ _ (batchTree_height _ _ _ _ hn)
        rw [Finset.length_toList,Nat.succ_mul d (4*r*s)]
        exact (Nat.add_le_add_right hQ _).trans (by rw [Nat.add_comm])
      · intro G hg j
        rw [batchTree_eval,Finset.toList_toFinset]
        apply (Classical.choose_spec (continuation (E∪answers G Q))).2
        · refine ⟨fun e he=>Finset.mem_union_left _ (hf he),?_⟩
          intro i hi'
          have hi:=eligible_mono_back F E _ Finset.subset_union_left i hi'
          have h1:=hb i hi
          have h2:=hprogress G i hi hi'
          omega
        · exact Finset.union_subset hg (answers_present G Q)
    · refine ⟨.leaf (fun _=>false),by cases ((d+1)*(4*r*s)) <;> trivial,?_⟩
      intro G hG
      exact (hc (extended_consistent G E hG)).elim

theorem actual_common_switching {R : Restriction N k l} (H0 : Completion R) (F : Family N k J)
    (hw:∀ j t,t∈F j→t.length≤r) (hbad:¬Bad F s r R) :
    ∃ T : CommonTree N k (Fin J→Bool),CommonHeight (r*(4*r*s)) T ∧
      ∀ G : Completion R,∀ j,commonEval G.val T j=true↔childTrue F (edges G.val) j := by
  obtain ⟨T,hT,hcorr⟩:=common_switching_aux H0 F hw hbad r (fixedEdges H0.val (freeChoice H0))
    (fun _ h=>h) (fun i _=>(unknownCount_le_card _ _).trans ((List.toFinset_card_le _).trans (hw i.1 _ (idTerm_member F i))))
  refine ⟨T,hT,fun G j=>hcorr G.val ?_ j⟩
  rw [fixed_complete_equal H0 G]
  exact fun e he=>(Finset.mem_filter.mp he).1

theorem actual_individual_switching {R : Restriction N k l} (H0 : Completion R) (F : Family N k J)
    (hw:∀ j t,t∈F j→t.length≤r) (hbad:¬Bad F s r R) :
    ∃ T : Fin J→QueryTree N k,(∀ j,HeightLE (r*(4*r*s)) (T j)) ∧
      ∀ G : Completion R,∀ j,evaluate G.val (T j)=true↔childTrue F (edges G.val) j := by
  obtain ⟨T,ht,hc⟩:=actual_common_switching H0 F hw hbad
  refine ⟨fun j=>projectCommon (fun a=>a j) T,fun j=>projectCommon_height _ _ _ ht,?_⟩
  intro G j
  rw [projectCommon_eval]
  exact hc G j

#print axioms eligible_mono_back
#print axioms child_known_correct
#print axioms common_switching_aux
#print axioms actual_common_switching
#print axioms actual_individual_switching
end
end PaperI.PMM
