import ProofDomain2787

namespace Z2787
open Set Filter
variable {I Q : Type} (A : I → Prop) (B : Q → I → Prop)

def Translator : Prop := ∃ q,∀ i,A i→ B q i
def AllUltrahulls : Prop :=
  ∀ U:Ultrafilter I, {i | A i} ∈ U → ∃ q, {i | B q i} ∈ U
def Combine : Prop := ∀ l:List Q, ∃ q,∀ i,(∃ r∈l,B r i)→B q i

def simConstraints : Set (Set I):={{i|A i}}∪Set.range (fun q : Q => {i|¬B q i})

theorem finite_simConstraints (T:Finset (Set I))
    (hT:(T:Set (Set I))⊆simConstraints A B) :
    ∃ l:List Q,∀ i,A i→(∀ q∈l,¬B q i)→∀ s∈T,i∈s := by
  classical
  induction T using Finset.induction_on with
  | empty=>exact ⟨[],by simp⟩
  | @insert s T hs ih=>
    obtain ⟨l,h⟩:=ih (fun t ht=>hT (Finset.mem_insert_of_mem ht))
    rcases hT (Finset.mem_insert_self s T) with hf|hf
    · have he:s={i|A i}:=hf
      subst s
      refine ⟨l,?_⟩
      intro i ha hb t ht
      rcases Finset.mem_insert.mp ht with rfl|ht
      · exact ha
      · exact h i ha hb t ht
    · obtain ⟨q,rfl⟩:=hf
      refine ⟨q::l,?_⟩
      intro i ha hb t ht
      rcases Finset.mem_insert.mp ht with rfl|ht
      · exact hb q (by simp)
      · exact h i ha (fun r hr=>hb r (by simp [hr])) t ht

theorem translator_iff_ultrahulls (combine:Combine B):
    Translator A B ↔ AllUltrahulls A B := by
  constructor
  · rintro ⟨q,hq⟩ U hU
    exact ⟨q,mem_of_superset hU (fun i hi=>hq i hi)⟩
  · intro h
    by_contra hn
    have hfail:∀q,∃i,A i∧¬B q i:=by
      simpa [Translator,not_exists,not_forall] using hn
    have hfip:∀T:Finset (Set I),(T:Set (Set I))⊆simConstraints A B→
        (⋂₀ (T:Set (Set I))).Nonempty:=by
      intro T hT
      obtain ⟨l,hl⟩:=finite_simConstraints A B T hT
      obtain ⟨q,hq⟩:=combine l
      obtain ⟨i,hi,hbad⟩:=hfail q
      exact ⟨i,Set.mem_sInter.mpr (hl i hi (fun r hr hb=>hbad (hq i ⟨r,hr,hb⟩)))⟩
    obtain ⟨U,hU⟩:=Ultrafilter.exists_ultrafilter_of_finite_inter_nonempty _ hfip
    obtain ⟨q,hq⟩:=h U (hU (Or.inl rfl))
    have hbad:({i|B q i}:Set I)ᶜ∈U:=hU (Or.inr ⟨q,rfl⟩)
    exact (Ultrafilter.compl_mem_iff_notMem.mp hbad) hq

-- On a finite set of indices every individually inhabitable certificate
-- class has one common member by finite verifier selection. Thus any
-- separating ultrafilter must be nonprincipal under standard completeness.
theorem countermodel_not_principal (complete:∀i,A i→∃q,B q i)
    (U:Ultrafilter I)(hA:{i|A i}∈U)(hQ:¬∃q,{i|B q i}∈U):
    ¬∃i, (U:Filter I)=pure i := by
  rintro ⟨i,hi⟩
  have ha:A i:=by change {j|A j}∈(U:Filter I) at hA;rw [hi] at hA; simpa using hA
  obtain ⟨q,hq⟩:=complete i ha
  apply hQ
  refine ⟨q,?_⟩
  change {j|B q j}∈(U:Filter I)
  rw [hi];simpa using hq

#print axioms finite_simConstraints
#print axioms translator_iff_ultrahulls
#print axioms countermodel_not_principal
end Z2787
