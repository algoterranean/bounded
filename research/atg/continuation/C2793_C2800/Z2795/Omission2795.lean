import ProfileCompact2795
namespace Z2795
open Set Filter

-- An arbitrary actual family of (standard checker, FP proof producer)
-- candidates. Every candidate certifies only genuinely negative inputs.
variable {I C : Type} (Negative:I→Prop) (Accepted:C→I→Prop)

def DecisiveCandidate : Prop :=
  ∃ c,∀ i,Negative i↔Accepted c i

theorem simultaneous_ambient_negative_omission
    (sound : ∀ c i,Accepted c i→Negative i)
    (combine : Z2787.Combine Accepted)
    (hard : ¬ DecisiveCandidate Negative Accepted) :
    ∃ U:Ultrafilter I, {i|Negative i}∈U∧∀c,{i|Accepted c i}∉U:=by
  have hnt : ¬Z2787.Translator Negative Accepted:=by
    rintro ⟨c,hc⟩
    exact hard ⟨c,fun i=>⟨hc i,sound c i⟩⟩
  have hna : ¬Z2787.AllUltrahulls Negative Accepted:=
    fun h=>hnt ((Z2787.translator_iff_ultrahulls _ _ combine).mpr h)
  classical
  unfold Z2787.AllUltrahulls at hna
  push_neg at hna
  exact hna

theorem omission_nonprincipal
    (complete : ∀i,Negative i→∃c,Accepted c i)
    (U:Ultrafilter I)(hN:{i|Negative i}∈U)(hC:∀c,{i|Accepted c i}∉U):
    ¬∃i,(U:Filter I)=pure i :=
  Z2787.countermodel_not_principal _ _ complete U hN (fun ⟨c,hc⟩=>hC c hc)

theorem absence_decisive_iff_omission
    (sound : ∀ c i,Accepted c i→Negative i)
    (combine : Z2787.Combine Accepted) :
    (¬ DecisiveCandidate Negative Accepted) ↔
    ∃ U:Ultrafilter I,{i|Negative i}∈U∧∀c,{i|Accepted c i}∉U := by
  constructor
  · exact simultaneous_ambient_negative_omission Negative Accepted sound combine
  · rintro ⟨U,hN,hC⟩ ⟨c,hc⟩
    exact hC c (mem_of_superset hN (fun i hi=>(hc i).mp hi))

#print axioms simultaneous_ambient_negative_omission
#print axioms omission_nonprincipal
#print axioms absence_decisive_iff_omission
end Z2795
