import PaperIPumpingHeapSelector1074

namespace ATG.PaperIPumpingHeapSelector1074
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.GrammarParseFormula
open ATG.PaperIPumpingModelParse1073 ATG.PaperIPumpingHeapCoords1074
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIIPureBitLength
open ATGPaperIIICNExponent ATG.MonotoneTV0 ATG.GuardedResourcePrograms ATGPaperIIICNBarePow
open ATGPaperIIIModEntail
set_option maxHeartbeats 1500000

def heapEnv (M:Model)(J n N q:M.Num):NEnv M:=fun j=>if j=0 then J else if j=1 then n else if j=2 then N else q

theorem heapTable_create (M:Model)(HV:Satisfies M V0.Axiom)(ss:SEnv M)(J n N q:M.Num):
    ∃ P:M.Str,∀ row k v,M.bit (idxM M row k v) P ↔
      strict M row N ∧ M.le k (nv M 6) ∧ M.le v (cap M q n N) ∧ FieldSem M ss J n N q row k v := by
  let A:=basic_facts M HV ss
  let K:=idxM M N (nv M 6) (cap M q n N)
  obtain ⟨P,hP,h⟩:=comprehension_of_satisfies M HV heapSelector (heapEnv M J n N q) ss (suc M K)
  have he (i:M.Num):Eval M (push i (heapEnv M J n N q)) ss heapSelector↔
      ∃ row,M.le row N ∧ ∃ k,M.le k (nv M 6) ∧ ∃ v,M.le v (cap M q n N) ∧
        strict M row N ∧ i=idxM M row k v ∧ FieldSem M ss J n N q row k v := by
    rw [heapSelector_eval M HV]
    rfl
  refine ⟨P,?_⟩
  intro row k v
  constructor
  · intro hbit
    have hlt:=strict_le_trans A HV ss _ _ _ (A.L1 _ _ hbit) hP
    obtain ⟨u,hu,k',hk,v',hv,hrow,hidx,hf⟩:=(he _).mp ((h _ hlt).mp hbit)
    obtain ⟨h1,h2⟩:=pairM_injective A HV ss _ _ _ _ hidx
    obtain ⟨h3,h4⟩:=pairM_injective A HV ss _ _ _ _ h1
    subst u; subst k'; subst v'
    exact ⟨hrow,hk,hv,hf⟩
  · rintro ⟨hrow,hk,hv,hf⟩
    have hidx:M.le (idxM M row k v) K:=
      pairM_mono A HV ss _ _ _ _ (pairM_mono A HV ss _ _ _ _ hrow.1 hk) hv
    apply (h _ ((A.B11 _ _).mp hidx)).mpr
    exact (he _).mpr ⟨row,hrow.1,k,hk,v,hv,hrow,rfl,hf⟩

#print axioms heapTable_create
end ATG.PaperIPumpingHeapSelector1074
