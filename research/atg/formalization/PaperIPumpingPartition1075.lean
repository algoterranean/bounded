import PaperIPumpingAncestorSpan1075

namespace ATG.PaperIPumpingPartition1075
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open PaperI.NativeFormula ATGPaperIIIModEntail ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open ATG.GuardedResourcePrograms PaperI.RelDFA
open ATG.PaperIPumpingModelParse1073 ATG.PaperIPumpingLarger1075
open ATG.PaperIPumpingParent1075 ATG.PaperIPumpingAncestry1075

def Inside (M : Model) (C : M.Num) (P : M.Str) (lo hi j : M.Num) : Prop :=
  ∃ i k,Span M C P j i k ∧ M.le lo i ∧ M.le k hi

def insideFormula : Formula :=
  (existsN (free 1) fun i=>existsN (free 1) fun k=>and (spanF (free 1) (free 0) i k 0)
    (and (le (free 2) i) (le k (free 3)))) 0

def insideEnv (M : Model) (C lo hi : M.Num) : NEnv M :=
  push C (push lo (fun _=>hi))

theorem inside_sem (M : Model) (j C lo hi : M.Num) (P : M.Str) :
    Eval M (push j (insideEnv M C lo hi)) (fun _=>P) insideFormula  ↔  Inside M C P lo hi j := by
  simp only [insideFormula,Inside,insideEnv,Span,Field,spanF,fieldF,existsN,le,bit,
    PaperI.NativeFormula.and,free,pbit,idxM,pairE,pairT_model,numeral,evalNatTerm_generic,nv,
    Eval,evalTerm,push]
  constructor
  · rintro ⟨i,hi',k,hk,hs,hl,hh⟩
    exact ⟨i,k,hs,hl,hh⟩
  · rintro ⟨i,k,hs,hl,hh⟩
    exact ⟨i,hs.1.1,k,hs.2.1,hs,hl,hh⟩

def Outside (M : Model) (C : M.Num) (P : M.Str) (lo hi j : M.Num) : Prop :=
  ¬Inside M C P lo hi j
def Middle (M : Model) (C : M.Num) (P : M.Str) (lo hi lo' hi' j : M.Num) : Prop :=
  Inside M C P lo hi j ∧ ¬Inside M C P lo' hi' j

variable {M : Model} (F : BasicFacts M) (HV : Satisfies M V0.Axiom) (S : SEnv M)
include F HV S
variable {q n N : M.Num} {P W T B : M.Str} (HC : Check M q n N P W T B)
include HC

omit HC in
theorem mask_create (C lo hi N : M.Num) (P : M.Str) :
    ∃ Z : M.Str,M.le (M.length Z) N ∧
      ∀ j,strict M j N → (M.bit j Z ↔ Inside M C P lo hi j) := by
  obtain ⟨Z,hZ,h⟩ := comprehension_of_satisfies M HV insideFormula (insideEnv M C lo hi) (fun _=>P) N
  exact ⟨Z,hZ,fun j hj=>(h j hj).trans (inside_sem M j C lo hi P)⟩

omit HC in
theorem inside_nested (lo hi lo' hi' j C : M.Num) (P : M.Str)
    (hl : M.le lo lo') (hh : M.le hi' hi) :
    Inside M C P lo' hi' j → Inside M C P lo hi j := by
  rintro ⟨i,k,hs,h1,h2⟩
  exact ⟨i,k,hs,le_trans F HV S _ _ _ hl h1,le_trans F HV S _ _ _ h2 hh⟩

omit HC in
theorem partition_exact (lo hi lo' hi' j C : M.Num) (P : M.Str)
    (hl : M.le lo lo') (hh : M.le hi' hi) :
    (Outside M C P lo hi j∨Middle M C P lo hi lo' hi' j∨Inside M C P lo' hi' j) ∧
    ¬(Outside M C P lo hi j∧Middle M C P lo hi lo' hi' j) ∧
    ¬(Outside M C P lo hi j∧Inside M C P lo' hi' j) ∧
    ¬(Middle M C P lo hi lo' hi' j∧Inside M C P lo' hi' j) := by
  have h := inside_nested F HV S lo hi lo' hi' j C P hl hh
  constructor
  · by_cases h1 : Inside M C P lo hi j
    · by_cases h2 : Inside M C P lo' hi' j
      · exact Or.inr (Or.inr h2)
      · exact Or.inr (Or.inl ⟨h1,h2⟩)
    · exact Or.inl h1
  · exact ⟨fun h=>h.1 h.2.1,fun h2=>h2.1 (h h2.2),fun h=>h.1.2 h.2⟩

theorem child_inside (lo hi j v : M.Num) (hj : strict M j N) (hj0 : j≠M.zero)
    (hP : Parent M (capM M q n N) P j v)
    (hI : Inside M (capM M q n N) P lo hi v) :
    Inside M (capM M q n N) P lo hi j := by
  obtain ⟨a,b,hs,hlo,hhi⟩ := hI
  obtain ⟨i,k,hc,_,_⟩ := span_exists F HV S HC hj
  have h := parent_contains F HV S HC j v i k a b hj hj0 hP hc hs
  exact ⟨i,k,hc,le_trans F HV S _ _ _ hlo h.1,le_trans F HV S _ _ _ h.2.1 hhi⟩

theorem parent_outside (lo hi j v : M.Num) (hj : strict M j N) (hj0 : j≠M.zero)
    (hP : Parent M (capM M q n N) P j v)
    (hO : Outside M (capM M q n N) P lo hi j) :
    Outside M (capM M q n N) P lo hi v := fun hI=>hO (child_inside F HV S HC lo hi j v hj hj0 hP hI)

#print axioms inside_sem
#print axioms mask_create
#print axioms inside_nested
#print axioms partition_exact
#print axioms child_inside
#print axioms parent_outside
end ATG.PaperIPumpingPartition1075
