import PaperISparseBinary1075

/-! Stronger precise envelope for canonical universal polynomial-output
expansions: arbitrary true universal bounded matrices in the actual
intrinsic formed binary function language, in addition to every
term-bounded ordinary induction instance. This is an explicit theorem
about a literal proof calculus, not an identification of every published
finite-level axiomatization without a syntactic interpretation. -/
namespace PaperI.SparseUniversal1075
open ATG.BinaryPVFOL ATG.BinaryPVFormation ATG.BinaryPVCut ATG.BinaryPVProof
open ATG.BinaryPVCompositional ATG.BinaryPVGrammarIndependence
open ATG.BinaryPVBoundedInduction ATG.BinaryPVInheritedInduction
open ATG.NonstandardArithmetic ATG.NonstandardStrings Filter
open PaperI.Native PaperI.SparseBinary1075 PaperI.SparsePair1073 PaperI.SparseReference1074
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

/-- Every instance really is a finite universal closure of a term-bounded
matrix over the actual formed polynomial-time function symbols. -/
def TrueUniversal (p:Form 0):Prop:=
  ∃ (n:Nat)(q:BForm n),p=closeAll (bEmbed q) ∧
    ∀ x:Env standardStructure n,Holds standardStructure x (bEmbed q)

theorem true_bounded_cut {n:Nat}(p:BForm n)
    (h:∀ x:Env standardStructure n,Holds standardStructure x (bEmbed p))
    (x:Env cutStructure n):Holds cutStructure x (bEmbed p):=by
  let f:Fin n→Nat→Nat:=fun j=>rep (x j).val
  have hf:∀ j,Retained (f j):=fun j=>retained_rep (x j)
  have he:x=tenv f hf:=by
    funext j
    apply Subtype.ext
    exact (rep_exact _).symm
  rw [he,ATG.BinaryPVBoundedInduction.bounded_los]
  exact Filter.Eventually.of_forall fun i=>h _

theorem universal_standard (p:Form 0)(h:TrueUniversal p):Holds standardStructure Fin.elim0 p:=by
  obtain ⟨n,q,rfl,hq⟩:=h
  exact closeAll_true standardStructure _ hq

theorem universal_cut (p:Form 0)(h:TrueUniversal p):Holds cutStructure Fin.elim0 p:=by
  obtain ⟨n,q,rfl,hq⟩:=h
  exact closeAll_true cutStructure _ (true_bounded_cut q hq)

/-- Ordinary formed PV derivations with finitely many additionally
available true universal bounded matrices and ordinary term-bounded
induction axioms. -/
def RichProvable (p:Form 0):Prop:=
  ∃ Γ:List (Form 0),(∀ q∈Γ,Extra q∨TrueUniversal q)∧Derives Γ p

theorem rich_standard (p:Form 0)(h:RichProvable p):Holds standardStructure Fin.elim0 p:=by
  obtain ⟨Γ,hΓ,h⟩:=h
  apply sound standardStructure standard_axioms h Fin.elim0
  intro q hq
  rcases hΓ q hq with hi|hu
  · obtain ⟨n,r,rfl⟩:=hi
    exact closeAll_true standardStructure _ (ordinary_standard r)
  · exact universal_standard q hu

theorem rich_cut (p:Form 0)(h:RichProvable p):Holds cutStructure Fin.elim0 p:=by
  obtain ⟨Γ,hΓ,h⟩:=h
  apply sound cutStructure cut_axioms h Fin.elim0
  intro q hq
  rcases hΓ q hq with hi|hu
  · obtain ⟨n,r,rfl⟩:=hi
    exact closeAll_true cutStructure _ (ordinary_cut r)
  · exact universal_cut q hu

theorem rich_independent (p:Form 0)(hs:Holds standardStructure Fin.elim0 p)
    (hc:¬Holds cutStructure Fin.elim0 p):
    ¬RichProvable p∧¬RichProvable (.not p):=by
  exact ⟨fun h=>hc (rich_cut _ h),fun h=>rich_standard _ h hs⟩

theorem sparse_true_universal_independent (s:Nat)(hs:1≤s):
    ∃ (R:Code)(a:Nat),Reference s R a∧
      (¬RichProvable (Hbinary s a R)∧¬RichProvable (.not (Hbinary s a R)))∧
      (¬RichProvable (LowerBinary s a R)∧¬RichProvable (.not (LowerBinary s a R))):=by
  obtain ⟨R,a,h⟩:=native_reference_pair s
  refine ⟨R,a,h,rich_independent _ (Hbinary_standard s a R h) (Hbinary_cut s a R h hs),
    rich_independent _ (Tbinary_standard s a R h) ?_⟩
  intro h'
  exact h' (Tbinary_cut s a R h hs)

#print axioms true_bounded_cut
#print axioms universal_standard
#print axioms universal_cut
#print axioms rich_standard
#print axioms rich_cut
#print axioms rich_independent
#print axioms sparse_true_universal_independent
end
end PaperI.SparseUniversal1075
