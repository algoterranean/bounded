import BinaryPVConcreteBridge
import BinaryPVInheritedInduction
import PaperIIOrdinaryTV0Independence1070

/-! Exact one-sorted binary translation of the old ordinary
terminal-computation SAT statement. The source proof presentation
extends the actual intrinsic binary PV defining axioms and open PIND
with the inherited sharply bounded ordinary induction instances.
No general term-value-bounded existential closure is required. -/
namespace ATG.PaperII.BinarySharpSAT1071
open ATG.BinaryPVFOL ATG.BinaryPVProof ATG.BinaryPVFormation
open ATG.BinaryPVBoundedInduction ATG.BinaryPVInheritedInduction
open ATG.BinaryPVGrammarIndependence ATG.BinaryPVLiteralGrammar
open ATG.BinaryPVConcreteBridge
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATG.StandardV0
open ATG.PaperII.OrdinaryTV0Standard1070
open PaperI.OrdinaryVerifier
open PNP.Complexity
noncomputable section

/-- Syntactic sharp boundedness: each quantifier's numerical
upper bound is the binary length of a formed term. -/
inductive Sharp : {n:Nat}→BForm n→Prop where
  | openF {n:Nat}(p:ATG.BinaryPVOpenInduction.OpenFormula n):Sharp (.openF p)
  | not {n:Nat}{p:BForm n}:Sharp p→Sharp (.not p)
  | and {n:Nat}{p q:BForm n}:Sharp p→Sharp q→Sharp (.and p q)
  | or {n:Nat}{p q:BForm n}:Sharp p→Sharp q→Sharp (.or p q)
  | imp {n:Nat}{p q:BForm n}:Sharp p→Sharp q→Sharp (.imp p q)
  | someLen {n:Nat}(t:Term n){p:BForm (n+1)}:Sharp p→Sharp (.someLE (ATG.BinaryPVBaseAxioms.len t) p)
  | allLen {n:Nat}(t:Term n){p:BForm (n+1)}:Sharp p→Sharp (.allLE (ATG.BinaryPVBaseAxioms.len t) p)

def SharpExtra (p:Form 0):Prop:=
  ∃ (n:Nat)(q:BForm (n+1)),Sharp q ∧ p=closeAll (ordinaryIND q)

/-- Exact finite derivation with inherited sharply bounded ordinary
induction permitted as a finite list of universally closed axioms. -/
def SharpProvable (p:Form 0):Prop:=
  ∃ Γ:List (Form 0),(∀ q∈Γ,SharpExtra q)∧Derives Γ p

def BinaryTDec : Form 0 := closed OrdinaryTDecFormula

theorem binary_standard_iff : ATG.BinaryPVFOL.Holds standardStructure Fin.elim0 BinaryTDec↔PeqNP:=by
  unfold BinaryTDec closed
  exact (compile_exact standardBridge _ _ _ _).trans (standard_old_ordinary_iff _ _)

theorem sharp_standard_axiom (p:Form 0)(hp:SharpExtra p):
    ATG.BinaryPVFOL.Holds standardStructure Fin.elim0 p:=by
  obtain ⟨n,q,_,rfl⟩:=hp
  exact closeAll_true standardStructure _ (ordinary_standard q)

theorem binary_sat_standard_nonproof (hne:PneqNP):¬SharpProvable BinaryTDec:=by
  rintro ⟨Γ,hΓ,d⟩
  apply hne
  apply binary_standard_iff.mp
  apply sound standardStructure standard_axioms d Fin.elim0
  intro q hq
  exact sharp_standard_axiom q (hΓ q hq)

theorem binary_bridge_truth {P:Structure}{M:Model}(B:Bridge P M)
    (ht:∀ n:NEnv M,∀ s:SEnv M,ATG.TwoSorted.FullFormula.Holds M n s OrdinaryTDecFormula):
    ATG.BinaryPVFOL.Holds P Fin.elim0 BinaryTDec:=by
  unfold BinaryTDec closed
  exact (compile_exact B _ _ _ _).mpr (ht _ _)

theorem binary_source_nonproof_neg (P:Structure)(M:Model)(B:Bridge P M)
    (hax:∀ {n:Nat}(p:Form n),Ax p→∀ x:Env P n,ATG.BinaryPVFOL.Holds P x p)
    (hind:∀ {n:Nat}(p:BForm (n+1)),Sharp p→∀ x:Env P n,ATG.BinaryPVFOL.Holds P x (ordinaryIND p))
    (ht:∀ n:NEnv M,∀ s:SEnv M,ATG.TwoSorted.FullFormula.Holds M n s OrdinaryTDecFormula):
    ¬SharpProvable (.not BinaryTDec):=by
  rintro ⟨Γ,hΓ,d⟩
  apply (sound P hax d Fin.elim0 ?_) (binary_bridge_truth B ht)
  intro p hp
  obtain ⟨k,q,hq,rfl⟩:=hΓ p hp
  exact closeAll_true P _ (hind q hq)

theorem binary_independence_from_actual_model (hne:PneqNP)(P:Structure)(M:Model)(B:Bridge P M)
    (hax:∀ {n:Nat}(p:Form n),Ax p→∀ x:Env P n,ATG.BinaryPVFOL.Holds P x p)
    (hind:∀ {n:Nat}(p:BForm (n+1)),Sharp p→∀ x:Env P n,ATG.BinaryPVFOL.Holds P x (ordinaryIND p))
    (ht:∀ n:NEnv M,∀ s:SEnv M,ATG.TwoSorted.FullFormula.Holds M n s OrdinaryTDecFormula):
    ¬SharpProvable BinaryTDec∧¬SharpProvable (.not BinaryTDec):=
  ⟨binary_sat_standard_nonproof hne,binary_source_nonproof_neg P M B hax hind ht⟩

#print axioms binary_standard_iff
#print axioms sharp_standard_axiom
#print axioms binary_sat_standard_nonproof
#print axioms binary_bridge_truth
#print axioms binary_source_nonproof_neg
#print axioms binary_independence_from_actual_model
end
end ATG.PaperII.BinarySharpSAT1071
