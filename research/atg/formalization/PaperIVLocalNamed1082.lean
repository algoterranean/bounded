import PaperIVLocalSymbolicCode1082

namespace ATG.PaperIVLocal1082
open ATG.PaperIVLocal1081
open ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVLiteralGrammar
open ATG.BinaryPVConcreteBridge ATG.BinaryPVFOL ATG.BinaryPVCNCompiler
open ATG.BinaryPVProof ATG.BinaryPVBoundedInduction ATG.BinaryPVOpenInduction
open ATG.BinaryPVInheritedInduction PaperI.SparseUniversal1075
open ATG.TwoSorted ATG.StandardV0 ATG.CanonicalStrings ATG.NonstandardStrings
noncomputable section
local instance (P:Prop):Decidable P:=Classical.propDecidable P
set_option maxHeartbeats 2000000

def descriptorBody : Formula :=
 match V0.comp towerBoundTerm bitFormula with
 | .someS (.bounded p)=>p
 | _=>.falsum

def descInputMap : Map 2:=liftMap numberMap
def descOutputMap : Map 2:=bindMap noStrings
def verifierCode : Code 2:=.compose (test descInputMap descOutputMap descriptorBody)

theorem body_exact (x w : Nat) :
 Eval stdCanonical (nEnv standardBridge (ATG.BinaryPVFOL.extend w (fun _=>x)) descInputMap)
    (sEnv standardBridge (ATG.BinaryPVFOL.extend w (fun _=>x)) descOutputMap) descriptorBody ↔
 SymbolicRecord x.size w.bits := by
 rw [descInputMap,descOutputMap,n_lift,s_bind]
 unfold descriptorBody V0.comp
 simp only [Eval,V0.lt,V0.iffB,ATG.TwoSorted.evalTerm,eval_renameTerm,eval_subBound,
    subSEnv,Function.comp_def,ATG.TwoSorted.push,id_eq]
 rw [tower_bound_std]
 have hn : nEnv standardBridge (fun _:Fin 1=>x) numberMap 0 = x.size := rfl
 rw [hn]
 have hP : ∀ b : Nat, Eval stdCanonical
       (ATG.TwoSorted.push b (nEnv standardBridge (fun _:Fin 1=>x) numberMap))
       (sEnv standardBridge (fun _:Fin 1=>x) noStrings) bitFormula ↔ Allowed x.size b :=
    fun b => bit_canonical _ _ b
 unfold SymbolicRecord
 change (w.bits.length≤towerBound x.size ∧ ∀ b:Nat,b≤towerBound x.size→
    (b≤towerBound x.size ∧ b≠towerBound x.size) →
     ((rawBit b w.bits → Eval stdCanonical
       (ATG.TwoSorted.push b (nEnv standardBridge (fun _:Fin 1=>x) numberMap))
       (sEnv standardBridge (fun _:Fin 1=>x) noStrings) bitFormula) ∧
      (Eval stdCanonical
       (ATG.TwoSorted.push b (nEnv standardBridge (fun _:Fin 1=>x) numberMap))
       (sEnv standardBridge (fun _:Fin 1=>x) noStrings) bitFormula → rawBit b w.bits))) ↔ _
 constructor
 · intro h;refine ⟨h.1,fun b hb=>?_⟩
   exact (show rawBit b w.bits ↔ _ from ⟨(h.2 b hb.le (Nat.lt_iff_le_and_ne.mp hb)).1,(h.2 b hb.le (Nat.lt_iff_le_and_ne.mp hb)).2⟩).trans (hP b)
 · intro h;refine ⟨h.1,fun b _ hb=>?_⟩
   have hh := (h.2 b (Nat.lt_iff_le_and_ne.mpr hb)).trans (hP b).symm
   exact ⟨hh.mp,hh.mpr⟩

theorem verifier_exact (x w:Nat):
 evalCode verifierCode (ATG.BinaryPVFormation.push w (fun _=>x))=1 ↔ SymbolicRecord x.size w.bits:=by
 change ATG.BinaryPVFormation.evalTerm (test descInputMap descOutputMap descriptorBody) _=1↔_
 rw [test_exact,boolNum_true]
 exact body_exact x w

def witnessTerm : Term 1:=.app descriptorCode ![.var 0]
def namedBody : Form 2:=.eq (.app verifierCode ![.var 0,.var 1]) one
def namedSentence : Form 0:=.all (.some namedBody)
def witnessAxiom : Form 0:=.all (.eq (.app verifierCode ![witnessTerm,.var 0]) one)

theorem witnessAxiom_true : TrueUniversal witnessAxiom := by
 refine ⟨1,.openF (.eq (.app verifierCode ![witnessTerm,.var 0]) one),rfl,?_⟩
 intro x
 have hx:x=(fun _:Fin 1=>x 0):=by funext j;rw [Fin.eq_zero j]
 rw [hx]
 change value standardStructure (.app verifierCode ![witnessTerm,.var 0]) (fun _=>x 0)=value standardStructure one (fun _=>x 0)
 rw [standard_value,standard_value]
 change evalCode verifierCode (fun j=>ATG.BinaryPVFormation.evalTerm (![witnessTerm,.var 0] j) (fun _=>x 0))=1
 rw [ATG.BinaryPVCompare.eval_vec2]
 have he:![ATG.BinaryPVFormation.evalTerm witnessTerm (fun _=>x 0),x 0]=ATG.BinaryPVFormation.push (evalCode descriptorCode (fun _=>x 0)) (fun _:Fin 1=>x 0):=by
   funext j;cases j using Fin.cases with
   | zero=>
     change evalCode descriptorCode (fun j=>ATG.BinaryPVFormation.evalTerm ((![.var 0] : Fin 1→Term 1) j) (fun _=>x 0))=_
     congr 1;funext j;rw [Fin.eq_zero j];rfl
   | succ j=>rw [Fin.eq_zero j];rfl
 change evalCode verifierCode ![ATG.BinaryPVFormation.evalTerm witnessTerm (fun _=>x 0),x 0]=1
 rw [he]
 exact (verifier_exact _ _).mpr (descriptorCode_record _)

theorem named_rich_proved : RichProvable namedSentence := by
 refine ⟨[witnessAxiom],?_,?_⟩
 · intro q h
   have hq:q=witnessAxiom:=by simpa using h
   subst q
   exact Or.inr witnessAxiom_true
 · apply Derives.allI
   apply Derives.exI witnessTerm
   have h : Derives ([witnessAxiom].map up) (up witnessAxiom) := .hyp (by simp)
   have h' := Derives.allE (.var 0) h
   convert h' using 1
   simp only [namedBody,witnessTerm,instanceOf,subst,substTerm,one,succ,z,Form.eq.injEq]
   constructor
   · have hh : (fun j=>substTerm (plug (.app descriptorCode ![.var 0])) (![.var 0,.var 1] j)) =
         (fun j=>substTerm (plug (.var 0)) (substTerm (liftSub (shiftSub 0)) (![.app descriptorCode ![.var 0],.var 0] j))) := by
       funext j;cases j using Fin.cases with
       | zero=>
         change (.app descriptorCode ![.var 0] : Term 1)=.app descriptorCode
           (fun j=>substTerm (plug (.var 0)) (substTerm (liftSub (shiftSub 0)) (![.var 0] j)))
         congr 1
         funext k;rw [Fin.eq_zero k];rfl
       | succ j=>rw [Fin.eq_zero j];rfl
     rw [hh]
   · congr 1
     funext j
     congr 1
     funext k;exact Fin.elim0 k

#print axioms body_exact
#print axioms verifier_exact
#print axioms witnessAxiom_true
#print axioms named_rich_proved
end
end ATG.PaperIVLocal1082
