import PaperIVLocalNamed1082
import PaperIVLocalCompilerCut1082

namespace ATG.PaperIVLocal1082
open ATG.PaperIVLocal1081 ATG.PaperIVLocal1080
open ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVLiteralGrammar
open ATG.BinaryPVConcreteBridge ATG.BinaryPVFOL ATG.BinaryPVCNCompiler
open ATG.BinaryPVInheritedInduction PaperI.SparseUniversal1075
open ATG.TwoSorted
noncomputable section
set_option maxHeartbeats 2000000

theorem lift_empty {n:Nat}:liftMap (noStrings : Map n)=noStrings:=by
 funext j
 change (.app .zero (fun j=>BinaryPVFOL.renameTerm Fin.succ (Fin.elim0 j)) : Term (n+1))=.app .zero Fin.elim0
 congr 1
 funext k;exact Fin.elim0 k

theorem numberMap_exact:numberMap=bindMap (noStrings : Map 0):=by
 funext j
 cases j with
 | zero=>rfl
 | succ j=>
   change z=liftMap (noStrings : Map 0) j
   rw [lift_empty];rfl

theorem literal_symbolic_body :
 SymbolicBinary=.all (.some (compileBound descInputMap descOutputMap descriptorBody)):=by
 change Form.all (.some (compileBound (liftMap (bindMap (noStrings : Map 0)))
   (bindMap (liftMap (noStrings : Map 0))) descriptorBody))=_
 rw [←numberMap_exact,lift_empty]
 rfl

theorem named_standard_exact :
 BinaryPVFOL.Holds standardStructure Fin.elim0 namedSentence↔
 BinaryPVFOL.Holds standardStructure Fin.elim0 SymbolicBinary:=by
 rw [literal_symbolic_body]
 change (∀ x:Nat,∃ w:Nat,BinaryPVFOL.Holds standardStructure (extend w (extend x Fin.elim0)) namedBody)↔
        (∀ x:Nat,∃ w:Nat,BinaryPVFOL.Holds standardStructure (extend w (extend x Fin.elim0))
         (compileBound descInputMap descOutputMap descriptorBody))
 apply forall_congr' fun x=>exists_congr fun w=>?_
 rw [bound_exact standardBridge]
 change value standardStructure (.app verifierCode ![.var 0,.var 1]) _=value standardStructure one _↔_
 rw [standard_value,standard_value]
 change evalCode verifierCode (fun j=>ATG.BinaryPVFormation.evalTerm (![.var 0,.var 1] j) (extend w (extend x Fin.elim0)))=1↔_
 rw [ATG.BinaryPVCompare.eval_vec2]
 change ATG.BinaryPVFormation.evalTerm (test descInputMap descOutputMap descriptorBody) (extend w (extend x Fin.elim0))=1↔_
 rw [test_exact,boolNum_true]

theorem named_cut_exact :
 BinaryPVFOL.Holds cutStructure Fin.elim0 namedSentence↔
 BinaryPVFOL.Holds cutStructure Fin.elim0 SymbolicBinary:=by
 rw [literal_symbolic_body]
 change (∀ x:cutStructure.Carrier,∃ w:cutStructure.Carrier,BinaryPVFOL.Holds cutStructure (extend w (extend x Fin.elim0)) namedBody)↔
        (∀ x:cutStructure.Carrier,∃ w:cutStructure.Carrier,BinaryPVFOL.Holds cutStructure (extend w (extend x Fin.elim0))
         (compileBound descInputMap descOutputMap descriptorBody))
 apply forall_congr' fun x=>exists_congr fun w=>?_
 rw [bound_exact concreteBridge]
 change value cutStructure (.app verifierCode ![.var 0,.var 1]) _=value cutStructure one _↔_
 have hx:(fun j:Fin 2=>value cutStructure (![.var 0,.var 1] j) (extend w (extend x Fin.elim0)))=extend w (extend x Fin.elim0):=by
   funext j;cases j using Fin.cases with
   | zero=>rfl
   | succ j=>rw [Fin.eq_zero j];rfl
 change cutStructure.func verifierCode _=value cutStructure one _↔_
 rw [hx]
 have h := test_cut_exact descriptorBody descInputMap descOutputMap (extend w (extend x Fin.elim0))
 rw [ATG.BinaryPVGrammarIndependence.one_value]
 rw [cut_value] at h
 exact h

theorem named_to_flat_rich_nonproof :
 ¬RichProvable (.imp namedSentence FieldBinary):=by
 intro h
 exact field_binary_cut ((rich_cut _ h) (named_cut_exact.mpr symbolic_binary_cut))

#print axioms lift_empty
#print axioms numberMap_exact
#print axioms literal_symbolic_body
#print axioms named_standard_exact
#print axioms named_cut_exact
#print axioms named_to_flat_rich_nonproof
end
end ATG.PaperIVLocal1082
