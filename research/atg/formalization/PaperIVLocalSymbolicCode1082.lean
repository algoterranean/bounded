import PaperIVLocalCompiler1082

/-! An actual intrinsic formed binary program computes the full canonical
named tower descriptor on every raw input. No witness parameter. -/
namespace ATG.PaperIVLocal1082
open ATG.PaperIVLocal1081
open ATG.BinaryPVCut
open ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVIteration
open ATG.BinaryPVSortedComprehension ATG.BinaryPVRawIteration
open ATG.BinaryPVComprehensionExact ATG.BinaryPVLiteralGrammar ATG.BinaryPVConcreteBridge
open ATG.BinaryPVFOL ATG.BinaryPVCNCompiler ATG.TwoSorted ATG.StandardV0
open ATG.GrammarVPVSchemes ATG.NonstandardStrings ATG.CanonicalStrings
noncomputable section
local instance (P:Prop):Decidable P:=Classical.propDecidable P
set_option maxHeartbeats 2000000

def numberMap : Map 1:=fun j=>if j=0 then .var 0 else z
def bitMap : Map 2:=bindMap numberMap
def noStrings {n:Nat}:Map n:=fun _=>z
def slotCode : Code 2 := .compose (test bitMap noStrings bitFormula)
def clockCode : Code 1 := .compose (clockOf numberMap noStrings towerBoundTerm)
def descriptorCode : Code 1 := .compose (.app (compRaw slotCode) ![.app clockCode ![.var 0],.var 0])

theorem slotCode_exact (u x:Nat):
 evalCode slotCode (ATG.BinaryPVFormation.push u (fun _=>x))=boolNum (Allowed x.size u.size) := by
 change ATG.BinaryPVFormation.evalTerm (test bitMap noStrings bitFormula) _=_
 rw [test_exact]
 apply congrArg boolNum
 apply propext
 have hn:nEnv standardBridge (ATG.BinaryPVFormation.push u (fun _:Fin 1=>x)) bitMap=
    ATG.TwoSorted.push u.size (fun j=>if j=0 then x.size else 0):=by
   funext j;cases j with
   | zero=>rfl
   | succ j=>
     cases j with
     | zero=>rfl
     | succ j=>
        simp only [bitMap,bindMap,liftMap,numberMap,nEnv,ATG.TwoSorted.push,Nat.succ_ne_zero,if_false,Function.comp_apply]
        change (value standardStructure (weaken z) (ATG.BinaryPVFOL.extend u (fun _=>x))).size=0
        rw [value_weaken]
        exact Nat.size_zero
 rw [hn]
 exact bit_canonical _ _ _

theorem clockCode_exact (x:Nat):(evalCode clockCode (fun _=>x)).size=towerBound x.size:=by
 change (ATG.BinaryPVFormation.evalTerm (clockOf numberMap noStrings towerBoundTerm) _).size=_
 rw [clockOf_exact,term_exact standardBridge,tower_bound_std]
 rfl

theorem pack_actual {n:Nat}(p:Code (n+1))(x:Args n)(P:Nat→Prop)
 (hp:∀ u,evalCode p (ATG.BinaryPVFormation.push u x)=boolNum (P u.size))(c:Nat):
 evalCode (compRaw p) (ATG.BinaryPVFormation.push c x)=pack P c.size := by
 apply raw_iter_exact
 · rfl
 · intro u;rw [compStep_eval,hp,pack_succ];rfl
 · intro d
   change pack P d.size≤2^(d.size*Nat.size 1)
   rw [Nat.size_one,Nat.mul_one]
   exact (pack_lt _ _).le

theorem descriptorCode_exact (x:Nat):
 evalCode descriptorCode (fun _=>x)=pack (Allowed x.size) (towerBound x.size):=by
 change evalCode (compRaw slotCode) (fun j=>ATG.BinaryPVFormation.evalTerm ((![.app clockCode ![.var 0],.var 0] : Fin 2→Term 1) j) (fun _=>x))=_
 rw [ATG.BinaryPVCompare.eval_vec2]
 have he:![evalCode clockCode (fun _=>x),x]=ATG.BinaryPVFormation.push (evalCode clockCode (fun _=>x)) (fun _:Fin 1=>x):=by
   funext j;cases j using Fin.cases with
   | zero=>rfl
   | succ j=>rw [Fin.eq_zero j];rfl
 change evalCode (compRaw slotCode) ![evalCode clockCode (fun _=>x),x]=_
 rw [he,pack_actual _ _ _ (fun u=>slotCode_exact u x),clockCode_exact]

theorem pack_bits (P:Nat→Prop)(k:Nat):(pack P k).bits=(bits k P).val:=by
 unfold pack boolList bits
 change (decodeBits _).bits=trim _
 rw [←decode_trim]
 exact decode_canon_bits _ (trim_canon _)

theorem descriptorCode_record (x:Nat):
 SymbolicRecord x.size (evalCode descriptorCode (fun _=>x)).bits:=by
 rw [descriptorCode_exact,pack_bits]
 exact ⟨bits_length _ _,fun b hb=>by rw [bits_spec];simp [hb]⟩

theorem descriptorCode_polynomial (x:Nat):
 (evalCode descriptorCode (fun _=>x)).size≤
 x.size^4+36*x.size^3+449*x.size^2+2252*x.size+3911:=by
 rw [←Nat.size_eq_bits_len]
 exact symbolic_record_length (descriptorCode_record x)

#print axioms slotCode_exact
#print axioms clockCode_exact
#print axioms pack_actual
#print axioms descriptorCode_exact
#print axioms pack_bits
#print axioms descriptorCode_record
#print axioms descriptorCode_polynomial
end
end ATG.PaperIVLocal1082
