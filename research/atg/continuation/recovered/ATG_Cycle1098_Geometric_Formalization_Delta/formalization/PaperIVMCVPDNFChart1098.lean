import PaperIVMCVPDNFEdges1098
import PaperIVChartInvariant1098
import PaperIIIMCVPDNFIteration

namespace ATG.PaperIVMCVPDNFChart1098
open ATG.TwoSorted FullFormula ATG.GuardedResourcePrograms ATG.MonotoneTV0
open PaperI.NativeFormula ATGPaperIIIModEntail ATGPaperIIIModSyntax ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open ATG.PaperIVBalanced1083 ATG.PaperIVBalanced1079 ATG.PaperIVMCVPEmitter1097 ATGPaperIIIMCVPDNF
open ATGPaperIIIMCVPDNFIteration ATG.PaperIVMCVPDNFEdges1098 ATG.PaperIVChartInvariant1098
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

/-- Initially only chart wire zero is positively true, and all other
    wires are negatively true. Unused slots never receive a positive
    initialization. -/
def initFormula:Formula :=
  (or (eq (free 0) (slotE zero 1)) (existsN (free 2) fun i=>
    and (PaperI.NativeFormula.not (eq i zero)) (eq (free 0) (slotE i 0)))) 0

theorem init_sem (M:Model)(n:NEnv M)(q:SEnv M)(x:M.Num):
    Eval M (push x n) q initFormula↔x=slotM M M.zero 1∨
      ∃ i,M.le i (n 1)∧i≠M.zero∧x=slotM M i 0:=by
  simp [initFormula,slotE,slotM,free,zero,one,add,mul,succ,eq,le,lt,PaperI.NativeFormula.and,
    PaperI.NativeFormula.or,PaperI.NativeFormula.not,existsN,Eval,evalTerm,push,evalNatTerm_generic,numeral,nv,suc]

theorem init_pos (M:Model)(HV:Satisfies M V0.Axiom)(n:NEnv M)(q:SEnv M)(i:M.Num):
    Eval M (push (slotM M i 1) n) q initFormula↔i=M.zero:=by
  simp [init_sem,slot_eq_iff HV q]
theorem init_neg (M:Model)(HV:Satisfies M V0.Axiom)(n:NEnv M)(q:SEnv M)(i:M.Num)(hi:M.le i (n 1)):
    Eval M (push (slotM M i 0) n) q initFormula↔i≠M.zero:=by
  simp [init_sem,slot_eq_iff HV q,hi]

/-- Actual TV⁰ DNF iteration satisfies the full dual-rail invariant
    interface. Only the original one-hot row source and gate tags are
    supplied as strings. -/
theorem actual_chart_trace (M:Model)(HV:Satisfies M V0.Axiom)(HT:Satisfies M TV0Axiom)
    (m:M.Num)(q:SEnv M)(hWF:GateWF M m m q)(ha:AcyclicRows M m q):
    ∃ Y,ChartTrace M m q Y:=by
  let n:NEnv M:=fun i=>if i=0 then M.mul (suc M m) (nv M 4) else m
  have hg:n 0=M.mul (suc M (n 1)) (nv M 4):=rfl
  have hm:n 1=m:=rfl
  obtain ⟨Y,hI,hT⟩:=actual_DNF_iteration M HV HT AFormula OFormula initFormula n q
  have bnd(i:M.Num)(j:Nat)(hi:M.le i m)(hj:j<4):strict M (slotM M i j) (n 0):=
    slot_bound HV q m i j hi hj
  have T(z i:M.Num)(j:Nat)(hz:strict M z m)(hi:M.le i m)(hj:j<4):
      RowBit M Y (suc M z) (slotM M i j)↔Step M n q z (slotM M i j) (RowBit M Y z):=
    hT z hz.1 _ (bnd i j hi hj)
  refine ⟨Y,?_⟩
  constructor
  · intro i hi
    change (RowBit M Y M.zero (slotM M i 1)↔i=M.zero)∧(RowBit M Y M.zero (slotM M i 0)↔i≠M.zero)
    exact ⟨(hI _ (bnd i 1 hi (by decide))).trans (init_pos M HV n q i),
      (hI _ (bnd i 0 hi (by decide))).trans (init_neg M HV n q i hi)⟩
  · intro z hz i hi hn
    obtain ⟨a,b,c,ha',hb',hc',hr,_⟩:=hWF z hz
    have hc:= (ha z hz a b c ha' hb' hc' hr).2.2
    subst c
    change (RowBit M Y (suc M z) (slotM M i 1)↔RowBit M Y z (slotM M i 1))∧
      (RowBit M Y (suc M z) (slotM M i 0)↔RowBit M Y z (slotM M i 0))
    exact ⟨(T z i 1 hz hi (by decide)).trans (step_hold_1 HV q n z a b (suc M z) i _ hg hWF hz ha' hb' hc' hr hi hn),
      (T z i 0 hz hi (by decide)).trans (step_hold_0 HV q n z a b (suc M z) i _ hg hWF hz ha' hb' hc' hr hi hn)⟩
  · intro z hz a b c ha' hb' hc' hr tag
    have h1:=(T z c 1 hz hc' (by decide)).trans (step_pos HV q n z a b c _ hg hWF hz ha' hb' hc' hr)
    have h0:=(T z c 0 hz hc' (by decide)).trans (step_neg HV q n z a b c _ hg hWF hz ha' hb' hc' hr)
    exact ⟨by simpa [Pos,LayerBit,railM,RowBit,evenM,slotM,tag] using h1,
      by simpa [ATG.PaperIVChartInvariant1098.Neg,Pos,LayerBit,railM,RowBit,evenM,slotM,tag] using h0⟩
  · intro z hz a b c ha' hb' hc' hr tag
    have h1:=(T z c 1 hz hc' (by decide)).trans (step_pos HV q n z a b c _ hg hWF hz ha' hb' hc' hr)
    have h0:=(T z c 0 hz hc' (by decide)).trans (step_neg HV q n z a b c _ hg hWF hz ha' hb' hc' hr)
    constructor
    · simp only [Pos,ATG.PaperIVChartInvariant1098.Neg,LayerBit,railM]
      change RowBit M Y (suc M z) (slotM M c 1)↔
        (RowBit M Y z (slotM M a 1)∧RowBit M Y z (slotM M b 0))∨
        (RowBit M Y z (slotM M a 0)∧RowBit M Y z (slotM M b 1))
      simp [tag] at h1
      exact h1.trans or_comm
    · simp only [Pos,ATG.PaperIVChartInvariant1098.Neg,LayerBit,railM]
      change RowBit M Y (suc M z) (slotM M c 0)↔
        (RowBit M Y z (slotM M a 1)∧RowBit M Y z (slotM M b 1))∨
        (RowBit M Y z (slotM M a 0)∧RowBit M Y z (slotM M b 0))
      simp [tag] at h0
      exact h0.trans or_comm

theorem tv0_chart_evaluator (M:Model)(HV:Satisfies M V0.Axiom)(HT:Satisfies M TV0Axiom)
    (m:M.Num)(q:SEnv M)(hWF:GateWF M m m q)(ha:AcyclicRows M m q):
    ∃ W,GateWitness M m m q W:=by
  obtain ⟨Y,hY⟩:=actual_chart_trace M HV HT m q hWF ha
  exact chart_witness_of_trace M HV m q hWF ha Y hY

#print axioms init_sem
#print axioms init_pos
#print axioms init_neg
#print axioms actual_chart_trace
#print axioms tv0_chart_evaluator
end ATG.PaperIVMCVPDNFChart1098
