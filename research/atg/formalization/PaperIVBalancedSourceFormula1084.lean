import PaperIVBalancedCircuitCompose1084

namespace ATG.PaperIVBalanced1084
open ATG.TwoSorted FullFormula
open PaperI.NativeFormula ATGPaperIIIModEntail ATGPaperIIIModSyntax
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open PaperIVBalanced1079 PaperIVBalanced1081 PaperIVBalanced1082 PaperIVBalanced1083

def nextWFFormula : Formula :=
  (all (free 1) fun i=>existsN (free 0) fun v=>
    and (table (free 0) i v 8)
      (all (free 0) fun w=>imp (table (free 0) i w 8) (eq w v))) 0

theorem nextWF_semantics (M:Model) (n:NEnv M) (s:SEnv M) :
    Eval M n s nextWFFormula ↔ NextWF M (n 0) (n 1) (withNext s s) := by
  simp [nextWFFormula,NextWF,withNext,table,tableM,index,indexM,dim,all,existsN,free,bit,eq,imp,
    PaperI.NativeFormula.and,add,mul,one,succ,suc,Eval,evalTerm,push,evalNatTerm_generic]

theorem two_gate_WF_all_blocks (M:Model) (n:NEnv M) (s:SEnv M)
    (hN:Eval M n s gateWFFormula) (hC:Eval M n (fun j=>s (j+4)) gateWFFormula) :
    ∀ g,M.le g (nv M 2)→GateWF M (n 0) (n 1) (which s g) := by
  intro g hg
  by_cases he:g=M.zero
  · have hw:which s g=s := by funext j; unfold which; rw [if_pos he]
    rw [hw]; exact (gateWF_semantics M n s).mp hN
  · have hw:which s g=(fun j=>s (j+4)) := by funext j; unfold which; rw [if_neg he]
    rw [hw]; exact (gateWF_semantics M n (fun j=>s (j+4))).mp hC

end ATG.PaperIVBalanced1084
