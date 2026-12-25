import PaperIIIInterpreterFold

namespace ATGPaperIIIInterpreterSchedule
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIIV0Mod
open ATGPaperIIIModEntail ATGPaperIIICNBare ATGPaperIIICNBarePow
open ATGPaperIIIGenericScanRows ATGPaperIIIGenericScanStep ATGPaperIIINativeSelector
open ATGPaperIIIInterpreterCode ATGPaperIIIInterpreterGrant
open PaperI.NativeFormula
open ATG.GuardedResourcePrograms
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000

def CmdRole (M : Model) (n T : M.Num) (W : M.Str) (k : M.Num) (j : Nat) : Prop :=
  ∃ c∈roleCodes j,CmdRead M n T W k (nv M c)
def cmdRoleP (j : Nat) (n T k : E) : P :=
  anyP ((roleCodes j).map fun c=>cmdBitP n T k (numeral c))

theorem cmdRole_sem (M : Model) (ns : NEnv M) (W : M.Str) (b j : Nat) (n T k : E) :
    Eval M ns (fun _=>W) (cmdRoleP j n T k b) ↔
      CmdRole M (evalTerm M ns (fun _=>W) (n b)) (evalTerm M ns (fun _=>W) (T b)) W
        (evalTerm M ns (fun _=>W) (k b)) j := by
  unfold cmdRoleP CmdRole
  rw [anyP_sem]
  constructor
  · rintro ⟨f,hf,h⟩
    obtain ⟨c,hc,rfl⟩:=List.mem_map.mp hf
    exact ⟨c,hc,by simpa only [numeral,evalNatTerm_generic,ATGPaperIIINativeCheckerLive.numValue_nv] using
      (cmdBit_sem M ns W b n T k (numeral c)).mp h⟩
  · rintro ⟨c,hc,h⟩
    exact ⟨_,List.mem_map.mpr ⟨c,hc,rfl⟩,(cmdBit_sem M ns W b n T k (numeral c)).mpr
      (by simpa only [numeral,evalNatTerm_generic,ATGPaperIIINativeCheckerLive.numValue_nv] using h)⟩

def CmdCell (M : Model) (n T : M.Num) (W : M.Str) (k h : M.Num) (j : Nat) : Prop :=
  CmdRead M n T W k (cellCol M (nv M Bq) n T (nv M j) h)
def cmdCellP (j : Nat) (n T k h : E) : P := cmdBitP n T k (bCellE n T (numeral j) h)

theorem cmdCell_sem (M : Model) (ns : NEnv M) (W : M.Str) (b j : Nat) (n T k h : E) :
    Eval M ns (fun _=>W) (cmdCellP j n T k h b) ↔
      CmdCell M (evalTerm M ns (fun _=>W) (n b)) (evalTerm M ns (fun _=>W) (T b)) W
        (evalTerm M ns (fun _=>W) (k b)) (evalTerm M ns (fun _=>W) (h b)) j := by
  rw [cmdCellP,cmdBit_sem]
  simp only [CmdCell,bCellE,add,mul,succ,numeral,evalTerm,evalNatTerm_generic,
    ATGPaperIIINativeCheckerLive.numValue_nv,cellCol,cellBaseM,headBaseM,one,ATGPaperIIIV0Arith.suc]

/-- Logical role-relative work-cell value from actual supplied row, not a
separate tape or oracle. dst=false means current source tape. -/
def CmdValue (M : Model) (dst : Bool) (n T : M.Num) (W : M.Str) (k h : M.Num) : Prop :=
  (CmdRole M n T W k 0 ∧ CmdCell M n T W k h (if dst then 1 else 0)) ∨
  (CmdRole M n T W k 1 ∧ CmdCell M n T W k h (if dst then 0 else 1))
def cmdValueP (dst : Bool) (n T k h : E) : P :=
  or (and (cmdRoleP 0 n T k) (cmdCellP (if dst then 1 else 0) n T k h))
     (and (cmdRoleP 1 n T k) (cmdCellP (if dst then 0 else 1) n T k h))

theorem cmdValue_sem (M : Model) (ns : NEnv M) (W : M.Str) (dst : Bool) (b : Nat) (n T k h : E) :
    Eval M ns (fun _=>W) (cmdValueP dst n T k h b) ↔
      CmdValue M dst (evalTerm M ns (fun _=>W) (n b)) (evalTerm M ns (fun _=>W) (T b)) W
        (evalTerm M ns (fun _=>W) (k b)) (evalTerm M ns (fun _=>W) (h b)) := by
  simp only [cmdValueP,PaperI.NativeFormula.and,PaperI.NativeFormula.or,Eval,cmdRole_sem,cmdCell_sem,CmdValue]

def layerStart (M : Model) (g z : M.Num) := M.add (M.add g g) (M.mul z (layerSize M g))
def layerStartE (g z : E) := add (add g g) (mul z (layerSizeE g))

theorem layerStart_eval (M : Model) (n : NEnv M) (s : SEnv M) (b : Nat) (g z : E) :
    evalTerm M n s (layerStartE g z b)=layerStart M (evalTerm M n s (g b)) (evalTerm M n s (z b)) := rfl

theorem checkpoint_cmdValue (M : Model) (g n T : M.Num) (W : M.Str) (z h : M.Num) :
    checkpointValue M g n T W z h ↔ CmdValue M false n T W (layerStart M g z) h := by
  simp only [checkpointValue,CmdValue,CmdRole,CmdCell,CmdRead,cmdTime,layerStart,checkpointTime,
    List.mem_cons,List.not_mem_nil,or_false,Bool.false_eq_true,if_false]
  constructor
  · rintro ⟨j,rfl|rfl,hc,hv⟩
    · exact Or.inl ⟨hc,hv⟩
    · exact Or.inr ⟨hc,hv⟩
  · rintro (⟨hc,hv⟩|⟨hc,hv⟩)
    · exact ⟨0,Or.inl rfl,hc,hv⟩
    · exact ⟨1,Or.inr rfl,hc,hv⟩

/-- Bounded induction on actual role-relative cells; the local premise is
    one-step preservation at the indicated real command checkpoints. -/
def segmentNums (n T start h : M.Num) : NEnv M :=
  fun i=>if i=0 then n else if i=1 then T else if i=2 then start else h
def segmentEqFormula (dst : Bool) : Formula :=
  let u:=free 0; let n:=free 1; let T:=free 2; let start:=free 3; let h:=free 4
  (iff (cmdValueP dst n T (add start u) h) (cmdValueP dst n T start h)) 0

theorem segmentEq_sem (M : Model) (dst : Bool) (n T start h u : M.Num) (W : M.Str) :
    Eval M (push u (segmentNums n T start h)) (fun _=>W) (segmentEqFormula dst) ↔
      (CmdValue M dst n T W (M.add start u) h ↔ CmdValue M dst n T W start h) := by
  simp only [segmentEqFormula,iff,PaperI.NativeFormula.and,imp,Eval,cmdValue_sem,free,add,evalTerm,
    push,segmentNums,Nat.one_ne_zero,if_true,if_false]
  exact ⟨fun h=>⟨h.1,h.2⟩,fun h=>⟨h.mp,h.mpr⟩⟩

variable {M : Model} (F : BasicFacts M) (HV : Satisfies M V0.Axiom) (s : SEnv M)
include F HV s

theorem command_value_segment (dst : Bool) (n T start h len : M.Num) (W : M.Str)
    (H : ∀ u,strict M u len→(CmdValue M dst n T W (suc M (M.add start u)) h ↔
      CmdValue M dst n T W (M.add start u) h)) :
    CmdValue M dst n T W (M.add start len) h ↔ CmdValue M dst n T W start h := by
  apply (segmentEq_sem M dst n T start h len W).mp
  apply bounded_induction F HV (segmentEqFormula dst) (segmentNums n T start h) (fun _=>W) len
  · apply (segmentEq_sem M dst n T start h M.zero W).mpr
    rw [F.B3]
  · intro u hu ih
    apply (segmentEq_sem M dst n T start h (suc M u) W).mpr
    rw [F.B4,H u hu,(segmentEq_sem M dst n T start h u W).mp ih]

theorem layerStart_suc (g z : M.Num) :
    layerStart M g (suc M z)=M.add (layerStart M g z) (layerSize M g) := by
  unfold layerStart
  rw [suc_mul F HV s,←add_assoc F HV s]

theorem layerStart_zero (g : M.Num) : layerStart M g M.zero=M.add g g := by
  unfold layerStart
  rw [zero_mul F HV s,F.B3]

theorem layer_slot_addr (g z j : M.Num) :
    layerAddr M g z j=M.add (layerStart M g z) j := by
  unfold layerAddr layerStart
  simp only [add_assoc F HV s]

#print axioms cmdRole_sem
#print axioms cmdCell_sem
#print axioms cmdValue_sem
#print axioms checkpoint_cmdValue
#print axioms segmentEq_sem
#print axioms command_value_segment
#print axioms layerStart_suc
#print axioms layerStart_zero
#print axioms layer_slot_addr
end ATGPaperIIIInterpreterSchedule
