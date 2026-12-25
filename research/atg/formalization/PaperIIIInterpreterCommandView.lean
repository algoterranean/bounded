import PaperIIIInterpreterCheckpoint
import PaperIIIInterpreterInstruction

namespace ATGPaperIIIInterpreterSchedule
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIIV0Mod
open ATGPaperIIIModEntail ATGPaperIIICNBare ATGPaperIIICNBarePow
open ATGPaperIIIGenericScanRows ATGPaperIIIGenericScanStep ATGPaperIIINativeSelector
open ATGPaperIIIInterpreterCode ATGPaperIIIInterpreterGrant
open PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open ATG.GuardedResourcePrograms
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000

def cmdTime (M : Model) (k : M.Num) := suc M (M.mul (nv M 96) k)
def cmdTimeE (k : E) := succ (mul (numeral 96) k)
def CmdRead (M : Model) (n T : M.Num) (W : M.Str) (k c : M.Num) :=
  RowRead M (nv M Bq) (nv M (width Bq)) n T W (cmdTime M k) c

def cmdBitP (n T k c : E) : P := bit (add (bRowBaseE n T (cmdTimeE k)) c) 0

theorem cmdBit_sem (M : Model) (ns : NEnv M) (W : M.Str) (b : Nat) (n T k c : E) :
    Eval M ns (fun _=>W) (cmdBitP n T k c b) ↔
      CmdRead M (evalTerm M ns (fun _=>W) (n b)) (evalTerm M ns (fun _=>W) (T b)) W
      (evalTerm M ns (fun _=>W) (k b)) (evalTerm M ns (fun _=>W) (c b)) := by
  simp only [cmdBitP,bit,add,mul,succ,numeral,Eval,evalTerm,evalNatTerm_generic,
    ATGPaperIIINativeCheckerLive.numValue_nv,bRowBaseE,bRowSizeE,cmdTimeE,CmdRead,RowRead,baseM,
    rankSizeM,rowSizeM,headBaseM,cmdTime,one,ATGPaperIIIV0Arith.suc]

def accCodes : List Nat := [state 0 0 0 0 1,state 0 0 0 1 1,state 0 0 1 0 1,state 0 0 1 1 1]
def CmdAcc (M : Model) (n T : M.Num) (W : M.Str) (k : M.Num) : Prop :=
  ∃ c∈accCodes,CmdRead M n T W k (nv M c)

def cmdAccP (n T k : E) : P :=
  anyP (accCodes.map fun c=>cmdBitP n T k (numeral c))

theorem cmdAcc_sem (M : Model) (ns : NEnv M) (W : M.Str) (b : Nat) (n T k : E) :
    Eval M ns (fun _=>W) (cmdAccP n T k b) ↔
      CmdAcc M (evalTerm M ns (fun _=>W) (n b)) (evalTerm M ns (fun _=>W) (T b)) W
        (evalTerm M ns (fun _=>W) (k b)) := by
  unfold cmdAccP CmdAcc
  rw [anyP_sem]
  constructor
  · rintro ⟨f,hf,h⟩
    obtain ⟨c,hc,rfl⟩:=List.mem_map.mp hf
    exact ⟨c,hc,by simpa only [numeral,evalNatTerm_generic,ATGPaperIIINativeCheckerLive.numValue_nv] using
      (cmdBit_sem M ns W b n T k (numeral c)).mp h⟩
  · rintro ⟨c,hc,h⟩
    exact ⟨_,List.mem_map.mpr ⟨c,hc,rfl⟩,(cmdBit_sem M ns W b n T k (numeral c)).mpr
      (by simpa only [numeral,evalNatTerm_generic,ATGPaperIIINativeCheckerLive.numValue_nv] using h)⟩

/-- Actual accumulator at the checkpoint after Begin and the first u Reads. -/
def readIndex (M : Model) (g z x u : M.Num) :=
  layerAddr M g z (gateAddr M g x (M.add M.one u))
def readIndexE (g z x u : E) := layerAddrE g z (gateAddrE g x (add one u))
def readAcc (M : Model) (g n T : M.Num) (W : M.Str) (z x u : M.Num) :=
  CmdAcc M n T W (readIndex M g z x u)
def readAccP (g n T z x u : E) : P := cmdAccP n T (readIndexE g z x u)

theorem readIndex_eval (M : Model) (ns : NEnv M) (ss : SEnv M) (b : Nat) (g z x u : E) :
    evalTerm M ns ss (readIndexE g z x u b) =
      readIndex M (evalTerm M ns ss (g b)) (evalTerm M ns ss (z b)) (evalTerm M ns ss (x b))
        (evalTerm M ns ss (u b)) := rfl

theorem readAcc_sem (M : Model) (ns : NEnv M) (W : M.Str) (b : Nat) (g n T z x u : E) :
    Eval M ns (fun _=>W) (readAccP g n T z x u b) ↔
    readAcc M (evalTerm M ns (fun _=>W) (g b)) (evalTerm M ns (fun _=>W) (n b))
      (evalTerm M ns (fun _=>W) (T b)) W (evalTerm M ns (fun _=>W) (z b)) (evalTerm M ns (fun _=>W) (x b))
        (evalTerm M ns (fun _=>W) (u b)) := by
  rw [readAccP,cmdAcc_sem,readIndex_eval]
  rfl

variable {M : Model} (F : BasicFacts M) (HV : Satisfies M V0.Axiom) (s : SEnv M)
include F HV s

theorem readIndex_suc (g z x u : M.Num) :
    readIndex M g z x (suc M u)=suc M (readIndex M g z x u) := by
  unfold readIndex layerAddr gateAddr
  rw [F.B4,F.B4,F.B4,F.B4]

theorem readIndex_begin (g z x : M.Num) :
    readIndex M g z x M.zero=suc M (slotAddr M g (.beginGate z x)) := by
  simp only [readIndex,slotAddr,layerAddr,gateAddr,F.B3]
  have H:=F.B4 (M.mul x (gateSize M g)) M.zero
  have h1 : suc M M.zero=M.one := zero_add F HV s M.one
  rw [F.B3,h1] at H
  rw [H,F.B4,F.B4]

theorem readIndex_end (g z x : M.Num) :
    readIndex M g z x g=slotAddr M g (.rewindGate z x M.zero) := by
  simp only [readIndex,slotAddr,F.B3]

#print axioms cmdBit_sem
#print axioms cmdAcc_sem
#print axioms readIndex_eval
#print axioms readAcc_sem
#print axioms readIndex_suc
#print axioms readIndex_begin
#print axioms readIndex_end
end ATGPaperIIIInterpreterSchedule
