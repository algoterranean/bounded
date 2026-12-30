import PhysicalRun2455
import InitSemantic2453
namespace ATG.PhysicalRun2455
open ATG.PaperII ATG.PaperII.TMLocal2445 ATG.PaperII.LocalTableau2445
open ATG.PaperII.InitSelector2453 ATG.PaperII.HistoricalCook2429 Selector
open ATG.C2438 ATG.C2430 ATG.BinaryPVFormation ATG.BinaryPVCut
open G2444 PNP.TM PNP.Strings PNP.Complexity
noncomputable section
set_option maxHeartbeats 1500000
def inputLength (s : BitString) (d : Nat) := 2*s.length+2+d
def physicalTime (time : Polynomial) (s : BitString) (d : Nat) := time.eval (inputLength s d)
def physicalB (time : Polynomial) (s : BitString) (d : Nat) :=
  inputLength s d+physicalTime time s d+1
theorem physicalB_pos (time : Polynomial) (s : BitString) (d : Nat) :
    0<physicalB time s d := by unfold physicalB;omega
def physicalProgram {k : Nat} (tm : TM k) (time : Polynomial) (s : BitString) (d : Nat) :
    LocalProgram d (fieldCount k (physicalB time s d)) (portCount k) :=
  program tm (physicalB_pos time s d) (initialPort k _ d s) (initialBit (d:=d) tm s)
def physicalCNF {k : Nat} (tm : TM k) (time : Polynomial) (s : BitString) (d : Nat) : CNF :=
  tableauCNF (physicalProgram tm time s d) (physicalTime time s d)

theorem inputLength_exact (s cert : BitString) (d : Nat) (hc:cert.length=d) :
    (encodeSD s cert).length=inputLength s d := by
  rw [encodeSD_length,hc]
  rfl

theorem physicalProgram_run {k : Nat} (tm : TM k) (time : Polynomial) (s cert : BitString) (d : Nat)
    (hc:cert.length=d) (t : Nat) (ht:t≤physicalTime time s d) :
    run (physicalProgram tm time s d) (selected d cert) t =
      realRow (B:=physicalB time s d) (steps tm (initConfig tm (encodeSD s cert)) t) := by
  unfold physicalProgram
  apply run_physical tm _ _ _ _ _ (physicalTime time s d) _ _ t ht
  · rw [inputLength_exact _ _ _ hc]
    unfold physicalB
    omega
  · intro j
    exact initial_exact_real tm s cert hc j

theorem physicalProgram_accept {k : Nat} (tm : TM k) (time : Polynomial) (s cert : BitString) (d : Nat)
    (hc:cert.length=d) :
    run (physicalProgram tm time s d) (selected d cert) (physicalTime time s d)
      (physicalProgram tm time s d).accept=true ↔
    (steps tm (initConfig tm (encodeSD s cert)) (time.eval (encodeSD s cert).length)).state=.halted .accept := by
  rw [inputLength_exact _ _ _ hc]
  unfold physicalProgram
  apply accept_bit
  · rw [inputLength_exact _ _ _ hc]
    unfold physicalB
    omega
  · intro j
    exact initial_exact_real tm s cert hc j

#print axioms physicalProgram_run
#print axioms physicalProgram_accept
end
end ATG.PhysicalRun2455
