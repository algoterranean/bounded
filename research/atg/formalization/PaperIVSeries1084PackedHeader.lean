import PaperIVSeries1084PackedData
import PaperIVSeries1084HeaderComplete
import PaperIVSeries1084NumericTransport
import PaperIVSeries1084ConcreteStageComplete
import PaperIVSeries1083ArenaComplete

namespace ATG.PaperIVSeries1084
open ATG.TwoSorted PaperI.NativeFormula ATG.PaperIVSeries1083 ATG.PaperIVSeries1083.Gate
open ATG.PaperIVSeries1077 ATG.PaperIVSeries1078 ATG.PaperIVSeries1079 ATG.PaperIVSeries1082 ATG.PaperIVSeries1081.Literal
set_option maxHeartbeats 4000000

theorem packed_ref_header (l:Nat) (X:List Bool)(hlen:X.length=l+1)(hmark:bitAt X l)
    (hadds:let n:=binPrefix X l; let t:=(checkerWitness n).length; let b:=checkerBit n
      let N:=numEnv l t b; let S:=strEnv X (packedReference l n)
      let k:=kT (free 0); let h:=hT (free 0); let T:=free 1
      Eval listModel N S (opAdd k (nE 0) (nE 3) (nE 1) (gateBaseT k h T (nE 0)) 0) ∧
      Eval listModel N S (opAdd k (nE 1) (nE 1) (nE 2) (gateBaseT k h T (nE 1)) 0))
    (hg:let n:=binPrefix X l; ∀ i<(checkerWitness n).length,
      stageGateAccepted (push i (numEnv l (checkerWitness n).length (checkerBit n)))
        (strEnv X (packedReference l n)) (kT (free 0)) (hT (free 0))
        (free 1) (fun e=>.var (e-1)) 1) :
    Eval listModel (numEnv l (checkerWitness (binPrefix X l)).length (checkerBit (binPrefix X l)))
      (strEnv X (packedReference l (binPrefix X l))) referenceFormula :=by
  let n:=binPrefix X l
  let t:=(checkerWitness n).length
  let b:=checkerBit n
  let Y:=packedReference l n
  have hn:=binPrefix_bound X l
  obtain ⟨ht,hH,_,_,_,_,_,_,hstage⟩:=actual_reference_packed_numeric l n hn
  obtain ⟨h0,h3,h4,h5,h6,h7,hP,hQ,hsmall,harea⟩:=packed_header_data l n hn
  have htl : t≤l+3 :=by
    have hs:=checker_size_le n l hn
    have hc:=checker_log_length n
    unfold t checkerWitness
    rw [List.length_map]
    omega
  have hb:b≤1:=by
    unfold b
    rw [(checker_correct n).2]
    exact mechanical_bit ultraSchedule.slope ultraSchedule.slope_pos.le (ultraSchedule.slope_lt_one rfl rfl).le n
  apply reference_header_complete l t b X Y hlen hmark ht htl hb h0 h3 h4 h5 h6 h7 hP hQ hsmall harea hadds.1 hadds.2
  intro i hi
  exact concrete_stage_literal l n i X hn hi h4 h3 h6 (hstage i hi) (hg i hi)

#print axioms packed_ref_header
end ATG.PaperIVSeries1084
