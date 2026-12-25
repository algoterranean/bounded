import PaperISparseBoundedValue1074

namespace PaperI.SparseCandidateFields1074
open PaperI.Native SparseEnumeration1072 SparseFront1073 SparseBoundedValue1074
open ATG.PaperII PCMKernelClosure PCMWordCompFull PCMRecordFields
open ControllerWordOps PCMRecordCompose
open CanonicalClockNative (U)
open ConePack
noncomputable section
set_option maxHeartbeats 200000

def rawPayload : WF := fun w=>PCMRankWord.reverseWord (tailDigits (jWord w))
theorem rawPayload_rep:WRep rawPayload:=
  wordComp PCMRankWord.reverseWord (fun w=>tailDigits (jWord w)) (PCMRankWord.reverseWord_rep PCMPermitTableFull.table)
    (wordComp tailDigits jWord tailDigits_rep jWord_rep)

theorem rawPayload_exact (w:Word)(hn:0<w.length)(hj:0<sparseIndex w):
    rawPayload w=payload (sparseIndex w):=by
  unfold rawPayload
  rw [jWord_exact _ hn,PCMRankWord.reverseWord_exact,payload_from_digits _ hj]
  unfold tailDigits
  unfold U
  rw [PCMRecordHeadStep.predWord_unary]
  simp

def rawCode : WF:=fun w=>left (rawPayload w)
theorem rawCode_rep:WRep rawCode:=wordComp left rawPayload PCMLeft.left_rep rawPayload_rep
def rawCoeff : WF:=fun w=>right (rawPayload w)
theorem rawCoeff_rep:WRep rawCoeff:=wordComp right rawPayload PCMRight.right_rep rawPayload_rep
def cap : WF:=plus jWord (num 2)
theorem cap_rep:WRep cap:=plus_rep _ _ jWord_rep (num_rep _)

theorem rawCoeff_bound (w:Word)(hn:0<w.length)(hj:0<sparseIndex w):
    beValue (rawCoeff w)<(cap w).length:=by
  unfold rawCoeff
  rw [rawPayload_exact _ hn hj,cap,plus_U jWord (num 2) w (sparseIndex w) 2 (jWord_exact _ hn) rfl]
  unfold right
  cases h:RawParser.readPair (mark (payload (sparseIndex w))) with
  | none=>simp [beValue,U]
  | some p=>
    obtain ⟨E,v⟩:=p
    by_cases hv:0<beValue v
    · have hcb:=candidate_bounds (sparseIndex w) hj
      unfold SparseEnumeration1072.candidate at hcb
      rw [h] at hcb
      simp only [hv,if_true] at hcb
      change beValue v <(U (sparseIndex w+2)).length
      simp only [U,List.length_replicate]
      exact Nat.lt_succ_of_le hcb.2.2
    · have hz:beValue v=0:=by omega
      simp [hz,U]

def decodedCoeff : WF:=boundedValue cap rawCoeff
theorem decodedCoeff_rep:WRep decodedCoeff:=boundedValue_rep _ _ cap_rep rawCoeff_rep

theorem decodedCoeff_exact (w:Word)(hn:0<w.length)(hj:0<sparseIndex w):
    decodedCoeff w=U (beValue (rawCoeff w)):=
  boundedValue_exact _ _ _ (rawCoeff_bound w hn hj)

def nonzeroCoeff : Word→Bool := fun w=>isPositive (decodedCoeff w)
theorem nonzeroCoeff_rep:BRep nonzeroCoeff:=
  PCMBooleanComp.boolComp isPositive decodedCoeff isPositive_rep decodedCoeff_rep

def codeField : WF:=sel nonzeroCoeff rawCode (num 0)
theorem codeField_rep:WRep codeField:=sel_rep _ _ _ nonzeroCoeff_rep rawCode_rep (num_rep _)
def coeffField : WF:=sel nonzeroCoeff decodedCoeff (num 1)
theorem coeffField_rep:WRep coeffField:=sel_rep _ _ _ nonzeroCoeff_rep decodedCoeff_rep (num_rep _)

theorem isPositive_U (n:Nat):isPositive (U n)=true↔0<n:=by
  unfold isPositive eq
  by_cases h:0<n
  · have he:PCMRecordHeadStep.eqW id (fun _=>[]) (U n)=false:=
      Bool.eq_false_iff.mpr (fun hh=>by
        have hu:U n=[]:=(PCMRecordHeadStep.eqW_exact _ _ _).mp hh
        have hl:=congrArg List.length hu
        simp [U] at hl
        omega)
    simp [he,h]
  · have hn:n=0:=by omega
    subst n
    have he:PCMRecordHeadStep.eqW id (fun _=>[]) (U 0)=true:=(PCMRecordHeadStep.eqW_exact _ _ _).mpr rfl
    simp [he]

theorem fields_exact (w:Word)(hn:0<w.length)(hj:0<sparseIndex w):
    codeField w=(SparseEnumeration1072.candidate (sparseIndex w)).1 ∧ coeffField w=U (SparseEnumeration1072.candidate (sparseIndex w)).2:=by
  unfold codeField coeffField sel nonzeroCoeff
  rw [decodedCoeff_exact _ hn hj]
  unfold rawCode rawCoeff
  rw [rawPayload_exact _ hn hj]
  unfold SparseEnumeration1072.candidate left right
  cases h:RawParser.readPair (mark (payload (sparseIndex w))) with
  | none=>
    have hp:isPositive (U (beValue ([]:Word)))=false:=Bool.eq_false_iff.mpr (fun hh=>by have he:0<beValue ([]:Word):=(isPositive_U _).mp hh; simp [beValue] at he)
    simp only [Option.map_none,Option.getD_none]
    rw [hp]
    simp [num,U]
  | some p=>
    obtain ⟨E,v⟩:=p
    change (if isPositive (U (beValue v)) then E else num 0 w)=(if 0<beValue v then (E,beValue v) else ([],1)).1 ∧
      (if isPositive (U (beValue v)) then U (beValue v) else num 1 w)=U (if 0<beValue v then (E,beValue v) else ([],1)).2
    by_cases hc:0<beValue v
    · rw [if_pos hc,if_pos ((isPositive_U _).mpr hc),if_pos ((isPositive_U _).mpr hc)]
      simp [hc]
    · have hp:isPositive (U (beValue v))=false:=Bool.eq_false_iff.mpr (fun hh=>hc ((isPositive_U _).mp hh))
      rw [hp]
      simp [hc,num,U]

#print axioms rawPayload_rep
#print axioms rawPayload_exact
#print axioms rawCoeff_bound
#print axioms decodedCoeff_exact
#print axioms isPositive_U
#print axioms fields_exact
end
end PaperI.SparseCandidateFields1074
