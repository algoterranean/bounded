import PaperIIPCMClockIndexed
import PaperIIPCMOrdinalFull

/-! Actual local native gates for the finite permit computation.
For a numerical answer represented by its raw ordinal word, test whether
its code is less than a bounded unary observed-conflict count by checking
the bounded family of literal ordinal words. No exponential unary
expansion of an arbitrary answer is incurred. -/
namespace ATG.PaperII.PCMPermitLocalGate
open PaperI.Native PCMKernelClosure PCMRecordFields PCMRecordLocal ConePack
open PCMRecordLengthOrder PCMRecordHeadStep

def ordinalAt (w:Word):Word:=PCMEnum.wordAt (nth 0 w).length
theorem ordinalAt_rep : WRep ordinalAt := by
  unfold ordinalAt
  exact PCMWordCompFull.wordComp (fun F=>PCMEnum.wordAt F.length) (nth 0)
    PCMOrdinalFull.wordAt_rep (nth_rep 0)

def hitGate (w:Word):Bool:=
  lenLE (fun w=>nth 0 w++[true]) (nth 1) w && eqW ordinalAt (nth 2) w

theorem hitGate_rep:BRep hitGate := by
  unfold hitGate
  have h0:WRep (fun w=>nth 0 w++[true]):=
    ProducerClockFields.append_rep _ _ (nth_rep 0) (ProducerBasic.const_rep [true])
  exact PCMConjunctionFull.conjunction _ _
    (lenLE_rep _ _ h0 (nth_rep 1))
    (eqW_rep _ _ ordinalAt_rep (nth_rep 2))

def hitInput (i n:Nat) (B:Word):Word:=
  encode [List.replicate i true,List.replicate n true,B]

theorem hitGate_exact (i n:Nat) (B:Word):
    hitGate (hitInput i n B)=true ↔ i<n ∧ PCMEnum.wordCode B=i := by
  have h0:nth 0 (hitInput i n B)=List.replicate i true:=nth_encode _ _ (by simp)
  have h1:nth 1 (hitInput i n B)=List.replicate n true:=nth_encode _ _ (by simp)
  have h2:nth 2 (hitInput i n B)=B:=nth_encode _ _ (by simp)
  simp only [hitGate,Bool.and_eq_true,lenLE_exact,eqW_exact,ordinalAt,h0,h1,h2,
    List.length_append,List.length_replicate,List.length_cons,List.length_nil,Nat.zero_add]
  constructor
  · rintro ⟨hi,hB⟩
    exact ⟨by omega,by rw [←hB,PCMEnum.wordAt_inverse]⟩
  · rintro ⟨hi,hB⟩
    exact ⟨by omega,by rw [←hB,PCMEnum.wordAt_complete]⟩

theorem hit_bound_exact (n:Nat) (B:Word):
    (∃ i<n,hitGate (hitInput i n B)=true) ↔ PCMEnum.wordCode B<n := by
  constructor
  · rintro ⟨i,hi,h⟩
    rw [(hitGate_exact _ _ _).mp h |>.2]
    exact hi
  · intro h
    exact ⟨_,h,(hitGate_exact _ _ _).mpr ⟨h,rfl⟩⟩

/-- Input [past membership bit, past unary progress, present unary progress].
Default and arbitrary malformed data use the same total raw projection
semantics as all earlier native gates. -/
def priorGate (w:Word):Bool:=
  !eqConst [true] (nth 0 w) ||
    lenLE (fun w=>nth 1 w++[true]) (nth 2) w

theorem priorGate_rep:BRep priorGate := by
  unfold priorGate
  have hm:=PCMBooleanComp.boolComp (eqConst [true]) (nth 0) (eqConst_rep [true]) (nth_rep 0)
  have hi:WRep (fun w=>nth 1 w++[true]):=
    ProducerClockFields.append_rep _ _ (nth_rep 1) (ProducerBasic.const_rep [true])
  exact PCMBooleanClosure.disjunction _ _
    (PCMBooleanClosure.complement _ hm) (lenLE_rep _ _ hi (nth_rep 2))

def priorInput (v:Bool) (i j:Nat):Word:=
  encode [[v],List.replicate i true,List.replicate j true]

theorem priorGate_exact (v:Bool) (i j:Nat):
    priorGate (priorInput v i j)=true ↔ !v=true ∨ i<j := by
  have h0:nth 0 (priorInput v i j)=[v]:=nth_encode _ _ (by simp)
  have h1:nth 1 (priorInput v i j)=List.replicate i true:=nth_encode _ _ (by simp)
  have h2:nth 2 (priorInput v i j)=List.replicate j true:=nth_encode _ _ (by simp)
  simp only [priorGate,Bool.or_eq_true,lenLE_exact,h0,h1,h2,
    List.length_append,List.length_replicate,List.length_cons,List.length_nil,Nat.zero_add]
  cases v <;> simp [eqConst] <;> omega

#print axioms ordinalAt_rep
#print axioms hitGate_rep
#print axioms hitGate_exact
#print axioms hit_bound_exact
#print axioms priorGate_rep
#print axioms priorGate_exact
end ATG.PaperII.PCMPermitLocalGate
