import PaperIIPCMListDimensions
import PaperIIPCMCheckerWord
set_option maxHeartbeats 1000000
namespace ATG.PaperII.PCMCertFront1057
open PaperI.Native PCMKernelClosure PCMRecordFields

def unaryOK (w : Word) : Bool := w==List.replicate w.length true

theorem unaryOK_rep : BRep unaryOK := by
  have h:=PCMPairFull.pair _ _ PCMIdentity.identity_rep ProducerBasic.unary_rep
  simpa [unaryOK,eqPair,left_pair,right_pair] using PCMBooleanComp.boolComp _ _ PCMEquality.eq_rep h

theorem unaryOK_exact (w : Word) : unaryOK w=PCMNativeCert.unary w := by
  apply Bool.eq_iff_iff.mpr
  unfold unaryOK PCMNativeCert.unary
  rw [beq_iff_eq]
  induction w with
  | nil=>decide
  | cons b w ih=>
    cases b <;> simp [List.replicate_succ,ih]

def clockInput (w : Word) : Word := pairRaw (nth 1 w++[true]) (nth 3 w)
def shape (w : Word) : Bool :=
  arity 4 w &&
  unaryOK (nth 0 w) &&
  unaryOK (nth 1 w) &&
  !(nth 1 w==[]) &&
  PCMListDimensions.lengthCheck (clockInput w)

theorem clockInput_rep : WRep clockInput := by
  have h:=ProducerClockFields.append_rep _ _ (nth_rep 1) (ProducerBasic.const_rep [true])
  exact PCMPairFull.pair _ _ h (nth_rep 3)

theorem shape_rep : BRep shape := by
  have h0:=PCMBooleanComp.boolComp _ _ unaryOK_rep (nth_rep 0)
  have h1:=PCMBooleanComp.boolComp _ _ unaryOK_rep (nth_rep 1)
  have h2:=PCMBooleanComp.boolComp _ _ (PCMRecordLocal.eqConst_rep []) (nth_rep 1)
  have hn:=PCMBooleanClosure.complement _ h2
  have hc:=PCMBooleanComp.boolComp _ _ PCMListDimensions.dimension_rep clockInput_rep
  exact PCMConjunctionFull.conjunction _ _ (PCMConjunctionFull.conjunction _ _
    (PCMConjunctionFull.conjunction _ _ (PCMConjunctionFull.conjunction _ _ (arity_rep 4) h0) h1) hn) hc

/-- Only the literal certificate front-end: supplied four fields, unary
time/degree with positive degree, genuine clock list of actual d+1 rows.
The packed native trace itself is flat; its row transitions and the
capped arithmetic recurrence are separate checks, not implied here. -/
theorem shape_exact (c : PCMNativeCert.Cert) :
    shape (PCMCheckerWord.encodeCert c)=true ↔
      PCMNativeCert.unary c.time=true ∧ PCMNativeCert.unary c.degree=true ∧
      0<PCMNativeCert.deg c ∧ c.clock.length=PCMNativeCert.deg c+1 := by
  let L:List Word:=[c.time,c.degree,c.trace,ConePack.encode c.clock]
  have hA:arity 4 (ConePack.encode L)=true:=by
    exact (arity_decode _ _).mpr ⟨L,rfl,ConePack.decode_complete _⟩
  have h0:nth 0 (ConePack.encode L)=c.time:=nth_encode L 0 (by change 0<4;decide)
  have h1:nth 1 (ConePack.encode L)=c.degree:=nth_encode L 1 (by change 1<4;decide)
  have h3:nth 3 (ConePack.encode L)=ConePack.encode c.clock:=nth_encode L 3 (by change 3<4;decide)
  change shape (ConePack.encode L)=true↔_
  unfold shape clockInput
  rw [hA,h0,h1,h3,unaryOK_exact,unaryOK_exact]
  simp only [Bool.and_eq_true,Bool.not_eq_true',true_and]
  rw [PCMListDimensions.dimension_encoded]
  simp [PCMNativeCert.deg,List.ne_nil_iff_length_pos,and_assoc]

#print axioms shape_rep
#print axioms shape_exact
end ATG.PaperII.PCMCertFront1057
