import PaperINativeSATStroke

/-! Actual complete unary literal scan on the concrete native SAT machine.
The finite control joins the literal truth into the clause-satisfied bit
and the real work head is returned to blank origin. -/
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
namespace PaperI.NativeSATLiteralRun
open PaperI.Native PaperI.NativeSATCode PaperI.NativeSATToken PaperI.NativeSATTape PaperI.NativeSATStroke
open ATG.PaperII.PCMDecisionCounter
open ATG.PaperII.PCMRight (set_same)
open ATG.PaperII.PCMCutoff (iter iter_add)
open ATG.PaperII

def clauseMode (sat : Bool) : Nat := if sat then 3 else 2
def literalMode (sat positive : Bool) : Nat := 2*clauseMode sat+(if positive then 0 else 1)
def rewindMode (sat : Bool) : Nat := if sat then 8 else 7

theorem literalMode_bounds (sat p : Bool) : 4≤literalMode sat p ∧ literalMode sat p<8 := by
  cases sat <;> cases p <;> decide

theorem sign_read (pre rest : Bits) (T : Nat) (a : Bits) (sat p : Bool) :
    let F:=pre++(if p then tokenPos else tokenNeg)++rest
    iter (step .decision (some nativeCode) F) (cfg T (base (clauseMode sat)) (pre.length+1) 0 (tapeWord T a)) 3=
      cfg T (base (literalMode sat p)) (pre.length+4) 0 (tapeWord T a) := by
  dsimp only
  have hm : clauseMode sat<8 := by cases sat <;> decide
  have h := read_token_word pre rest T (clauseMode sat) 0 (tapeWord T a) false true (!p) hm (tape_good _ _ _)
  have hle : pre.length+4≤(pre++(if p then tokenPos else tokenNeg)++rest).length+1 := by
    cases p <;> simp [tokenPos,tokenNeg]
  cases sat <;> cases p <;> simpa [clauseMode,literalMode,tokenPos,tokenNeg,tokenFinish,bitNat,
      moveInput,moveHead,List.append_assoc,Nat.add_assoc,Nat.min_eq_right hle,tape_origin,tapeWord] using h

theorem end_token_action (sat p b : Bool) :
    tokenFinish (literalMode sat p) 5 (digit b)=
      ⟨rewindMode (sat || (b==p)),2,digit b,0⟩ := by
  cases sat <;> cases p <;> cases b <;> rfl

theorem end_read (pre rest : Bits) (T j : Nat) (a : Bits) (sat p : Bool) (hj:j<a.length) :
    let F:=pre++tokenEnd++rest
    iter (step .decision (some nativeCode) F) (cfg T (base (literalMode sat p)) (pre.length+1) (j+1) (tapeWord T a)) 3=
      cfg T (rewindMode (sat || (a.getD j false==p))) (pre.length+4) j (tapeWord T a) := by
  dsimp only
  have h := read_token_word pre rest T (literalMode sat p) (j+1) (tapeWord T a) true false true
    (literalMode_bounds sat p).2 (tape_good _ _ _)
  have hle : pre.length+4≤(pre++tokenEnd++rest).length+1 := by simp [tokenEnd]
  dsimp only at h
  have hx : 4*bitNat true+2*bitNat false+bitNat true=5 := rfl
  have hb:=tape_bit T a j hj
  rw [hx,hb,end_token_action] at h
  have hs : (tapeWord T a).set (j+1) (digit (a.getD j false))=tapeWord T a := by
    rw [←hb,set_same]
  dsimp only at h
  rw [hs] at h
  simpa [tokenEnd,List.append_assoc,moveInput,moveHead,Nat.add_assoc,Nat.min_eq_right hle] using h

theorem end_rewind (pre rest : Bits) (T j : Nat) (a : Bits) (sat p : Bool) (hj:j<a.length) :
    let F:=pre++tokenEnd++rest
    iter (step .decision (some nativeCode) F) (cfg T (base (literalMode sat p)) (pre.length+1) (j+1) (tapeWord T a)) (3+(j+1))=
      cfg T (base (clauseMode (sat || (a.getD j false==p)))) (pre.length+4) 0 (tapeWord T a) := by
  dsimp only
  rw [iter_add,end_read _ _ _ _ _ _ _ hj]
  let b:=sat || (a.getD j false==p)
  have hle : pre.length+4≤(pre++tokenEnd++rest).length+1 := by simp [tokenEnd]
  have hs : rewindMode b=2∨rewindMode b=7∨rewindMode b=8 := by cases b <;> decide
  have h := rewind_finish (pre++tokenEnd++rest) T (rewindMode b) (pre.length+4) j a hs hle (by omega)
  change iter (step .decision (some nativeCode) (pre++tokenEnd++rest))
    (cfg T (rewindMode b) (pre.length+4) j (tapeWord T a)) (j+1)=_
  rw [h]
  change cfg T (if rewindMode b=2 then 3 else base (rewindMode b-5)) _ _ _=
    cfg T (base (clauseMode b)) _ _ _
  cases b <;> rfl

theorem litTrue_getD (a : Bits) (l : Literal) (h:l.zeroBasedName<a.length) :
    litTrue a l=(a.getD l.zeroBasedName false==l.positive) := by
  simp [litTrue,List.getD_eq_getElem?_getD,h]

theorem literal_run_uniform (pre rest : Bits) (a : Bits) (sat : Bool) (l : Literal)
    (hj:l.zeroBasedName<a.length) :
    let F:=pre++encodeLiteral l++rest
    ∃ t,∀ T,iter (step .decision (some nativeCode) F)
      (cfg T (base (clauseMode sat)) (pre.length+1) 0 (tapeWord T a)) t=
      cfg T (base (clauseMode (sat || litTrue a l))) (pre.length+(encodeLiteral l).length+1) 0 (tapeWord T a) := by
  let sign := if l.positive then tokenPos else tokenNeg
  let strokes := (List.replicate (l.zeroBasedName+1) tokenStroke).flatten
  let n := l.zeroBasedName+1
  let F:=pre++encodeLiteral l++rest
  have hsignlen : sign.length=3 := by unfold sign;split <;> rfl
  have hstrokeslen : strokes.length=3*n := strokes_length n
  have hl : encodeLiteral l=sign++strokes++tokenEnd := by
    simp [encodeLiteral,sign,strokes,List.append_assoc]
  have hf : F=(pre++sign)++strokes++tokenEnd++rest := by unfold F;rw [hl];simp [List.append_assoc]
  let t:=3+(3*n+(3+n))
  refine ⟨t,?_⟩
  intro T
  rw [show t=3+(3*n+(3+n)) from rfl,iter_add]
  have hs:=sign_read pre (strokes++tokenEnd++rest) T a sat l.positive
  dsimp only at hs
  have hsf : pre++sign++(strokes++tokenEnd++rest)=F := by rw [hf];simp [List.append_assoc]
  change iter (step .decision (some nativeCode) (pre++sign++(strokes++tokenEnd++rest))) _ 3=_ at hs
  rw [hsf] at hs
  rw [hs,iter_add]
  have hr:=stroke_scan (pre++sign) (tokenEnd++rest) T (literalMode sat l.positive) 0 n a
    (literalMode_bounds _ _).1 (literalMode_bounds _ _).2
  dsimp only at hr
  have hrf : (pre++sign)++strokes++(tokenEnd++rest)=F := by rw [hf];simp [List.append_assoc]
  change iter (step .decision (some nativeCode) ((pre++sign)++strokes++(tokenEnd++rest))) _ _=_ at hr
  rw [hrf] at hr
  have hp : (pre++sign).length+1=pre.length+4 := by simp [hsignlen]
  rw [hp] at hr
  rw [hr]
  have hend:=end_rewind ((pre++sign)++strokes) rest T l.zeroBasedName a sat l.positive hj
  dsimp only at hend
  have hef : ((pre++sign)++strokes)++tokenEnd++rest=F := hf.symm
  rw [hef] at hend
  have hpos : ((pre++sign)++strokes).length+1=(pre++sign).length+3*n+1 := by simp [hstrokeslen,Nat.add_assoc]
  rw [hpos] at hend
  change iter (step .decision (some nativeCode) F)
    (cfg T (base (literalMode sat l.positive)) ((pre++sign).length+3*n+1) n (tapeWord T a)) (3+n)=_ at hend
  simp only [Nat.zero_add]
  rw [hend,litTrue_getD _ _ hj,hl]
  simp [tokenEnd,hsignlen,hstrokeslen]
  congr 1

#print axioms literalMode_bounds
#print axioms sign_read
#print axioms end_token_action
#print axioms end_read
#print axioms end_rewind
#print axioms litTrue_getD
#print axioms literal_run_uniform
end PaperI.NativeSATLiteralRun
