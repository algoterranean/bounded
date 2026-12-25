import PaperIVSeries1083ReferenceSyntaxInput
import PaperIVSeries1084GateConst

namespace ATG.PaperIVSeries1084
open ATG.TwoSorted PaperI.NativeFormula ATG.PaperIVSeries1083 ATG.PaperIVSeries1083.Gate
open ATG.PaperIVSeries1082
open ATG.PaperIVSeries1082.Word (readRow)
open ATG.PaperIVSeries1080.Candidate (conj)
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

def mainSize (l t : Nat) := 8+t*(15+12*(3*l+10))

/-- Literal checker header yields every numerical global premise and
    the *actual* universally quantified stage syntax. -/
theorem reference_header_sound (l t b : Nat) (X Y : List Bool)
    (hr:Eval listModel (numEnv l t b) (strEnv X Y) referenceFormula) :
    let K:=6*l+30; let H:=3*l+10; let F:=val K Y
    0<t ∧ t≤l+3 ∧ b≤1 ∧ F 0=binPrefix X l ∧
    F 3=1 ∧ F 4=0 ∧ F 5=2 ∧ F 6=10 ∧ F 7=b ∧
    F 1=F 0+1 ∧ F 2=F 1+F 1 ∧
    F (stageAddr H 0 0)=1 ∧ F (stageAddr H 0 1)=10 ∧
    (∀ r<mainSize l t, F r<2^K) ∧
    (∀ i<t, Eval listModel (push i (numEnv l t b)) (strEnv X Y)
      (stageLiteral (kT (free 0)) (hT (free 0)) (free 1) (fun e=>.var (e-1)) 1)) :=by
  let N:=numEnv l t b
  let S:=strEnv X Y
  let k:=kT (free 0)
  let h:=hT (free 0)
  let T:=free 1
  let B:=free 2
  let main:=mainCountT h T
  let gc:=add (nE 2) (mul T (gStrideT h))
  let rows:=gateBaseT k h T gc
  let area:=mul rows (succ (add k k))
  have hbounds := literal_reference_number_bounds l t b X Y hr
  have hinp := literal_reference_input_value l t b X Y hr
  change Eval listModel N S (conj [
    lt zero T,le T (add (free 0) (nE 3)),le B one,
    eq (len 0) (succ area),bit area 0,
    all main (fun r=>imp (lt r main) (opSmall k r)),
    inputLiteral k (free 0),
    opConst k (nE 3) 1,opConst k (nE 4) 0,opConst k (nE 5) 2,opConst k (nE 6) 10,
    imp (eq B zero) (opConst k (nE 7) 0),imp (eq B one) (opConst k (nE 7) 1),
    opAdd k (nE 0) (nE 3) (nE 1) (gateBaseT k h T (nE 0)),
    opAdd k (nE 1) (nE 1) (nE 2) (gateBaseT k h T (nE 1)),
    opEqual k (sField h zero 0) (nE 3),opEqual k (sField h zero 1) (nE 6),
    all T (fun i=>imp (lt i T) (stageLiteral k h T i))] 0) at hr
  obtain ⟨_,_,_,_,_,hsmall,_,h3,h4,h5,h6,h7z,h7o,hadd1,hadd2,hp,hq,hstage,_⟩ := hr
  have hk : ev N S k 0=6*l+30 :=rfl
  have hbnd : 10 < 2^(2*ev N S k 0) :=by
    rw [hk]; exact lt_of_lt_of_le (by decide : 10<2^4) (Nat.pow_le_pow_right (by decide) (by omega))
  have hF3 := (eval_opConst N S k (nE 3) 1 0 (by omega)).mp h3
  have hF4 := (eval_opConst N S k (nE 4) 0 0 (by omega)).mp h4
  have hF5 := (eval_opConst N S k (nE 5) 2 0 (by omega)).mp h5
  have hF6 := (eval_opConst N S k (nE 6) 10 0 hbnd).mp h6
  have hF7 : val (6*l+30) Y 7=b :=by
    rcases (show b=0∨b=1 by omega) with he|he
    · have hh:Eval listModel N S (eq B zero 0) :=he
      have hv := (eval_opConst N S k (nE 7) 0 0 (by omega)).mp (h7z hh)
      exact hv.trans he.symm
    · have hh:Eval listModel N S (eq B one 0) :=he
      have hv := (eval_opConst N S k (nE 7) 1 0 (by omega)).mp (h7o hh)
      exact hv.trans he.symm
  have h1 := eval_opAdd_value N S k (nE 0) (nE 3) (nE 1) (gateBaseT k h T (nE 0)) 0 hadd1
  have h2 := eval_opAdd_value N S k (nE 1) (nE 1) (nE 2) (gateBaseT k h T (nE 1)) 0 hadd2
  have hP := (eval_opEqual N S k (sField h zero 0) (nE 3) 0).mp hp
  have hQ := (eval_opEqual N S k (sField h zero 1) (nE 6) 0).mp hq
  change val (6*l+30) Y 3=1 at hF3
  change val (6*l+30) Y 4=0 at hF4
  change val (6*l+30) Y 5=2 at hF5
  change val (6*l+30) Y 6=10 at hF6
  change val (6*l+30) Y 0+val (6*l+30) Y 3=val (6*l+30) Y 1 at h1
  change val (6*l+30) Y 1+val (6*l+30) Y 1=val (6*l+30) Y 2 at h2
  change val (6*l+30) Y (stageAddr (3*l+10) 0 0)=val (6*l+30) Y 3 at hP
  change val (6*l+30) Y (stageAddr (3*l+10) 0 1)=val (6*l+30) Y 6 at hQ
  refine ⟨hbounds.1,hbounds.2.1,hbounds.2.2,hinp,hF3,hF4,hF5,hF6,hF7,?_,h2.symm,hP.trans hF3,hQ.trans hF6,?_,?_⟩
  · rw [hF3] at h1
    exact h1.symm
  · intro r hr
    have hBound : r≤ev N S main 0 := by
      change r≤mainSize l t
      exact hr.le
    have hlt : Eval listModel (push r N) S (lt (fun e=>.var (e-1)) main 1) := by
      change r≤mainSize l t ∧ r≠mainSize l t
      exact ⟨hr.le,hr.ne⟩
    exact (eval_opSmall (push r N) S k (fun e=>.var (e-1)) 1).mp (hsmall r hBound hlt)
  · intro i hi
    have hib : i≤ev N S T 0 := hi.le
    have hi' : Eval listModel (push i N) S (lt (fun e=>.var (e-1)) T 1) := ⟨hi.le,hi.ne⟩
    exact hstage i hib hi'

#print axioms reference_header_sound
end ATG.PaperIVSeries1084
