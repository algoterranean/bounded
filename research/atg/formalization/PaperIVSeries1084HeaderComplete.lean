import PaperIVSeries1084Header
import PaperIVSeries1084InputComplete
import PaperIVSeries1083ArenaTopology

namespace ATG.PaperIVSeries1084
open ATG.TwoSorted PaperI.NativeFormula ATG.PaperIVSeries1083 ATG.PaperIVSeries1083.Gate
open ATG.PaperIVSeries1079 ATG.PaperIVSeries1082
open ATG.PaperIVSeries1080.Candidate (conj)
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

/-- Exact header converse from the generated arithmetic-arena evaluations.
    The two addition and all stage obligations are *literal* Eval premises,
    not the weaker arithmetic equations. -/
theorem reference_header_complete (l t b : Nat) (X Y : List Bool)
    (hlen:X.length=l+1) (hmark:bitAt X l)
    (ht:0<t) (htl:t≤l+3) (hb:b≤1)
    (hv:val (6*l+30) Y 0=binPrefix X l)
    (h3:val (6*l+30) Y 3=1) (h4:val (6*l+30) Y 4=0)
    (h5:val (6*l+30) Y 5=2) (h6:val (6*l+30) Y 6=10)
    (h7:val (6*l+30) Y 7=b)
    (hp:val (6*l+30) Y (stageAddr (3*l+10) 0 0)=1)
    (hq:val (6*l+30) Y (stageAddr (3*l+10) 0 1)=10)
    (hsmall:∀ r<mainSize l t,val (6*l+30) Y r<2^(6*l+30))
    (harea:let K:=6*l+30; let H:=3*l+10
      let A:=(mainSize l t+(2+t*(10+4*H))*(3*K+3))*(2*K+1)
      Y.length=A+1 ∧ bitAt Y A)
    (ha1:Eval listModel (numEnv l t b) (strEnv X Y)
      (opAdd (kT (free 0)) (nE 0) (nE 3) (nE 1)
        (gateBaseT (kT (free 0)) (hT (free 0)) (free 1) (nE 0)) 0))
    (ha2:Eval listModel (numEnv l t b) (strEnv X Y)
      (opAdd (kT (free 0)) (nE 1) (nE 1) (nE 2)
        (gateBaseT (kT (free 0)) (hT (free 0)) (free 1) (nE 1)) 0))
    (hs:∀ i<t, Eval listModel (push i (numEnv l t b)) (strEnv X Y)
      (stageLiteral (kT (free 0)) (hT (free 0)) (free 1) (fun e=>.var (e-1)) 1)) :
    Eval listModel (numEnv l t b) (strEnv X Y) referenceFormula :=by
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
  have hk : ev N S k 0=6*l+30 :=rfl
  have hbnd : 10 < 2^(2*ev N S k 0) :=by
    rw [hk]; exact lt_of_lt_of_le (by decide : 10<2^4) (Nat.pow_le_pow_right (by decide) (by omega))
  change Eval listModel N S (conj [
    lt zero T,le T (add (free 0) (nE 3)),le B one,
    eq (len 0) (succ area),bit area 0,
    all main (fun r=>imp (lt r main) (opSmall k r)),inputLiteral k (free 0),
    opConst k (nE 3) 1,opConst k (nE 4) 0,opConst k (nE 5) 2,opConst k (nE 6) 10,
    imp (eq B zero) (opConst k (nE 7) 0),imp (eq B one) (opConst k (nE 7) 1),
    opAdd k (nE 0) (nE 3) (nE 1) (gateBaseT k h T (nE 0)),
    opAdd k (nE 1) (nE 1) (nE 2) (gateBaseT k h T (nE 1)),
    opEqual k (sField h zero 0) (nE 3),opEqual k (sField h zero 1) (nE 6),
    all T (fun i=>imp (lt i T) (stageLiteral k h T i))] 0)
  have hpos:Eval listModel N S (lt zero T 0):=by
    change 0≤t ∧ 0≠t
    exact ⟨Nat.zero_le _,by omega⟩
  have heq:ev N S area 0=(mainSize l t+(2+t*(10+4*(3*l+10)))*(3*(6*l+30)+3))*(2*(6*l+30)+1):=by
    change (mainSize l t+(2+t*(10+4*(3*l+10)))*(3*(6*l+30)+3))*((6*l+30)+(6*l+30)+1)=_
    ring
  have hlenY:Eval listModel N S (eq (len 0) (succ area) 0):=by
    change Y.length=ev N S area 0+1
    rw [heq];exact harea.1
  have hmarkY:Eval listModel N S (bit area 0 0):=by
    change bitAt Y (ev N S area 0)
    rw [heq];exact harea.2
  refine ⟨hpos,htl,hb,hlenY,hmarkY,?_,
    input_literal_complete _ _ _ _ _ hlen hmark hv,
    (eval_opConst N S k (nE 3) 1 0 (by omega)).mpr h3,
    (eval_opConst N S k (nE 4) 0 0 (by omega)).mpr h4,
    (eval_opConst N S k (nE 5) 2 0 (by omega)).mpr h5,
    (eval_opConst N S k (nE 6) 10 0 hbnd).mpr h6,?_,?_,ha1,ha2,?_,?_,?_,trivial⟩
  · intro r hr hr'
    change Nat at r
    apply (eval_opSmall (push r N) S k (fun e=>.var (e-1)) 1).mpr
    have hlt:r<mainSize l t :=by
      change r≤mainSize l t ∧ r≠mainSize l t at hr'
      exact lt_of_le_of_ne hr'.1 hr'.2
    exact hsmall r hlt
  · intro he
    apply (eval_opConst N S k (nE 7) 0 0 (by omega)).mpr
    exact h7.trans he
  · intro he
    apply (eval_opConst N S k (nE 7) 1 0 (by omega)).mpr
    exact h7.trans he
  · exact (eval_opEqual N S k (sField h zero 0) (nE 3) 0).mpr (hp.trans h3.symm)
  · exact (eval_opEqual N S k (sField h zero 1) (nE 6) 0).mpr (hq.trans h6.symm)
  · intro i _ he
    change Nat at i
    change i≤t ∧ i≠t at he
    exact hs i (lt_of_le_of_ne he.1 he.2)

#print axioms reference_header_complete
end ATG.PaperIVSeries1084
