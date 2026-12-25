import PaperIVSeries1084PowComplete
import PaperIVSeries1084Stage

namespace ATG.PaperIVSeries1084
open ATG.TwoSorted PaperI.NativeFormula ATG.PaperIVSeries1083 ATG.PaperIVSeries1083.Gate
open ATG.PaperIVSeries1080.Candidate (conj)
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

/-- Actual gate atom acceptance requirements not inferable from abstract
numeric equalities alone; the arena packer must give the witnesses. -/
def stageGateAccepted (N : NEnv listModel) (S : SEnv listModel)
    (k h t i : E) (d : Nat) : Prop :=
  let f:=sField h i
  let g:=fun j=>gateBaseT k h t (gField h i j)
  Eval listModel N S (opMul k (nE 2) (f 1) (f 5) (g 0) d) ∧
  Eval listModel N S (opAdd k (f 5) (nE 3) (f 4) (g 1) d) ∧
  (ev N S i d+1<ev N S t d →
    Eval listModel N S (opDivMod k (f 3) (f 1) (f 6) (f 7) (g 2) d) ∧
    Eval listModel N S (opMul k (f 0) (f 6) (f 8) (g 3) d) ∧
    Eval listModel N S (opAdd k (f 8) (nE 3) (sField h (succ i) 0) (g 4) d)) ∧
  (ev N S i d+1=ev N S t d →
    Eval listModel N S (opMul k (nE 0) (f 0) (f 9) (g 5) d) ∧
    Eval listModel N S (opMul k (nE 1) (f 0) (f 10) (g 6) d) ∧
    Eval listModel N S (opDivMod k (f 9) (f 1) (f 11) (f 13) (g 7) d) ∧
    Eval listModel N S (opDivMod k (f 10) (f 1) (f 12) (f 14) (g 8) d) ∧
    Eval listModel N S (opAdd k (f 11) (nE 7) (f 12) (g 9) d))

def powGateAccepted (N : NEnv listModel) (S : SEnv listModel)
    (k h t i : E) (d : Nat) (outer : Bool) : Prop :=
    ∀ j<ev N S h d,
      val (ev N S k d) (S 0) (powerAddr (ev N S h d) (ev N S i d) j outer 0)≠0 →
      let J : E := fun e=>.var (e-(d+1))
      Eval listModel (push j N) S (opMul k (powField h i J outer 1) (powField h i J outer 1)
        (powField h i J outer 4) (gateBaseT k h t (powGate h i J outer 0)) (d+1)) ∧
      Eval listModel (push j N) S (opMul k (powField h i J outer 2) (nE 6)
        (powField h i J outer 5) (gateBaseT k h t (powGate h i J outer 1)) (d+1))

/-- Reverse bridge for every literal stage formula from its actual
checked arithmetic subwitnesses and the exact numeric topology. -/
theorem stage_literal_complete (N : NEnv listModel) (S : SEnv listModel)
    (k h t i : E) (d : Nat)
    (hk : Stable k d) (hh : Stable h d) (ht : Stable t d) (hi : Stable i d)
    (hK:0<ev N S k d)
    (h0:val (ev N S k d) (S 0) 4=0)
    (h1:val (ev N S k d) (S 0) 3=1)
    (h10:val (ev N S k d) (S 0) 6=10)
    (hnumeric : StageNumeric (ev N S t d) (ev N S h d) (val (ev N S k d) (S 0)) (ev N S i d))
    (hg : stageGateAccepted N S k h t i d)
    (hpi : powGateAccepted N S k h t i d false)
    (hpo : powGateAccepted N S k h t i d true) :
    Eval listModel N S (stageLiteral k h t i d) := by
  obtain ⟨hm,ha,hcap,hq,hi',ho',hstep,hfinal⟩:=hnumeric
  dsimp only at hm ha hcap hq hstep hfinal
  obtain ⟨hmEval,haEval,hsEval,hfEval⟩:=hg
  simp only [stageLiteral,ev_conj_cons,ev_conj_nil,and_true,ev_imp,ev_not,ev_lt,ev_eq,
    eval_opEqual,eval_opLess,ev_stage,ev_num,ev_succ]
  refine ⟨hmEval,haEval,?_,?_,
    pow_literal_complete N S k h t i d false hk hh ht hi hK h0 h1 hi' hpi,
    pow_literal_complete N S k h t i d true hk hh ht hi hK h0 h1 ho' hpo,?_,?_⟩
  · rw [h10];exact Nat.not_lt.mpr hcap
  · rw [h0];exact hq
  · intro hj
    obtain ⟨hless,hdiv,hrem,hzero,hprod,hnextP,hnextQ⟩:=hstep hj
    obtain ⟨hd,hm,ha⟩:=hsEval hj
    rw [h0]
    exact ⟨hless,hd,hzero,hm,ha,hnextQ⟩
  · intro hj
    obtain ⟨hpass,hp0,hp1,hq0,hr0,hq1,hr1,hout⟩:=hfinal hj
    obtain ⟨hm0,hm1,hd0,hd1,ha⟩:=hfEval hj
    exact ⟨hpass,hm0,hm1,hd0,hd1,ha⟩

end ATG.PaperIVSeries1084
