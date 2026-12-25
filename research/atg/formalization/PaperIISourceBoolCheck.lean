import PaperIISourceModel
import PaperIIDynamicPositive
import PaperIIPCMDecisionFull

/-! A normalized arbitrary Boolean-valued native source becomes an
actual decision checker in the five-work stage layout. Source output
is generated at runtime, physically cleaned to the canonical key
layout, then one ordinary row reads the first bit and emits the
decision terminal. Rejection preserves the real cleanup contract. -/
namespace ATG.PaperII.SourceBoolCheck
open PaperI.Native ATG.PaperII.Loader ATG.PaperII.FiniteList
open ATG.PaperII.DynamicStages ATG.PaperII.KeyMove
open ATG.PaperII.Comparator (branchCode symbol symbol_lt)
open SourceModel
abbrev Bits:=PaperI.Native.Bits

def observer : PCMDecisionFull.Spec where
  q:=1
  action:=fun _ _ w v x y z=>⟨if v=2 then 1 else 2,1,w,1,v,1,x,1,y,1,z,1⟩
  pos:=by decide
  legal:=by
    intro s a w v x y z hs ha hw hv hx hy hz
    change (if v=2 then 1 else 2)≤2 ∧ 1<3 ∧ w<3 ∧ 1<3 ∧ v<3 ∧ 1<3 ∧ x<3 ∧ 1<3 ∧ y<3 ∧ 1<3 ∧ z<3 ∧ 1<3
    split <;> omega

def observed (a:Bits):Bool:=symbol a 0==2

def terminal (a:Bits):Nat:=if observed a then 1 else 2

theorem observer_step (a F:Bits) (T:Nat):
    step .decision (some (PCMDecisionFull.code observer)) F (initialCfg a [] T)=
      {initialCfg a [] T with state:=terminal a} := by
  let A:=tab T (symbol [])
  let B:=tab T (symbol a)
  let C:=tab T (fun _=>0)
  let D:=List.replicate (T+1) 0
  have ha:A.getD 0 0=0:=by rw [tab_get _ _ _ (Nat.zero_le _)];rfl
  have hb:B.getD 0 0=symbol a 0:=tab_get _ _ _ (Nat.zero_le _)
  have hc:C.getD 0 0=0:=tab_get _ _ _ (Nat.zero_le _)
  have hd:D.getD 0 0=0:=by simp [D,List.getD_eq_getElem?_getD]
  change step .decision (some (PCMDecisionFull.code observer)) F
    (PCMDecisionFull.cfg 0 0 0 0 0 0 0 A B C D D)=
    PCMDecisionFull.cfg (terminal a) 0 0 0 0 0 0 A B C D D
  rw [PCMDecisionFull.step_live _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (by decide) (by rw [ha];decide) (by rw [hb];exact symbol_lt _ _)
      (by rw [hc];decide) (by rw [hd];decide) (by rw [hd];decide)]
  simp only [observer,ha,hb,hc,hd,moveHead,moveInput]
  have hA:A.set 0 0=A:=by simpa only [ha] using PCMRight.set_same A 0
  have hB:B.set 0 (symbol a 0)=B:=by simpa only [hb] using PCMRight.set_same B 0
  have hC:C.set 0 0=C:=by simpa only [hc] using PCMRight.set_same C 0
  have hD:D.set 0 0=D:=by simpa only [hd] using PCMRight.set_same D 0
  rw [hA,hB,hC,hD]
  simp [terminal,observed]

theorem observe_single (b:Bool):observed [b]=b := by
  cases b <;> decide

def code (R : SourceModel.Routine) (x:Bits):Code :=
  branchCode (NormalizedSearch.code R.code x) (PCMDecisionFull.code observer) 0 0

theorem code_legal (R:SourceModel.Routine) (x:Bits):Legal .decision (code R x):=
  branch_legal_wide _ _ _ _ (NormalizedSearch.code_legal R.code x R.legal)
    (PCMDecisionFull.code_legal observer) (Nat.zero_le _) (Nat.zero_le _)

def report (R:SourceModel.Routine) (x:Bits) (T:Nat):CheckReport :=
  ⟨4*firstTime R x+8,shiftConfig (NormalizedSearch.code R.code x).q
    {initialCfg (value R x) [] T with state:=terminal (value R x)},value R x,[]⟩

theorem verdict (R:SourceModel.Routine) (x:Bits) (T:Nat):
    checkOK (code R x) (report R x T) ↔ observed (value R x)=true := by
  unfold checkOK report code branchCode
  simp only [shiftConfig,PCMDecisionFull.code,observer,terminal]
  cases h:observed (value R x) <;> simp [h]

theorem actual_runs (R:SourceModel.Routine) (x F:Bits) (T:Nat)
    (hT:firstTime R x<T):
    Runs (code R x) F (initial .decision (some (code R x)) T)
      (report R x T).ticks (report R x T).last := by
  let G:=NormalizedSearch.code R.code x
  let B:=PCMDecisionFull.code observer
  let a:=value R x
  let t:=4*firstTime R x+7
  let c:=initial .decision (some G) T
  let mid:=shiftConfig G.q (initialCfg a [] T)
  let z:={initialCfg a [] T with state:=terminal a}
  have hg:=NormalizedSearch.code_legal R.code x R.legal
  have hb:=PCMDecisionFull.code_legal observer
  have hgr:=NormalizedCleanup.normalized_ready R.code x F T (firstTime R x) (sourceAt R x T (firstTime R x))
    R.legal (actual_sourceRun R x T (by omega)) (actual_stop R x T (by omega)) hT
  rw [actual_value R x T (by omega)] at hgr
  have hRun:Runs G F c t mid:=hgr.2.2
  have hi:PaperI.Native.Inv .decision (some G) F T 0 c:=initial_inv _ _ _ _
  have hmid:=run_inv G F c mid T 0 t hg hi hRun
  have hiB:PaperI.Native.Inv .decision (some B) F T (0+t) {mid with state:=0}:=
    inv_replace_state G B F T _ 0 mid hmid (Nat.zero_le _)
  have he:{mid with state:=0}=initialCfg a [] T:=rfl
  have hB:Runs B F {mid with state:=0} 1 z:=by
    rw [he]
    constructor
    · exact observer_step a F T
    · intro j hj
      have h:j=0:=by omega
      subst j
      change 0<1
      decide
  have hr:=run_branch_then G B F c mid z T 0 t 1 0 0 0 hg hb hi
    (by dsimp [t];omega) hRun (Or.inl ⟨by rfl,rfl⟩) hB hiB
  have hOrigin:initial .decision (some (code R x)) T=c:=same_origin _ _ T (code_legal R x) hg
  rw [hOrigin]
  exact hr

theorem ready (R:SourceModel.Routine) (x F:Bits) (T:Nat)
    (hT:(report R x T).ticks≤T) :
    checkReady (code R x) F T (report R x T) := by
  have ht:firstTime R x<T:=by change 4*firstTime R x+8≤T at hT;omega
  have hlen:(value R x).length≤T:=(value_length R x).trans (by omega)
  refine ⟨by change 0<4*firstTime R x+8;omega,actual_runs R x F T ht,?_⟩
  cases hv:observed (value R x) with
  | true =>
    left
    simp [report,code,branchCode,shiftConfig,terminal,hv,PCMDecisionFull.code,observer]
  | false =>
    right
    refine ⟨?_,?_,?_⟩
    · simp [report,code,branchCode,shiftConfig,terminal,hv,PCMDecisionFull.code,observer]
    · simp [report,K,hlen]
    · simp [report,code,branchCode,shiftConfig,terminal,hv,PCMDecisionFull.code,observer,Nat.add_assoc,initialCfg,ATG.PaperII.KeyMove.cfg]

#print axioms observer_step
#print axioms observe_single
#print axioms code_legal
#print axioms verdict
#print axioms actual_runs
#print axioms ready
end ATG.PaperII.SourceBoolCheck
