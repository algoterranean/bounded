import PaperIIPCMParamLoop
import PaperIIPCMWordCompFull
set_option maxHeartbeats 300000
set_option linter.unusedSimpArgs false
namespace ATG.PaperII.PCMParamFinishCore
open PaperI.Native PCMKernelClosure PCMClocked PCMSearchTwin
open PCMClockSplice (Good zeroTape zero_good)
open PCMNativePhaseList (Phase offset width)
open PCMSearchPhase (cfg2 run)
open PCMTablesCyclicLink (full branch again fork tailStart)
open PCMTablesCyclicTransfer (transfer_endpoint)
open PCMTablesCycleCount (outputAt)
open PCMTablesUnaryGrow (unary)
open PCMTablesLoopFull (body grow spec)
open SourceVirtualReady (Ready)
open PCMSearchBuffer (srun)
open PCMCutoff (iter iter_add)
open PCMNormalizeSearch (TotalRaw baseRun)

def paramTable (f : Word→Word) (X : Word):Word :=
  ConePack.encode ((List.range ((right X).length+1)).map (fun i=>f (pairRaw (left X) (unary i))))

def V (x : Word) : Word := pairRaw x []
theorem pair_prefix (x u : Word) : pairRaw x u=V x++u:=by
  simp [V,PCMPairFull.pair_raw,List.append_assoc]

theorem pair_length (x u : Word) : (pairRaw x u).length=(V x).length+u.length:=by rw [pair_prefix];simp
theorem pair_index (x : Word) (i : Nat) : pairRaw x (unary i)=V x++unary i:=pair_prefix x (unary i)

theorem table_frames (f : Word→Word) (x u : Word) :
    outputAt (fun w=>f (V x++w)) [] (u.length+1)++List.replicate (u.length+2) true=
      paramTable f (pairRaw x u) :=by
  unfold paramTable outputAt
  rw [left_pair,right_pair,PCMTablesEncoding.encode_frames]
  simp [unary,pair_prefix,List.append_assoc]

theorem routine_result (R : Spec) (e : Nat) (F : Word) (t : Nat) (z : Config)
    (ht:t≤(F.length+2)^(e+1))
    (hr:run R F (cfg ((F.length+2)^(e+1)) 0 0 0 0 (zeroTape ((F.length+2)^(e+1))) (zeroTape ((F.length+2)^(e+1))) []) t=z)
    (hs:z.state=R.q) :
    searchValue (routine R e) (mark F)=z.output :=by
  let T:=(F.length+2)^(e+1)
  let G:=step .search (some (code R)) F
  let c0:=cfg T 0 0 0 0 (zeroTape T) (zeroTape T) []
  have hTerm:(code R).q≤z.state:=by change R.q≤z.state;omega
  have hFreeze:∀ n,iter G z n=z:=by
    intro n;induction n with
    | zero=>rfl
    | succ n ih=>rw [iter,ih];exact terminal_frozen hTerm
  have hRun:iter G c0 T=z:=by
    change iter G c0 t=z at hr
    rw [show T=t+(T-t) by dsimp [T];omega,iter_add,hr,hFreeze]
  rw [searchValue,PCMRunSearchFull.actualLast_routine,PCMSearchTwin.initial_cfg]
  change (if (iter G c0 T).state==(code R).q then (iter G c0 T).output else [])=_
  have hq:(code R).q=R.q:=rfl
  rw [hRun,hs,hq]
  simp

/-- Exact native valid-pair compiler: two remaining obligations are
actual linear prefix initialization and actual linear tail output.
No arbitrary FP closure or source evaluator assumption. -/
def InitOK (P:Spec) (M:Bool) (pre tail:List Phase) (d:Nat) : Prop :=
  ∀ x u:Word,
    let X:=pairRaw x u
    let b:=X.length+2
    let L:=b^d
    let T:=b^(2*d+19)
    ∃ t≤b^(2*d+16),∃ l A B,
      run (PCMNativePhaseList.spec (full pre (body P M) (grow M) tail)) X
        (cfg2 M T 0 0 0 0 (zeroTape T) (zeroTape T) []) t=
        cfg2 M T (offset pre) ((V x).length+1) 0 l A B [] ∧
       Ready A 0 L (V x) ∧ Good B

def TailOK (P:Spec) (M:Bool) (pre tail:List Phase) (d:Nat) : Prop :=
  ∀ x u:Word,
    let X:=pairRaw x u
    let b:=X.length+2
    let L:=b^d
    let T:=b^(2*d+19)
    ∀ l A B prior,
    Ready A 0 L (V x++unary u.length)→Good B→
    ∃ t≤b^(2*d+16),∃ h k m C D,
      run (PCMNativePhaseList.spec (full pre (body P M) (grow M) tail)) X
        (cfg2 M T (tailStart pre (body P M) (grow M)) (X.length+1) 0 l A B prior) t=
        cfg2 M T (width (full pre (body P M) (grow M) tail)) h k m C D
          (mark (prior++List.replicate (u.length+2) true))

/-- Genuine arbitrary-input closure from the valid-pair run, by
canonicalizing the actual original pair projections and using the
already verified unconditional runSearch and strip kernels. -/
theorem canonical_complete (f:Word→Word) (r:PCMEnum.Routine)
    (h:∀ x u,searchValue r (mark (pairRaw x u))=mark (paramTable f (pairRaw x u))) :
    WRep (paramTable f) :=by
  let canonical:=fun w=>pairRaw (left w) (right w)
  have hc:WRep canonical:=PCMPairFull.pair _ _ PCMLeft.left_rep PCMRight.right_rep
  have hw:=PCMWordCompFull.wordComp (searchRaw r) canonical (PCMRunSearchFull.runSearch r) hc
  have hs:=PCMWordCompFull.wordComp strip (fun w=>searchRaw r (canonical w)) PCMStrip.strip_rep hw
  have he:(fun w=>strip (searchRaw r (canonical w)))=paramTable f:=by
    funext w
    unfold canonical searchRaw
    rw [h]
    simp [strip,unmark_mark,paramTable,left_pair,right_pair]
  rw [he] at hs
  exact hs

#print axioms routine_result
#print axioms canonical_complete
end ATG.PaperII.PCMParamFinishCore
