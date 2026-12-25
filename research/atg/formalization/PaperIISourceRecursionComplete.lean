import PaperIISourceRecursionTransfer
import PaperIISourceRecursionClockPlan
import PaperIISourceRecursionDrain
import PaperIISourceRecursionCyclicTail
import PaperIIPCMTablesNativeFull
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace ATG.PaperII.SourceRecursionComplete
open PaperI.Native PCMKernelClosure PCMSearchTwin PCMClocked
open PCMClockSplice (Good zeroTape zero_good tape_good)
open PCMNativePhaseList (Phase offset width)
open PCMSearchPhase (cfg2 run)
open PCMSearchBuffer (srun)
open PCMCutoff (iter iter_add)
open SourceRecursionCyclic SourceRecursionTransfer
open SourceNativeEnv SourceRecursionPlan SourceRecursionClockPlan
open ATG.GrammarVPVSorted ATG.GrammarVPVSchemes ATG.GrammarVPVAxiomSchemas
noncomputable section

def initial (P:Spec)(d:Nat):List Phase:=SourceRecursionInit.phases P d
def drain0:List Phase:=SourceRecursionDrain.phases false false
def drain1:List Phase:=SourceRecursionDrain.phases false true
def compiled (P Q:Spec)(d:Nat):Spec:=machine Q (initial P d) drain0 drain1

theorem initWindow (Q:Spec)(pre p0 p1:List Phase):
    ∀ z∈cuts Q pre p0 p1,z<0∨offset pre≤z:=by
  intro z hz
  have ho:=ordered Q pre p0 p1
  have hf:=fork0 Q pre
  simp only [cuts,List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl <;> omega

theorem tailWindow (Q:Spec)(pre p0 p1:List Phase)(M:Bool):
    ∀ z∈cuts Q pre p0 p1,z<tailAt Q pre p0 M∨exitAt Q pre p0 p1 M≤z:=by
  intro z hz
  have ho:=ordered Q pre p0 p1
  simp only [cuts,List.mem_cons,List.mem_nil_iff,or_false] at hz
  cases M <;> rcases hz with rfl|rfl|rfl|rfl|rfl|rfl <;> omega

theorem linkedTail (Q:Spec)(pre:List Phase)(G F:Word)(T L ext l:Nat)(A B:List Nat)(M:Bool)
    (hExt:ext≤G.length+1)(gB:Good B)(hF:F.length+1≤L)
    (hR:SourceRecursionPhysical.Ready M A 0 L ext F):
    ∃ n z,n≤8*L+2*F.length+27 ∧
      iter (step .search (some (code (machine Q pre drain0 drain1))) G)
        (cfg T (tailAt Q pre drain0 M) ext 0 l A B []) n=z ∧
      z.state=(machine Q pre drain0 drain1).q ∧ z.output=mark F:=by
  let bef:=if M then loopPrefix Q pre++drain0++[fork] else loopPrefix Q pre
  let aft:=if M then [fork] else [fork]++drain1++[fork]
  have he:full Q pre drain0 drain1=bef++SourceRecursionDrain.phases false M++aft:=by
    cases M <;> simp [bef,aft,full,drain0,drain1,List.append_assoc]
  have hs:offset bef=tailAt Q pre drain0 M:=by
    cases M <;> simp [bef,tailAt,PCMNativePhaseList.offset_append,offset,PCMTablesCyclicLink.fork,PCMTablesCyclicLink.noop]
  have hv:offset (bef++SourceRecursionDrain.phases false M)=exitAt Q pre drain0 drain1 M:=by
    rw [PCMNativePhaseList.offset_append,hs]
    cases M <;> rfl
  obtain ⟨n,hn,hr⟩:=SourceRecursionDrain.drainSegment bef aft false M G T L ext l A B F hExt gB hF hR
  rw [←he,hs,hv] at hr
  let k:=PCMVirtualSector.cell (PCMFiveSector.offset 0 L (SourceRecursionDrain.sourceSlot M)) (F.length+1)
  have gA:Good A:=(hR 0 (by decide)).good
  change run (PCMNativePhaseList.spec (full Q pre drain0 drain1)) G
    (cfg T (tailAt Q pre drain0 M) ext 0 l A B []) n=
    cfg T (exitAt Q pre drain0 drain1 M) ext k l A B (mark F) at hr
  have hC:=transfer_endpoint Q pre drain0 drain1 G T _ _ _ _ n _ _ _ _ A B A B [] (mark F) gA gB
    (tailWindow Q pre drain0 drain1 M) hr
  let z:=cfg T (machine Q pre drain0 drain1).q ext k l A B (mark F)
  refine ⟨n+1,z,by omega,?_,rfl,rfl⟩
  rw [iter]
  change step .search (some (code (machine Q pre drain0 drain1))) G
    (run (machine Q pre drain0 drain1) G (cfg T (tailAt Q pre drain0 M) ext 0 l A B []) n)=z
  rw [hC]
  exact exit_step Q pre drain0 drain1 M G T ext k l A B (mark F) hExt gA gB

/-- Generic real stateful iteration, for genuine uniformly bounded
generating/transition native sources. The externally supplied unary
counter is consumed on the actual input head. -/
theorem compiled_run (P Q:Spec)(d n:Nat)(params:Word)(F:Nat→Word)
    (hd:0<d)(hswap:PCMTwoClockWrapper.swap d=false)
    (hP:(srun P (pairRaw (List.replicate n true) params) (((pairRaw (List.replicate n true) params).length+2)^d)
      (((pairRaw (List.replicate n true) params).length+2)^d-1)).state=P.q)
    (hF:(srun P (pairRaw (List.replicate n true) params) (((pairRaw (List.replicate n true) params).length+2)^d)
      (((pairRaw (List.replicate n true) params).length+2)^d-1)).output=F 0)
    (hL:∀ i≤n,(F i).length+1≤((pairRaw (List.replicate n true) params).length+2)^d)
    (hSteps:∀ i < n,∃ t < ((pairRaw (List.replicate n true) params).length+2)^d,
      (srun Q (F i) (((pairRaw (List.replicate n true) params).length+2)^d) t).state=Q.q ∧
      (srun Q (F i) (((pairRaw (List.replicate n true) params).length+2)^d) t).output=F (i+1)):
    searchValue (routine (compiled P Q d) (2*d+17)) (mark (pairRaw (List.replicate n true) params))=mark (F n):=by
  let X:=pairRaw (List.replicate n true) params
  let b:=X.length+2
  let L:=b^d
  let T:=b^(2*d+18)
  let pre:=initial P d
  let R:=compiled P Q d
  let post:=segment Q false++segment Q true++drain0++[fork]++drain1++[fork]
  have hb:2≤b:=by dsimp [b];omega
  have hx:X.length=2*n+params.length+1:=by simp [X,pairRaw_length]
  have hn:n≤b:=by dsimp [b];omega
  have hExt:n+1≤X.length+1:=by omega
  obtain ⟨hcap,hinit⟩:=PCMFullClockWrapper.wrapper_bound b d hb
  let T0:=b^(2*d+13)
  change PCMFiveSector.offset 0 L 5≤T0 at hcap
  change PCMPolynomialClock.elapsed b d+(15*L+31)+(10*L+31)+L*(40*L+152)+1≤T0 at hinit
  have hT:T0≤T:=Nat.pow_le_pow_right (by omega) (by omega)
  obtain ⟨s,l,A,hs,hI,hReady,hFL⟩:=SourceRecursionInit.initSegment P d X (F 0) T post (hcap.trans hT) hP hF
  let B:=PCMRight.tape T L
  have gB:Good B:=tape_good _ _
  have gA:Good A:=hReady.work0.good
  have hfull:SourceRecursionInit.phases P d++post=full Q pre drain0 drain1:=by
    simp [pre,post,initial,full,loopPrefix,List.append_assoc]
  rw [hfull,hswap,PCMSearchTwin.initial_cfg] at hI
  change run (PCMNativePhaseList.spec (full Q pre drain0 drain1)) X
    (cfg T 0 0 0 0 (zeroTape T) (zeroTape T) []) s=
    cfg T (offset pre) 1 0 l A B [] at hI
  have hInit:=transfer_endpoint Q pre drain0 drain1 X T 0 0 0 0 s (offset pre) 1 0 l
    (zeroTape T) (zeroTape T) A B [] [] (zero_good _) (zero_good _) (initWindow Q pre drain0 drain1) hI
  have hR0:SourceRecursionPhysical.Ready false A 0 L 1 (F 0):=
    SourceRecursionInit.ready0 _ _ _ _ _ hReady
  obtain ⟨u,C,hu,hU,hRC⟩:=loop_of_capacity Q pre drain0 drain1 params F L T 0 l n A B [] gB hR0 hL hSteps
  let M:=role false n
  obtain ⟨v,z,hv,hV,hzs,hzo⟩:=linkedTail Q pre X (F n) T L (n+1) l C B M hExt gB (hL n (by omega)) hRC
  have hRun:run R X (cfg T 0 0 0 0 (zeroTape T) (zeroTape T) []) (s+u+v)=z:=by
    let f:=step .search (some (code R)) X
    change iter f (cfg T 0 0 0 0 (zeroTape T) (zeroTape T) []) (s+u+v)=z
    have hI':iter f (cfg T 0 0 0 0 (zeroTape T) (zeroTape T) []) s=
        cfg T (forkAt Q pre false) 1 0 l A B []:=by
      rw [fork0];exact hInit
    have hU':iter f (cfg T (forkAt Q pre false) 1 0 l A B []) u=
        cfg T (tailAt Q pre drain0 M) (n+1) 0 l C B []:=hU
    have hV':iter f (cfg T (tailAt Q pre drain0 M) (n+1) 0 l C B []) v=z:=hV
    rw [iter_add,iter_add,hI',hU',hV']
  have hs':s≤3*T0:=by
    change s≤PCMPolynomialClock.elapsed b d+(15*L+31)+(10*L+31)+L*(40*L+152)+1+(20*L+56)+X.length+3 at hs
    have hB:b≤L:=by have he:b^1≤L:=Nat.pow_le_pow_right (by omega) hd;simpa using he
    omega
  have hu':u≤T0+1:=by
    have he:=loop_budget n d X (by omega) hd
    have hp:b^(2*d+10)≤T0:=Nat.pow_le_pow_right (by omega) (by omega)
    change n*SourceRecursionCyclic.budget L L+1≤b^(2*d+10) at he
    exact (hu.trans (he.trans hp)).trans (by omega)
  have hv':v≤T0:=by
    have hf:=hL n (by omega)
    change (F n).length+1≤L at hf
    change v≤8*L+2*(F n).length+27 at hv
    omega
  have hTotal:5*T0+1≤T:=by
    have hp:T=T0*b^5:=by dsimp [T,T0];rw [←Nat.pow_add]
    have hB:6≤b^5:=(show 6≤2^5 by decide).trans (Nat.pow_le_pow_left hb _)
    have hP:=Nat.mul_le_mul_left T0 hB
    have h0:1≤T0:=Nat.one_le_pow _ _ (by omega)
    rw [hp]
    omega
  have hTime:s+u+v≤T:=by omega
  have hPow:2*d+17+1=2*d+18:=by omega
  have hRes:=PCMParamFinishCore.routine_result R (2*d+17) X (s+u+v) z
    (by rw [hPow];exact hTime) (by rw [hPow];exact hRun) hzs
  exact hRes.trans hzo

/-- Actual ordinary native compiler for literal formed string recursion. -/
theorem recursion_uniform {k:Nat}{arg:Fin k→Ty}(g:Op k arg .str)(h:Op (k+2) (StepCtx arg) .str)
    (t:Base (prepend arg))(hg:UniformOp g)(hh:UniformOp h):UniformOp (actualRec g h t):=by
  obtain ⟨P,Q,d,hd,hswap,hcap⟩:=uniform_capacity g h t hg hh
  let r:=routine (compiled P Q d) (2*d+17)
  let f:=fun w=>left (strip (searchRaw r (externalize w)))
  have hRaw:=PCMWordCompFull.wordComp (searchRaw r) externalize (PCMRunSearchFull.runSearch r) externalize_rep
  have hF:WRep f:=PCMWordCompFull.wordComp left _ PCMLeft.left_rep
    (PCMWordCompFull.wordComp strip _ PCMStrip.strip_rep hRaw)
  refine ⟨f,hF,fun a=>?_⟩
  let n:Nat:=a 0
  let x:=tail a
  have ha:extend n x=a:=extend_tail a
  rw [←ha]
  have hs:=hcap n x
  obtain ⟨hP,hF0,hBound,hStep⟩:=hs
  unfold f
  rw [externalize_exact]
  have ho:=compiled_run P Q d n (encodeEnv x) (recState g h t x) hd hswap hP hF0 hBound hStep
  change searchRaw r (external n x)=mark (recState g h t x n) at ho
  rw [ho]
  simp [strip,unmark_mark,recState,stateWord,left_pair]
  rfl

#print axioms initWindow
#print axioms tailWindow
#print axioms linkedTail
#print axioms compiled_run
#print axioms recursion_uniform
end
end ATG.PaperII.SourceRecursionComplete
