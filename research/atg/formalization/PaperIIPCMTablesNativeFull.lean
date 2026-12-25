import PaperIIPCMTablesTailFull
import PaperIIPCMWordCompFull
/-! Unrestricted literal ordinary polynomial-time table kernel: one
fixed native cyclic machine, one ordinary physical horizon, genuine
empty unary initialization, real source evaluation at every unary
index, actual native list framing and final markers. -/
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
namespace ATG.PaperII.PCMTablesNativeFull
open PaperI.Native PCMKernelClosure PCMClocked
open PCMSearchTwin (cfg code)
open PCMClockSplice (zeroTape zero_good tape_good)
open PCMSearchPhase (cfg2 run)
open PCMNativePhaseList (offset width)
open PCMTablesCyclicLink (full branch again fork tailStart)
open PCMTablesCyclicTransfer (transfer_endpoint)
open PCMTablesLoopFull (body grow)
open PCMTablesCycleCount (outputAt)
open PCMTablesUnaryGrow (unary)
open PCMNormalizeSearch (TotalRaw baseRun)
open PCMCutoff (iter iter_add)

theorem batch_bound (b d:Nat) (hb:2≤b) :
    let L:=b^d
    b*(40*L*L+250*L+180)≤b^(2*d+12) := by
  intro L
  have hp:1≤L:=Nat.one_le_pow _ _ (by omega)
  have h1:L≤L*L:=by simpa using Nat.mul_le_mul_right L hp
  have h2:1≤L*L:=hp.trans h1
  have h3:470≤b^11:=(show 470≤2^11 by decide).trans (Nat.pow_le_pow_left hb _)
  have hm:=Nat.mul_le_mul_right (L*L) h3
  have he:b^(2*d+11)=b^11*(L*L):=by dsimp [L];rw [Nat.pow_add,Nat.mul_comm (b^(2*d)),show 2*d=d+d by omega,Nat.pow_add]
  have hh:40*L*L+250*L+180≤b^(2*d+11):=by rw [he,Nat.mul_assoc 40 L L];omega
  calc
    _≤b*b^(2*d+11):=Nat.mul_le_mul_left b hh
    _=b^(2*d+12):=by
      calc
        _=b^(2*d+11)*b:=Nat.mul_comm _ _
        _=b^((2*d+11)+1):=(Nat.pow_succ _ _).symm
        _=b^(2*d+12):=by congr 1

theorem totalTable (f:Word→Word) (hf:TotalRaw f) : TotalRaw (fun X=>mark (tabulate f X)) := by
  obtain ⟨P,a,ha,hP⟩:=hf
  let d:=a+1
  let M:=PCMTwoClockWrapper.swap d
  let pre:=PCMTablesInit.phases d
  let tail:=PCMTablesTailFull.phases M
  let R:=PCMTablesLoopFull.spec P M pre tail
  refine ⟨R,2*d+16,by omega,?_⟩
  intro X T hT
  let b:=X.length+2
  let L:=b^d
  let timer:=PCMRight.tape T L
  have hb:2≤b:=by dsimp [b];omega
  have hL:b≤L:=by
    have h:=Nat.pow_le_pow_right (by omega:0<b) (by dsimp [d];omega:1≤d)
    simpa using h
  have h2:2≤L:=hb.trans hL
  have hCap:X.length+1≤L:=by dsimp [b] at hL;omega
  let T0:=b^(2*d+13)
  obtain ⟨hcap,hinit⟩:=PCMFullClockWrapper.wrapper_bound b d hb
  change PCMFiveSector.offset 0 L 5≤T0 at hcap
  change PCMPolynomialClock.elapsed b d+(15*L+31)+(10*L+31)+L*(40*L+152)+1≤T0 at hinit
  have hBig:8*T0≤b^(2*d+16):=by
    rw [show 2*d+16=(2*d+13)+3 by omega,Nat.pow_add,Nat.mul_comm 8]
    exact Nat.mul_le_mul_left _ ((show 8≤2^3 by decide).trans (Nat.pow_le_pow_left hb 3))
  change b^(2*d+16)≤T at hT
  have hcapT:PCMFiveSector.offset 0 L 5≤T:=by omega
  let post:=fork::(grow M++[fork]++tail)
  let bodyList:=body P M
  let linear:=full pre bodyList (grow M) tail
  obtain ⟨t,l,A,ht,hRun,ready⟩:=PCMTablesInit.initSegment (bodyList++post) d X T h2 hcapT
  have hFull:PCMTablesInit.phases d++(bodyList++post)=linear:=by
    simp [linear,full,pre,post,List.append_assoc]
  rw [hFull,PCMSearchTwin.initial_cfg] at hRun
  have hI:cfg2 M T 0 0 0 0 (zeroTape T) (zeroTape T) []=
      cfg T 0 0 0 0 (zeroTape T) (zeroTape T) []:=by cases hm:M <;> rfl
  have hRun':run (PCMNativePhaseList.spec (full pre bodyList (grow M) tail)) X
      (cfg2 M T 0 0 0 0 (zeroTape T) (zeroTape T) []) t=
      cfg2 M T (offset pre) 1 0 l A timer []:=by
    rw [hI]
    exact hRun
  have hOff:offset pre≤branch pre bodyList:=by unfold branch;rw [PCMNativePhaseList.offset_append];omega
  have hOff':offset pre≤again pre bodyList (grow M):=hOff.trans (Nat.le_of_lt (PCMTablesCyclicLink.branch_again pre bodyList (grow M)))
  have hStart:=transfer_endpoint pre bodyList (grow M) tail M X T 0 0 0 0 t (offset pre) 1 0 l
    (zeroTape T) (zeroTape T) A timer [] [] (zero_good _) (zero_good _) (Or.inr hOff) (Or.inr hOff') hRun'
  rw [hI] at hStart
  have source:∀ i≤X.length,∃ n≤L,(PCMSearchBuffer.srun P (unary i) L n).state=P.q∧
      (PCMSearchBuffer.srun P (unary i) L n).output=f (unary i):=by
    intro i hi
    have hpow:((unary i).length+2)^a≤L:=by
      have h1:i+2≤b:=by dsimp [b];omega
      have h2':b^a≤L:=Nat.pow_le_pow_right (by omega) (by dsimp [d];omega)
      simpa [unary] using (Nat.pow_le_pow_left h1 a).trans h2'
    obtain ⟨n,hn,hs,ho⟩:=hP (unary i) L hpow
    have he:baseRun P (unary i) L n=PCMSearchBuffer.srun P (unary i) L n:=by
      rw [PCMTotalSerial.base_eq];unfold PCMSearchBuffer.srun;rw [PCMTotalSerial.iter_eq]
    rw [he] at hs ho
    exact ⟨n,hn.trans hpow,hs,ho⟩
  obtain ⟨u,C,hu,hLoop,hr⟩:=PCMTablesLoopFull.loop P M pre tail X T L l A timer [] f hCap (tape_good _ _) ready source
  let before:=pre++bodyList++[fork]++grow M++[fork]
  obtain ⟨v,hv,hTail⟩:=PCMTablesTailFull.tailSegment before M X T 0 l C timer (outputAt f [] (X.length+1))
    hr.work0.good (tape_good _ _)
  have hFull':before++PCMTablesTailFull.phases M=full pre bodyList (grow M) tail:=by
    simp [before,full,tail,List.append_assoc]
  have hBefore:offset before=tailStart pre bodyList (grow M):=rfl
  rw [hFull',hBefore] at hTail
  have hag:again pre bodyList (grow M)+1=tailStart pre bodyList (grow M):=(PCMTablesCyclicLink.tail_eq _ _ _).symm
  have hb':branch pre bodyList+1≤tailStart pre bodyList (grow M):=by
    have h:=PCMTablesCyclicLink.branch_again pre bodyList (grow M)
    omega
  have hTail':=transfer_endpoint pre bodyList (grow M) tail M X T (tailStart pre bodyList (grow M))
      (X.length+1) 0 l v (width (full pre bodyList (grow M) tail)) (X.length+1) 0 l C timer C timer
      (outputAt f [] (X.length+1)) (mark (outputAt f [] (X.length+1)++List.replicate (X.length+2) true))
      hr.work0.good (tape_good _ _) (Or.inl hb') (Or.inl (by omega)) hTail
  have hOut:outputAt f [] (X.length+1)++List.replicate (X.length+2) true=tabulate f X:=by
    rw [PCMTablesEncoding.tabulate_frames]
    simp [outputAt]
  rw [hOut] at hTail'
  have hLoopBound:(X.length+1)*(40*L*L+250*L+180)≤T0:=by
    have h0:=Nat.mul_le_mul_right (40*L*L+250*L+180) (show X.length+1≤b by dsimp [b];omega)
    have h1:=batch_bound b d hb
    exact h0.trans (h1.trans (Nat.pow_le_pow_right (by omega) (by omega)))
  have hTime:t+u+v≤b^(2*d+16):=by
    change t≤PCMPolynomialClock.elapsed b d+(15*L+31)+(10*L+31)+L*(40*L+152)+1+(20*L+56)+1 at ht
    have hExtra:20*L+57≤T0:=by omega
    have hTailBound:2*X.length+6≤T0:=by omega
    omega
  let G:=step .search (some (code R)) X
  let c0:=cfg T 0 0 0 0 (zeroTape T) (zeroTape T) []
  let z:=cfg2 M T (width (full pre bodyList (grow M) tail)) (X.length+1) 0 l C timer (mark (tabulate f X))
  have hStart':iter G c0 t=cfg2 M T (offset pre) 1 0 l A timer []:=hStart
  have hLoop':iter G (cfg2 M T (offset pre) 1 0 l A timer []) u=
    cfg2 M T (tailStart pre bodyList (grow M)) (X.length+1) 0 l C timer (outputAt f [] (X.length+1)):=hLoop
  have hTail'':iter G (cfg2 M T (tailStart pre bodyList (grow M)) (X.length+1) 0 l C timer (outputAt f [] (X.length+1))) v=z:=hTail'
  have hRunFinal:iter G c0 (t+u+v)=z:=by rw [iter_add,iter_add,hStart',hLoop',hTail'']
  have hEq:baseRun R X T (t+u+v)=z:=by
    rw [PCMTotalSerial.base_eq,←PCMTotalSerial.iter_eq]
    rw [PCMSearchTwin.initial_cfg]
    exact hRunFinal
  refine ⟨t+u+v,hTime,?_,?_⟩
  · rw [hEq]
    change z.state=width (full pre bodyList (grow M) tail)
    exact PCMRunSearchFull.cfg2_search_state _ _ _ _ _ _ _ _ _
  · rw [hEq]
    change z.output=mark (tabulate f X)
    exact PCMRunSearchFull.cfg2_search_output _ _ _ _ _ _ _ _ _

theorem table (f:Word→Word) (hf:WRep f) : WRep (tabulate f):=
  PCMTotalSerial.to_WRep _ (totalTable f (PCMPairTransforms.field_total f hf))
#print axioms batch_bound
#print axioms totalTable
#print axioms table
end ATG.PaperII.PCMTablesNativeFull
