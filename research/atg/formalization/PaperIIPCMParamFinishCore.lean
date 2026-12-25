import PaperIIPCMParamFinishBase
import PaperIIPCMTablesNativeFull
set_option maxHeartbeats 1000000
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

theorem clock_sum (b d t v w:Nat) (hb:2≤b)
    (ht:t≤b^(2*d+16)) (hv:v≤b^(2*d+12)) (hw:w≤b^(2*d+16)) :
    t+v+w≤b^(2*d+19):=by
  have hv':v≤b^(2*d+16):=hv.trans (Nat.pow_le_pow_right (by omega) (by omega))
  have he:3*b^(2*d+16)≤b^(2*d+19):=by
    calc
      3*b^(2*d+16)=b^(2*d+16)*3:=Nat.mul_comm _ _
      _≤b^(2*d+16)*b^3:=Nat.mul_le_mul_left _ ((show 3≤2^3 by decide).trans (Nat.pow_le_pow_left hb _))
      _=b^(2*d+19):=by rw [←Nat.pow_add]
  omega

theorem compile_valid (f : Word→Word) (P:Spec) (a:Nat) (ha:0<a)
    (hP:∀ F T,(F.length+2)^a≤T→∃t≤(F.length+2)^a,(baseRun P F T t).state=P.q ∧
      (baseRun P F T t).output=f F)
    (M:Bool) (pre tail:List Phase)
    (hi:InitOK P M pre tail (a+1)) (htail:TailOK P M pre tail (a+1))
    (x u:Word) :
    searchValue (routine (spec P M pre tail) (2*(a+1)+18)) (mark (pairRaw x u))=
      mark (paramTable f (pairRaw x u)) :=by
  let X:=pairRaw x u
  let b:=X.length+2
  let d:=a+1
  let L:=b^d
  let T:=b^(2*d+19)
  let R:=spec P M pre tail
  let s:=full pre (body P M) (grow M) tail
  have hb:2≤b:=by dsimp[b];omega
  have hXL:X.length+1≤L:=by
    have h:b≤L:=by
      have he:b^1≤L:=Nat.pow_le_pow_right (by omega : 0<b) (by dsimp[d];omega)
      simpa using he
    dsimp [b] at h;omega
  have hXN:(V x).length+u.length=X.length:=(pair_length x u).symm
  obtain ⟨t,ht,l,A,B,hInit,ready,gB⟩:=hi x u
  change t≤b^(2*d+16) at ht
  change run (PCMNativePhaseList.spec s) X (cfg2 M T 0 0 0 0 (zeroTape T) (zeroTape T) []) t=
    cfg2 M T (offset pre) ((V x).length+1) 0 l A B [] at hInit
  have ho:offset pre≤branch pre (body P M):=by unfold branch;rw [PCMNativePhaseList.offset_append];omega
  have ho2:offset pre≤again pre (body P M) (grow M):=ho.trans (Nat.le_of_lt (PCMTablesCyclicLink.branch_again pre (body P M) (grow M)))
  have hStart:=transfer_endpoint pre (body P M) (grow M) tail M X T 0 0 0 0 t
    (offset pre) ((V x).length+1) 0 l (zeroTape T) (zeroTape T) A B [] []
    (zero_good _) (zero_good _) (Or.inr ho) (Or.inr ho2) hInit
  have source:∀ i≤u.length,∃ n≤L,(srun P (V x++unary i) L n).state=P.q ∧
      (srun P (V x++unary i) L n).output=f (V x++unary i):=by
    intro i hI
    have hlen:(V x++unary i).length+2≤b:=by simp [unary];dsimp [b];omega
    have hpow:((V x++unary i).length+2)^a≤L:=
      (Nat.pow_le_pow_left hlen a).trans (Nat.pow_le_pow_right (by omega) (by dsimp [d];omega))
    obtain ⟨n,hn,hs,hy⟩:=hP (V x++unary i) L hpow
    have he:baseRun P (V x++unary i) L n=srun P (V x++unary i) L n:=by
      rw [PCMTotalSerial.base_eq];unfold srun;rw [PCMTotalSerial.iter_eq]
    rw [he] at hs hy
    exact ⟨n,hn.trans hpow,hs,hy⟩
  obtain ⟨v,C,hv,hLoop,hReady⟩:=PCMParamLoop.loop P M pre tail X (V x) u.length hXN T L l A B [] f hXL gB ready source
  let prior:=outputAt (fun w=>f (V x++w)) [] (u.length+1)
  obtain ⟨w,hw,h,k,m,D,E,hTail⟩:=htail x u l C B prior hReady gB
  change w≤b^(2*d+16) at hw
  change run (PCMNativePhaseList.spec s) X
    (cfg2 M T (tailStart pre (body P M) (grow M)) (X.length+1) 0 l C B prior) w=
      cfg2 M T (width s) h k m D E (mark (prior++List.replicate (u.length+2) true)) at hTail
  have hOff:again pre (body P M) (grow M)+1=tailStart pre (body P M) (grow M):=
    (PCMTablesCyclicLink.tail_eq _ _ _).symm
  have hOff':branch pre (body P M)+1≤tailStart pre (body P M) (grow M):=by
    have he:=PCMTablesCyclicLink.branch_again pre (body P M) (grow M)
    omega
  have hEnd:=transfer_endpoint pre (body P M) (grow M) tail M X T (tailStart pre (body P M) (grow M))
    (X.length+1) 0 l w (width s) h k m C B D E prior (mark (prior++List.replicate (u.length+2) true))
    hReady.work0.good gB (Or.inl hOff') (Or.inl (by omega)) hTail
  let z:=cfg2 M T (width s) h k m D E (mark (paramTable f X))
  have hOutput:prior++List.replicate (u.length+2) true=paramTable f X:=table_frames f x u
  rw [hOutput] at hEnd
  have hZero:cfg2 M T 0 0 0 0 (zeroTape T) (zeroTape T) []=cfg T 0 0 0 0 (zeroTape T) (zeroTape T) []:=by cases M <;> rfl
  rw [hZero] at hStart
  have hRun:run R X (cfg T 0 0 0 0 (zeroTape T) (zeroTape T) []) (t+v+w)=z:=by
    let G:=step .search (some (code R)) X
    change iter G _ t=_ at hStart
    change iter G _ v=_ at hLoop
    change iter G _ w=_ at hEnd
    change iter G _ (t+v+w)=_
    rw [iter_add,iter_add,hStart,hLoop,hEnd]
  have hLoopBound:v≤b^(2*d+12):=by
    have hB:=PCMTablesNativeFull.batch_bound b d hb
    exact hv.trans ((Nat.mul_le_mul_right (40*L*L+250*L+180) (show u.length+1≤b by dsimp [b];omega)).trans hB)
  have hTime:t+v+w≤T:=clock_sum b d t v w hb ht hLoopBound hw
  have he:2*(a+1)+18+1=2*d+19:=rfl
  have hAns:=routine_result R (2*(a+1)+18) X (t+v+w) z
    (by rw [he];exact hTime) (by rw [he];exact hRun)
    (by change z.state=width s; exact PCMRunSearchFull.cfg2_search_state _ _ _ _ _ _ _ _ _)
  exact hAns.trans (PCMRunSearchFull.cfg2_search_output _ _ _ _ _ _ _ _ _)

#print axioms compile_valid
end ATG.PaperII.PCMParamFinishCore
