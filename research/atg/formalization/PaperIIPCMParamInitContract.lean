import PaperIIPCMParamFinishBase
import PaperIIPCMParamInit
set_option maxHeartbeats 500000
set_option linter.unusedSimpArgs false
namespace ATG.PaperII.PCMParamInitContract
open PaperI.Native PCMKernelClosure PCMSearchTwin
open PCMParamFinishCore
open PCMSearchPhase (cfg2 run)
open PCMClockSplice (zeroTape tape_good)
open PCMNativePhaseList (Phase offset)
open PCMTablesLoopFull (body grow)
open PCMTablesCyclicLink (full fork)

theorem prefix_exact (x : Word) : PCMParamPrefix.leftPrefix x=V x:=by
  simpa [V] using (PCMParamPrefix.pair_raw x []).symm

theorem init_factor (b d:Nat) (hb:2≤b):2*b^(2*d+13)≤b^(2*d+16):=by
  have h:2≤b^3:=(show 2≤2^3 by decide).trans (Nat.pow_le_pow_left hb 3)
  have hp:b^(2*d+16)=b^(2*d+13)*b^3:=by
    rw [←Nat.pow_add]
  rw [hp,Nat.mul_comm 2]
  exact Nat.mul_le_mul_left _ h

theorem initOK (P:Spec) (d:Nat) (hd:2≤d) (tail:List Phase) :
    InitOK P (PCMTwoClockWrapper.swap d) (PCMParamInit.phases d) tail d :=by
  intro x u X b L T
  let M:=PCMTwoClockWrapper.swap d
  let pre:=PCMParamInit.phases d
  let post:=body P M++[fork]++grow M++[fork]++tail
  have hb:2≤b:=by dsimp[b];omega
  have hX:X=PCMParamPrefix.leftPrefix x++u:=PCMParamPrefix.pair_raw x u
  have hB:2*x.length+3≤b:=by rw [show b=X.length+2 by rfl,hX];simp [PCMParamPrefix.leftPrefix];omega
  have hL:2*x.length+4≤L:=by
    have he:b^2≤L:=Nat.pow_le_pow_right (by omega) hd
    rw [pow_two] at he
    have hm:=Nat.mul_le_mul_right b hb
    omega
  let T0:=b^(2*d+13)
  obtain ⟨hcap,hinit⟩:=PCMFullClockWrapper.wrapper_bound b d hb
  change PCMFiveSector.offset 0 L 5≤T0 at hcap
  change PCMPolynomialClock.elapsed b d+(15*L+31)+(10*L+31)+L*(40*L+152)+1≤T0 at hinit
  have hCap:PCMFiveSector.offset 0 L 5≤T:=hcap.trans (Nat.pow_le_pow_right (by omega) (by omega))
  obtain ⟨t,l,A,ht,hRun,hReady⟩:=PCMParamInit.initSegment post d x u T
    (by rw [←hX];exact hL) (by rw [←hX];exact hCap)
  have hFull:pre++post=full pre (body P M) (grow M) tail:=by
    simp [pre,post,full,List.append_assoc]
  have h0:20*L+56≤T0:=by
    omega
  have hBig:2*T0≤b^(2*d+16):=init_factor b d hb
  rw [←hX,prefix_exact] at hRun
  rw [←hX] at ht hReady
  rw [prefix_exact] at hReady
  have hTime:t≤b^(2*d+16):=by change t≤PCMPolynomialClock.elapsed b d+(15*L+31)+(10*L+31)+L*(40*L+152)+1+(20*L+56) at ht;omega
  refine ⟨t,hTime,l,A,PCMRight.tape T L,?_,hReady,tape_good _ _⟩
  rw [show PCMParamInit.phases d++post=full pre (body P M) (grow M) tail from hFull,PCMSearchTwin.initial_cfg] at hRun
  have hZero:cfg2 M T 0 0 0 0 (zeroTape T) (zeroTape T) []=cfg T 0 0 0 0 (zeroTape T) (zeroTape T) []:=by cases M <;> rfl
  change run (PCMNativePhaseList.spec (full pre (body P M) (grow M) tail)) X
    (cfg2 M T 0 0 0 0 (zeroTape T) (zeroTape T) []) t=_
  rw [hZero]
  exact hRun

#print axioms prefix_exact
#print axioms init_factor
#print axioms initOK
end ATG.PaperII.PCMParamInitContract
