import PaperIIPCMParamFinishBase
import PaperIIPCMParamTail
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false
namespace ATG.PaperII.PCMParamTailContract
open PaperI.Native PCMKernelClosure PCMClocked PCMSearchTwin
open PCMParamFinishCore
open PCMClockSplice (Good)
open PCMSearchPhase (cfg2 run)
open PCMNativePhaseList (Phase offset width)
open PCMTablesCyclicLink (full fork tailStart)
open PCMTablesLoopFull (body grow spec)
open SourceVirtualReady (Ready)

theorem tailOK (P:Spec) (M:Bool) (pre:List Phase) (d:Nat) (hd:2≤d) :
    TailOK P M pre (PCMParamTail.phases M) d :=by
  intro x u X b L T l A B prior ready gB
  let before:=pre++body P M++[fork]++grow M++[fork]
  let tail:=PCMParamTail.phases M
  have hX:X=PCMParamPrefix.leftPrefix x++u:=PCMParamPrefix.pair_raw x u
  have hb:2≤b:=by dsimp[b];omega
  have hB:2*x.length+3≤b:=by rw [show b=X.length+2 by rfl,hX];simp [PCMParamPrefix.leftPrefix];omega
  have hL:b≤L:=by
    have he:b^1≤L:=Nat.pow_le_pow_right (by omega : 0<b) (by omega)
    simpa using he
  have hCap:x.length<A.length:=by
    have hr:=ready.work0.room
    unfold PCMVirtualSector.stop PCMVirtualSector.flag at hr
    omega
  obtain ⟨t,C,ht,gC,hr⟩:=PCMParamTail.tailSegment before M x u T l A B prior ready.work0.good gB hCap
  have hFull:before++tail=full pre (body P M) (grow M) tail:=by simp [before,full,List.append_assoc]
  have hOff:offset before=tailStart pre (body P M) (grow M):=rfl
  rw [←hX,hOff,hFull] at hr
  rw [←hX] at ht
  have hT:2*X.length+8≤b^(2*d+16):=by
    have h:b^3≤b^(2*d+16):=Nat.pow_le_pow_right (by omega) (by omega)
    have h2:4≤b^2:=Nat.pow_le_pow_left hb 2
    have h3:=Nat.mul_le_mul_right b h2
    rw [←pow_succ] at h3
    dsimp[b] at *
    omega
  exact ⟨t,ht.trans hT,X.length+1,0,l,C,B,hr⟩

#print axioms tailOK
end ATG.PaperII.PCMParamTailContract
