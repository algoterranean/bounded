import PaperIIPCMListCountNative
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false
namespace ATG.PaperII.PCMListCountFull
open PaperI.Native PCMKernelClosure PCMListCountNative
open PCMListScan (scan cfgMode scan_run)
open PCMListCountRun (count accept_count count_bound)
open PCMClockSplice (zeroTape zero_good read_good)
open PCMCutoff (iter iter_add)
open PCMSearchTwin
open PCMRight (tape)

def listLength (w : Word) : Word := List.replicate ((ConePack.decode w).getD []).length true

theorem count_rep : WRep listLength := by
  apply PCMTotalSerial.to_WRep
  refine ⟨spec,3,by decide,?_⟩
  intro F T hT
  have hh:(F.length+2)^3≥F.length+2:=by rw [pow_succ,pow_two];nlinarith
  have hLen:F.length+1<T:=by omega
  have htBound:5*F.length+7≤(F.length+2)^3:=by rw [pow_succ,pow_two];nlinarith
  have hStart:PCMListNative.run F (PCMDecisionTwin.cfg T 0 0 0 0 (zeroTape T) (zeroTape T)) 1=PCMListNative.H T 1 0 0:=by
    exact PCMListNative.start F T
  by_cases ha:scan F true 0 0=true
  · let m:=count F true 0 0
    have hm:m≤F.length:=by simpa [m] using count_bound F true 0 0
    obtain ⟨t,ht,hr⟩:=accept_count [] F true T 0 0 (by simp;omega) (by simp;omega) (by decide) ha
    have hp:drun F T (1+t)=PCMDecisionTwin.cfg T 5 (F.length+1) 0 0 (tape T (m+1)) (tape T m):=by
      unfold drun
      rw [PCMListNative.run_add,hStart]
      simpa [cfgMode,m,PCMListNative.q] using hr
    obtain ⟨j,hj,hJ⟩:=earliest F T (1+t) (by rw [hp];change 5≤5;decide)
    rw [hp] at hJ
    change srun F T j=cfg T 5 (F.length+1) 0 0 (tape T (m+1)) (tape T m) [] at hJ
    have hFinal:srun F T (j+(m+2))=cfg T 8 (F.length+1) 0 (m+1) (tape T (m+1)) (tape T m)
      (mark (List.replicate m true)):=by
      unfold srun
      rw [run_add]
      change run F (srun F T j) (m+2)=_
      rw [hJ,emit_count F T m (by omega)]
    have he:m=((ConePack.decode F).getD []).length:=PCMListCountSemantics.count_valid F ha
    refine ⟨j+(m+2),by simp at ht;omega,?_,?_⟩
    · change (srun F T _).state=8
      rw [hFinal];rfl
    · change (srun F T _).output=mark (listLength F)
      rw [hFinal]
      simp [cfg,listLength,he]
  · have haf:scan F true 0 0=false:=Bool.eq_false_iff.mpr ha
    obtain ⟨t,ht,i,j,A,B,hr⟩:=scan_run [] F true T 0 0 (by simp;omega) (by simp;omega) (by decide)
    have hp:drun F T (1+t)=PCMDecisionTwin.cfg T 6 (F.length+1) i j A B:=by
      unfold drun
      rw [PCMListNative.run_add,hStart]
      simpa [cfgMode,haf,PCMListNative.q] using hr
    obtain ⟨u,hu,hU⟩:=earliest F T (1+t) (by rw [hp];change 5≤6;decide)
    rw [hp] at hU
    change srun F T u=cfg T 6 (F.length+1) i j A B [] at hU
    obtain ⟨s,x,k,l,X,Y,hs,hX,hY⟩:=PCMTwinEmbed.shape PCMListNative.spec F T 0 0 0 0 (zeroTape T) (zeroTape T)
      (1+t) (zero_good T) (zero_good T)
    change drun F T (1+t)=_ at hs
    rw [hp] at hs
    have hAB:A=X∧B=Y:=by
      have he:=congrArg Config.workCells hs
      simpa [PCMDecisionTwin.cfg] using he
    have hA:PCMClockSplice.Good A:=by rw [hAB.1];exact hX
    have hB:PCMClockSplice.Good B:=by rw [hAB.2];exact hY
    have hFinal:srun F T (u+1)=cfg T 8 (F.length+1) i j A B (mark []):=by
      unfold srun
      rw [run_add]
      change run F (srun F T u) 1=_
      rw [hU,emit_reject F T (F.length+1) i j A B (by omega) (read_good _ _ hA) (read_good _ _ hB)]
    have hnone:ConePack.decode F=none:=by
      have h:=PCMListSemantics.scan_decode F
      rw [haf] at h
      cases he:ConePack.decode F with
      | none=>rfl
      | some ls=>rw [he] at h;contradiction
    refine ⟨u+1,by simp at ht;omega,?_,?_⟩
    · change (srun F T _).state=8
      rw [hFinal];rfl
    · change (srun F T _).output=mark (listLength F)
      rw [hFinal]
      simp [cfg,listLength,hnone,mark]

#print axioms count_rep
end ATG.PaperII.PCMListCountFull
