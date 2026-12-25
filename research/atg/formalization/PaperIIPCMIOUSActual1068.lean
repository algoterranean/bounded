import PaperIIPCMIOUSMask1068
import PaperIIPCMIOUSZero1068
set_option maxHeartbeats 700000
namespace ATG.PaperII.PCMIOUSActual1068
open PaperI.Native PCMClosure PCMClockedChecker PCMClocked PCMEnum PCMKernelClosure
open PCMIOUSMask1068 PCMIOUSZero1068

/-- IO-US implies concrete PCM on the exact enumerated native H family.
The mask preserves genuine verifier truth rather than all malformed output
strings; the constant-zero partial program is an actual accepted native
one-step run. No FP/P compilation premises remain. -/
theorem actual_ious_implies_pcm (io:IOUS V FP H):PCM V FP PS H PC:=by
  intro g hg S hs hi
  obtain ⟨i,hgi⟩:=hg
  obtain ⟨s,hS⟩:=hs
  let masked:=fun m=>mark (maskRaw s (routineAt i) (List.replicate m true))
  have hFP:FP masked:=mask_FP s (routineAt i)
  have hMask:∀ m a,V (masked m) a=true ↔ S m ∧ V (g m) a=true:=by
    intro m a
    change V (mark (maskRaw s (routineAt i) (List.replicate m true))) a=true ↔ _
    rw [masked_H,hS m,hgi m]
  by_cases inf:InfiniteOn (fun m=>S m ∧ ∃ w,V (g m) w=true)
  · have hm:InfiniteOn (fun m=>∃ w,V (masked m) w=true):=by
      intro n
      obtain ⟨m,hn,hm,w,hw⟩:=inf n
      exact ⟨m,hn,w,(hMask m w).mpr ⟨hm,hw⟩⟩
    obtain ⟨j,hj⟩:=io masked hFP hm
    refine Or.inl ⟨j,?_⟩
    intro n
    obtain ⟨m,hn,hw⟩:=hj n
    exact ⟨m,hn,(hMask _ _).mp hw⟩
  · unfold InfiniteOn at inf
    obtain ⟨n,hn⟩:=Classical.not_forall.mp inf
    refine Or.inr ⟨fun m=>S m ∧ n<m,fun _=>some 0,
      PCMKernelClosure.tailP PCMNativeComplete.nativeKernels S n ⟨s,hS⟩,?_,fun _ hm=>hm.1,zero_PC,?_⟩
    · intro k
      obtain ⟨m,hm,hsm⟩:=hi (max k n)
      exact ⟨m,by omega,hsm,by omega⟩
    · intro j hj
      obtain ⟨m,hsm,hvm⟩:=hj
      exact False.elim (hn ⟨m,hsm.2,hsm.1,H j m,hvm⟩)

#print axioms actual_ious_implies_pcm
end ATG.PaperII.PCMIOUSActual1068
