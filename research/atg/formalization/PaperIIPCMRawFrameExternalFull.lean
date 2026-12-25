import PaperIIPCMRawFrameExternal
set_option maxHeartbeats 400000
namespace ATG.PaperII.PCMRawFrameExternal
open PaperI.Native PCMDecisionFull
open PCMClockSplice (Good)
open PCMCutoff (iter iter_add)
open Loader (trit)

def frame (w:Word):Word:=List.replicate w.length true++[false]++w
theorem markedFrame_length (F:Word):(frame (mark F)).length=2*F.length+3:=by
  simp [frame,mark];omega

theorem external_frame_run (F out:Word)(T:Nat)(A B D E:List Nat)
    (gA:Good A)(gB:Good B)(gD:Good D)(gE:Good E)
    (hT:out.length+2*F.length+3≤T):
    iter (step .decision (some (code spec)) F) (dataCfg T 0 0 out A B D E) (4*F.length+8)=
      dataCfg T spec.q 0 (out++frame (mark F)) A B D E:=by
  let f:=step .decision (some (code spec)) F
  let p:=out++List.replicate F.length true
  let q:=p++[true]
  let r:=q++[false]
  let s:=r++F
  let u:=s++[true]
  have hp:p.length=out.length+F.length:=by simp [p]
  have hq:q.length=out.length+F.length+1:=by simp [q,hp]
  have hr:r.length=out.length+F.length+2:=by simp [r,hq]
  have hs:s.length=out.length+2*F.length+2:=by simp [s,hr];omega
  have h1:iter f (dataCfg T 0 0 out A B D E) 1=dataCfg T 1 1 out A B D E:=start F out T A B D E gA gB gD gE
  have h2:iter f (dataCfg T 1 1 out A B D E) F.length=dataCfg T 1 (F.length+1) p A B D E:=
    headerPrefix _ _ _ _ _ _ _ _ gA gB gD gE (by omega) (by omega)
  have h3:iter f (dataCfg T 1 (F.length+1) p A B D E) 1=dataCfg T 2 (F.length+1) q A B D E:=
    headerEnd _ _ _ _ _ _ _ gA gB gD gE (by omega)
  have h4:iter f (dataCfg T 2 (F.length+1) q A B D E) 1=dataCfg T 3 (F.length+1) r A B D E:=
    delimiter _ _ _ _ _ _ _ gA gB gD gE (by omega)
  have h5:iter f (dataCfg T 3 (F.length+1) r A B D E) (F.length+2)=dataCfg T 4 1 r A B D E:=
    rewind F r T (F.length+1) 3 A B D E gA gB gD gE (by omega) (Or.inl rfl)
  have h6:iter f (dataCfg T 4 1 r A B D E) F.length=dataCfg T 4 (F.length+1) s A B D E:=by
    simpa [s] using copyPrefix F r T F.length A B D E gA gB gD gE (by omega) (by omega)
  have h7:iter f (dataCfg T 4 (F.length+1) s A B D E) 1=dataCfg T 5 (F.length+1) u A B D E:=
    copyEnd _ _ _ _ _ _ _ gA gB gD gE (by omega)
  have h8:iter f (dataCfg T 5 (F.length+1) u A B D E) (F.length+2)=dataCfg T 6 0 u A B D E:=
    rewind F u T (F.length+1) 5 A B D E gA gB gD gE (by omega) (Or.inr rfl)
  have hU:u=out++frame (mark F):=by
    simp [u,s,r,q,p,frame,mark,List.replicate_succ',List.append_assoc]
  change iter f _ _=_
  rw [show 4*F.length+8=1+(F.length+(1+(1+((F.length+2)+(F.length+(1+(F.length+2))))))) by omega]
  rw [iter_add,h1,iter_add,h2,iter_add,h3,iter_add,h4,iter_add,h5,iter_add,h6,iter_add,h7,h8,hU]
  try rfl

#print axioms external_frame_run
end ATG.PaperII.PCMRawFrameExternal
