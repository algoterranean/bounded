import PaperIIPCMRawFrameChain
import PaperIIPCMRawFrameExternalFull
import PaperIIPCMDynamicPayloadFields
import PaperIISourceVirtualWhole
set_option maxHeartbeats 600000
namespace ATG.PaperII.PCMRawFrameComplete
open PaperI.Native PCMRawFrameChain PCMRawFrameOrigins
open PCMDecisionFull (code code_legal cfg)
open PCMRawFrameExternal (frame dataCfg dataTape markedFrame_length external_frame_run)
open PCMRawFrameCertHeader (markerTape marker_good certTape cert_good)
open PCMClockSplice (zeroTape zero_good)
open PCMKernelClosure (pairRaw)
open PCMCutoff (iter)

def staticPrefix (r m:Nat):Word:=frame (List.replicate r true)++frame (List.replicate m true)
def suffix:Word:=List.replicate 5 true
def query (r m:Nat)(F a:Word):Word:=staticPrefix r m++frame (mark F)++frame (mark a)++suffix
theorem query_exact (r m:Nat)(F a:Word):
    query r m F a=mark (PCMDynamicPayloadFields.input r m (mark F) (mark a)):=by
  unfold query staticPrefix suffix PCMDynamicPayloadFields.input PCMCanonicalLane.laneInput
  simp [PCMPairFull.pair_raw,PCMPairTransforms.header,ConePack.encode,RawParser.pairEncode,frame,mark,List.append_assoc,List.replicate_succ]

theorem query_length (r m:Nat)(F a:Word):
    (query r m F a).length=2*r+2*m+2*F.length+2*a.length+13:=by
  simp [query,staticPrefix,suffix,frame,mark]
  omega

def segments (r m:Nat):List Code:=
  [code startSpec,code (PCMRawFrameLiteral.spec (staticPrefix r m)),code PCMRawFrameExternal.spec,
   code PCMRawFrameCertHeader.spec,code PCMRawFrameCertCopy.spec,code rewindAB,
   code (PCMRawFrameLiteral.spec suffix),code rewindCD]
def frameTime (r m:Nat)(F a:Word):Nat:=
  1+((staticPrefix r m).length+1)+(4*F.length+8)+(2*a.length+3)+(a.length+1)+(a.length+1)+
    (suffix.length+1)+((query r m F a).length+2)
theorem frameTime_bound (r m:Nat)(F a:Word):
    frameTime r m F a≤4*r+4*m+6*F.length+6*a.length+40:=by
  rw [frameTime,query_length];simp [staticPrefix,frame,suffix];omega

theorem assembled_path (r m:Nat)(F a:Word)(T:Nat)(hT:(query r m F a).length+1≤T):
    Path F (segments r m) (KeyMove.initialCfg a [] T)
      (cdCfg T 0 0 (query r m F a)) (frameTime r m F a):=by
  let p:=staticPrefix r m
  let q:=p++frame (mark F)
  let s:=q++List.replicate (a.length+1) true++[false]
  let v:=s++mark a
  let w:=v++suffix
  have hw:w=query r m F a:=by simp [w,v,s,q,p,query,frame,mark,List.append_assoc]
  have hlen:(query r m F a).length= w.length:=congrArg List.length hw.symm
  have hcap:w.length+1≤T:=by omega
  have hs:s.length=q.length+a.length+2:=by simp [s];omega
  have hq:q.length=p.length+2*F.length+3:=by simp [q,markedFrame_length];omega
  have hv:v.length=s.length+a.length+1:=by simp [v,mark];omega
  have hwp:w.length=v.length+suffix.length:=by simp [w]
  have h1:iter (step .decision (some (code startSpec)) F) (KeyMove.initialCfg a [] T) 1=
      dataCfg T startSpec.q 0 [] (markerTape T) (certTape T a) (markerTape T) (zeroTape T):=start F a T
  have h2:iter (step .decision (some (code (PCMRawFrameLiteral.spec p))) F)
      (dataCfg T 0 0 [] (markerTape T) (certTape T a) (markerTape T) (zeroTape T)) (p.length+1)=
      dataCfg T (PCMRawFrameLiteral.spec p).q 0 p (markerTape T) (certTape T a) (markerTape T) (zeroTape T):=by
    simpa using PCMRawFrameLiteral.full p F [] T _ _ _ _ (marker_good _) (cert_good _ _) (marker_good _) (zero_good _) (by simp;omega)
  have h3:=external_frame_run F p T (markerTape T) (certTape T a) (markerTape T) (zeroTape T)
    (marker_good _) (cert_good _ _) (marker_good _) (zero_good _) (by omega)
  have h4:=PCMRawFrameCertHeader.full F a q T (markerTape T) (zeroTape T) (marker_good _) (zero_good _) (by omega) (by omega)
  have h5:=PCMRawFrameCertCopy.copyAll F a s T (markerTape T) (markerTape T) (zeroTape T)
    (marker_good _) (marker_good _) (zero_good _) (by omega)
  have h6:=abRewind F v T a.length (by omega)
  have h7:=PCMRawFrameLiteral.full suffix F v T (zeroTape T) (zeroTape T) (markerTape T) (zeroTape T)
    (zero_good _) (zero_good _) (marker_good _) (zero_good _) (by omega)
  have h8:=cdRewind F w T (w.length+1)
  have ht:frameTime r m F a=1+((p.length+1)+((4*F.length+8)+((2*a.length+3)+((a.length+1)+((a.length+1)+((suffix.length+1)+(w.length+1+1+0))))))) :=by
    rw [frameTime,←hw];dsimp [p];omega
  rw [ht,←hw]
  unfold segments
  refine Path.cons _ _ _ _ _ _ _ (code_legal _) (by change 0<_ ; first | exact (code_legal _).1 | decide) h1 rfl ?_
  refine Path.cons _ _ _ _ _ _ _ (code_legal _) (by change 0<(code (PCMRawFrameLiteral.spec p)).q;exact (code_legal _).1) h2 rfl ?_
  refine Path.cons _ _ _ _ _ _ _ (code_legal _) (by change 0<_ ; first | exact (code_legal _).1 | decide) h3 rfl ?_
  refine Path.cons _ _ _ _ _ _ _ (code_legal _) (by change 0<_ ; first | exact (code_legal _).1 | decide) h4 rfl ?_
  have h5':iter (step .decision (some (code PCMRawFrameCertCopy.spec)) F)
      {PCMRawFrameCertHeader.hdrCfg T PCMRawFrameCertHeader.spec.q 0 a s (markerTape T) (zeroTape T) with state:=0} (a.length+1)=
      abCfg T PCMRawFrameCertCopy.spec.q a.length v:=by
    simpa [PCMRawFrameCertHeader.hdrCfg,PCMRawFrameCertCopy.copyCfg,PCMRawFrameCertHeader.clear0,
      PCMRawFrameCertCopy.clear_done,abCfg,zeroTape,v,cfg] using h5
  refine Path.cons _ _ _ _ _ _ _ (code_legal _) (by change 0<_ ; first | exact (code_legal _).1 | decide) h5' rfl ?_
  refine Path.cons _ _ _ _ _ _ _ (code_legal _) (by change 0<_ ; first | exact (code_legal _).1 | decide) h6 rfl ?_
  refine Path.cons _ _ _ _ _ _ _ (code_legal _) (by change 0<_ ; first | exact (code_legal _).1 | decide) h7 rfl ?_
  refine Path.cons _ _ _ _ _ _ _ (code_legal _) (by change 0<_ ; first | exact (code_legal _).1 | decide) h8 rfl ?_
  exact Path.nil _

theorem ready_virtual (P:SourceVirtualInput.Search)(r m:Nat)(F a:Word)(T:Nat)(hT:(query r m F a).length+1≤T):
    cdCfg T 0 0 (query r m F a)=
      SourceVirtualInput.lift T (query r m F a) 0 (initial .search (some (PCMSearchTwin.code P)) T):=by
  rw [PCMSearchTwin.initial_cfg]
  simp [cdCfg,SourceVirtualInput.lift_cfg,PCMRawFrameLiteral.dataTape_eq_inputTape (query r m F a) T (by omega),
    marker_eq,PCMSearchBuffer.buffer,zeroTape]

#print axioms query_exact
#print axioms assembled_path
#print axioms ready_virtual
end ATG.PaperII.PCMRawFrameComplete
