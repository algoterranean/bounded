import PaperIIPCMRawFrameCertCopy
set_option maxHeartbeats 400000
namespace ATG.PaperII.PCMRawFrameCertHeader
open PaperI.Native PCMDecisionFull
open PCMClockSplice (Good read_good)
open KeyMove (tab tab_get)
open Comparator (symbol symbol_lt)
open Loader (trit)
open PCMCutoff (iter iter_add)
open PCMRawFrameExternal (dataTape data_good data_append)
open PCMRawFrameCertCopy (clearTape clear_good clearAt)

def markerTape (T:Nat):List Nat:=tab T (fun i=>if i=0 then 1 else 0)
theorem marker_good (T:Nat):Good (markerTape T):=by
  intro a ha
  obtain ⟨i,_,rfl⟩:=List.mem_map.mp ha
  split <;> decide
def certTape (T:Nat)(cert:Word):List Nat:=tab T (symbol cert)
theorem cert_good (T:Nat)(cert:Word):Good (certTape T cert):=by
  intro a ha
  obtain ⟨i,_,rfl⟩:=List.mem_map.mp ha
  exact symbol_lt _ _
theorem clear0 (T:Nat)(cert:Word):clearTape T cert 0=certTape T cert:=by
  unfold clearTape certTape
  apply congrArg (tab T)
  funext j
  simp [clearAt]

def spec : Spec where
  q:=3
  action:=fun s _ a b c d e=>
    if s=0 then ⟨if b=0 then 1 else 0,1,a,if b=0 then 1 else 2,b,if b=0 then 1 else 2,2,2,d,2,e,1⟩
    else if s=1 then ⟨2,1,a,1,b,1,1,2,d,2,e,1⟩
    else ⟨if a=1 then 3 else 2,1,a,if a=1 then 1 else 0,b,if a=1 then 1 else 0,c,1,d,1,e,1⟩
  pos:=by decide
  legal:=by
    intro s u a b c d e hs hu ha hb hc hd he
    by_cases h0:s=0 <;> by_cases h1:s=1 <;> by_cases hz:b=0 <;> by_cases hm:a=1 <;> simp [h0,h1,hz,hm,ha,hb,hc,hd,he]

def hdrCfg (T s i:Nat)(cert out:Word)(D E:List Nat):Config:=
  cfg s 0 i i (out.length+1) (out.length+1) 0 (markerTape T) (certTape T cert) (dataTape T out) D E

theorem countBit (F cert out:Word)(T i:Nat)(D E:List Nat)(gD:Good D)(gE:Good E)
    (hi:i<cert.length)(hC:i≤T)(hT:out.length+1≤T):
    step .decision (some (code spec)) F (hdrCfg T 0 i cert out D E)=hdrCfg T 0 (i+1) cert (out++[true]) D E:=by
  have hv:(certTape T cert).getD i 0≠0:=by
    rw [certTape,tab_get _ _ _ hC]
    exact KeyMove.symbol_some cert i hi
  unfold hdrCfg
  rw [step_live _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by decide) (read_good _ _ (marker_good _)) (read_good _ _ (cert_good _ _))
    (read_good _ _ (data_good _ _)) (read_good _ _ gD) (read_good _ _ gE)]
  simp only [List.getD_eq_getElem?_getD] at hv
  simp [spec,hv,moveInput,moveHead]
  have hW:=data_append T out true hT
  change (dataTape T out).set (out.length+1) 2=_ at hW
  rw [hW]
  try rfl
theorem countPrefix (F cert out:Word)(T i:Nat)(D E:List Nat)(gD:Good D)(gE:Good E)
    (hi:i≤cert.length)(hC:i≤T)(hT:out.length+i≤T):
    iter (step .decision (some (code spec)) F) (hdrCfg T 0 0 cert out D E) i=
      hdrCfg T 0 i cert (out++List.replicate i true) D E:=by
  induction i with
  | zero=>simp [iter]
  | succ i ih=>
    rw [iter,ih (by omega) (by omega) (by omega),countBit _ _ _ _ _ _ _ gD gE (by omega) (by omega) (by simp;omega)]
    simp [List.replicate_succ',List.append_assoc]

theorem countEnd (F cert out:Word)(T:Nat)(D E:List Nat)(gD:Good D)(gE:Good E)
    (hC:cert.length≤T)(hT:out.length+1≤T):
    step .decision (some (code spec)) F (hdrCfg T 0 cert.length cert out D E)=hdrCfg T 1 cert.length cert (out++[true]) D E:=by
  have hv:(certTape T cert).getD cert.length 0=0:=by
    rw [certTape,tab_get _ _ _ hC]
    exact KeyMove.symbol_none cert cert.length (Nat.le_refl _)
  unfold hdrCfg
  rw [step_live _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by decide) (read_good _ _ (marker_good _)) (read_good _ _ (cert_good _ _))
    (read_good _ _ (data_good _ _)) (read_good _ _ gD) (read_good _ _ gE)]
  simp only [List.getD_eq_getElem?_getD] at hv
  simp [spec,hv,moveInput,moveHead]
  have hW:=data_append T out true hT
  change (dataTape T out).set (out.length+1) 2=_ at hW
  have hSet:(certTape T cert).set cert.length 0=certTape T cert:=by
    simpa only [List.getD_eq_getElem?_getD,hv] using PCMRight.set_same (certTape T cert) cert.length
  rw [hW,hSet]
  try rfl

theorem delimiter (F cert out:Word)(T i:Nat)(D E:List Nat)(gD:Good D)(gE:Good E)(hT:out.length+1≤T):
    step .decision (some (code spec)) F (hdrCfg T 1 i cert out D E)=hdrCfg T 2 i cert (out++[false]) D E:=by
  unfold hdrCfg
  rw [step_live _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by decide) (read_good _ _ (marker_good _)) (read_good _ _ (cert_good _ _))
    (read_good _ _ (data_good _ _)) (read_good _ _ gD) (read_good _ _ gE)]
  simp [spec,moveInput,moveHead]
  have hW:=data_append T out false hT
  change (dataTape T out).set (out.length+1) 1=_ at hW
  rw [hW]
  try rfl

theorem rewind (F cert out:Word)(T i:Nat)(D E:List Nat)(gD:Good D)(gE:Good E)(hi:i≤T):
    iter (step .decision (some (code spec)) F) (hdrCfg T 2 i cert out D E) (i+1)=hdrCfg T 3 0 cert out D E:=by
  induction i with
  | zero=>
    have hv:(markerTape T).getD 0 0=1:=by rw [markerTape,tab_get _ _ _ (Nat.zero_le _)];rfl
    change step .decision (some (code spec)) F (hdrCfg T 2 0 cert out D E)=_
    unfold hdrCfg
    rw [step_live _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by decide) (read_good _ _ (marker_good _)) (read_good _ _ (cert_good _ _))
      (read_good _ _ (data_good _ _)) (read_good _ _ gD) (read_good _ _ gE)]
    simp only [List.getD_eq_getElem?_getD] at hv
    simp [spec,hv,moveInput,moveHead]
    have hSet:(markerTape T).set 0 1=markerTape T:=by
      simpa only [List.getD_eq_getElem?_getD,hv] using PCMRight.set_same (markerTape T) 0
    rw [hSet]
  | succ i ih=>
    have hv:(markerTape T).getD (i+1) 0=0:=by rw [markerTape,tab_get _ _ _ hi];simp
    have hS:step .decision (some (code spec)) F (hdrCfg T 2 (i+1) cert out D E)=hdrCfg T 2 i cert out D E:=by
      unfold hdrCfg
      rw [step_live _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by decide) (read_good _ _ (marker_good _)) (read_good _ _ (cert_good _ _))
        (read_good _ _ (data_good _ _)) (read_good _ _ gD) (read_good _ _ gE)]
      simp only [List.getD_eq_getElem?_getD] at hv
      simp [spec,hv,moveInput,moveHead]
      have hSet:(markerTape T).set (i+1) 0=markerTape T:=by
        simpa only [List.getD_eq_getElem?_getD,hv] using PCMRight.set_same (markerTape T) (i+1)
      rw [hSet]
    rw [show i+1+1=1+(i+1) by omega,iter_add]
    change iter _ (step .decision (some (code spec)) F (hdrCfg T 2 (i+1) cert out D E)) (i+1)=_
    rw [hS,ih (by omega)]

theorem full (F cert out:Word)(T:Nat)(D E:List Nat)(gD:Good D)(gE:Good E)
    (hC:cert.length≤T)(hT:out.length+cert.length+2≤T):
    iter (step .decision (some (code spec)) F) (hdrCfg T 0 0 cert out D E) (2*cert.length+3)=
      hdrCfg T spec.q 0 cert (out++List.replicate (cert.length+1) true++[false]) D E:=by
  let f:=step .decision (some (code spec)) F
  let p:=out++List.replicate cert.length true
  let q:=p++[true]
  let r:=q++[false]
  have hp:p.length=out.length+cert.length:=by simp [p]
  have hq:q.length=out.length+cert.length+1:=by simp [q,hp]
  have h1:iter f (hdrCfg T 0 0 cert out D E) cert.length=hdrCfg T 0 cert.length cert p D E:=
    countPrefix _ _ _ _ _ _ _ gD gE (by omega) hC (by omega)
  have h2:iter f (hdrCfg T 0 cert.length cert p D E) 1=hdrCfg T 1 cert.length cert q D E:=
    countEnd _ _ _ _ _ _ gD gE hC (by omega)
  have h3:iter f (hdrCfg T 1 cert.length cert q D E) 1=hdrCfg T 2 cert.length cert r D E:=
    delimiter _ _ _ _ _ _ _ gD gE (by omega)
  have h4:iter f (hdrCfg T 2 cert.length cert r D E) (cert.length+1)=hdrCfg T 3 0 cert r D E:=
    rewind _ _ _ _ _ _ _ gD gE hC
  change iter f _ _=_
  rw [show 2*cert.length+3=cert.length+(1+(1+(cert.length+1))) by omega,iter_add,h1,iter_add,h2,iter_add,h3,h4]
  simp [r,q,p,List.replicate_succ',List.append_assoc,spec]

#print axioms countPrefix
#print axioms rewind
#print axioms full
end ATG.PaperII.PCMRawFrameCertHeader
