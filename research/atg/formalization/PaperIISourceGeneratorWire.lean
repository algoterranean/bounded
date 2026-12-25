import PaperIISourceVirtualWhole
/-! Actual first-source generator with shifted read-only word buffer.
Its third virtual sector is initialized at cell 1 (cell 0 is the
left sentinel), fourth sector has origin marker 1 at cell 0 and
tracks every genuine append, fifth sector remains blank. The final
literal word is thus already in the input encoding required by the
second virtual-input adapter. No source output is reconstructed. -/
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
namespace ATG.PaperII.SourceGeneratorWire
open PaperI.Native ATG.PaperII.SourceVirtualInput
open ATG.PaperII.PCMSearchBuffer (srun digit)
open ATG.PaperII.PCMClockSplice (Good zeroTape zero_good read_good)
abbrev Bits := PaperI.Native.Bits

def action (P:Search) (s a w v x z e:Nat) : ATG.PaperII.PCMDecisionFull.Action :=
  if s=0 then ⟨1,1,w,1,v,1,x,2,1,2,e,1⟩
  else
    let r:=P.action (s-1) a w v
    let m:=if r.out=0 then 1 else 2
    ⟨1+r.dest,r.inputMove,r.write,r.workMove,r.write2,r.workMove2,
      (if r.out=0 then x else r.out),m,z,m,e,1⟩

def spec (P:Search) : DSpec where
  q:=P.q+1
  action:=action P
  pos:=by omega
  legal:=by
    intro s a w v x z e hs ha hw hv hx hz he
    unfold action
    split
    · simp [hw,hv,hx,he]
    · have h:s-1<P.q:=by omega
      obtain ⟨hd,hi,h1,h2,h3,h4,ho⟩:=P.legal _ a w v h ha hw hv
      let r:=P.action (s-1) a w v
      have hout:(if r.out=0 then x else r.out)<3:=by split<;>assumption
      have hm:(if r.out=0 then 1 else 2)<3:=by split<;>decide
      exact ⟨by change 1+r.dest≤P.q+1+1;have hd':r.dest≤P.q+1:=hd;omega,hi,h1,h2,h3,h4,hout,hm,hz,hm,he,by change 1<3;decide⟩

def lift (L:Nat) (c:Config) : Config :=
  ATG.PaperII.PCMDecisionFull.cfg (1+c.state) c.inputHead (c.workHeads.getD 0 0) (c.workHeads.getD 1 0)
    (c.output.length+1) (c.output.length+1) 0 (c.workCells.getD 0 []) (c.workCells.getD 1 [])
    (inputTape L c.output) (originTape L) (zeroTape L)

theorem lift_cfg (L s h k l:Nat) (A B:List Nat) (out:Bits) :
    lift L (ATG.PaperII.PCMSearchTwin.cfg L s h k l A B out)=
      ATG.PaperII.PCMDecisionFull.cfg (1+s) h k l (out.length+1) (out.length+1) 0
        A B (inputTape L out) (originTape L) (zeroTape L) := rfl

theorem input_head (L:Nat) (out:Bits) : (inputTape L out).getD (out.length+1) 0=0 := by
  rw [data_at]
  simp [show ¬out.length+1≤out.length by omega]

theorem input_append (L:Nat) (out:Bits) (b:Bool) (ho:out.length<L) :
    (inputTape L out).set (out.length+1) (digit b)=inputTape L (out++[b]) := by
  have he:inputTape L out=0::ATG.PaperII.PCMSearchBuffer.buffer (L-1) out:=by
    simp [inputTape,ATG.PaperII.PCMSearchBuffer.buffer,show L-1+1-out.length=L-out.length by omega]
  have he':inputTape L (out++[b])=0::ATG.PaperII.PCMSearchBuffer.buffer (L-1) (out++[b]):=by
    simp [inputTape,ATG.PaperII.PCMSearchBuffer.buffer,show L-1+1-(out.length+1)=L-(out.length+1) by omega]
  rw [he,he',List.set_cons_succ,ATG.PaperII.PCMSearchBuffer.buffer_append _ _ _ (by omega)]

theorem init_wire (P:Search) (F:Bits) (L:Nat) (hL:0<L) :
    step .decision (some (ATG.PaperII.PCMDecisionFull.code (spec P))) F
      (initial .decision (some (ATG.PaperII.PCMDecisionFull.code (spec P))) L)=
      lift L (initial .search (some (ATG.PaperII.PCMSearchTwin.code P)) L) := by
  rw [ATG.PaperII.PCMDecisionFull.initial_cfg,ATG.PaperII.PCMSearchTwin.initial_cfg,lift_cfg,
    ATG.PaperII.PCMDecisionFull.step_live _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (by change 0<P.q+1;omega)
      (by simp [zeroTape]) (by simp [zeroTape]) (by simp [zeroTape]) (by simp [zeroTape]) (by simp [zeroTape])]
  simp [spec,action,moveInput,moveHead,zeroTape,inputTape,originTape,List.replicate_succ,List.replicate_succ']

theorem wire_step (P:Search) (F:Bits) (L s h k l:Nat) (A B:List Nat) (out:Bits)
    (hs:s<P.q) (hh:h≤F.length+1) (hw:A.getD k 0<3) (hv:B.getD l 0<3) (ho:out.length<L) :
    step .decision (some (ATG.PaperII.PCMDecisionFull.code (spec P))) F
      (lift L (ATG.PaperII.PCMSearchTwin.cfg L s h k l A B out))=
      lift L (step .search (some (ATG.PaperII.PCMSearchTwin.code P)) F
        (ATG.PaperII.PCMSearchTwin.cfg L s h k l A B out)) := by
  let r:=P.action s (inputSymbol F h) (A.getD k 0) (B.getD l 0)
  have hO:r.out<3:=(P.legal s _ _ _ hs (inputSymbol_bound _ _) hw hv).2.2.2.2.2.2
  have hI:(inputTape L out).getD (out.length+1) 0<3:=read_good _ _ (input_good L out)
  have hM:(originTape L).getD (out.length+1) 0<3:=read_good _ _ (origin_good L)
  rw [lift_cfg,ATG.PaperII.PCMDecisionFull.step_live _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (by change 1+s<P.q+1;omega) hw hv hI hM (by simp [zeroTape]),
    ATG.PaperII.PCMSearchTwin.step_live _ _ _ _ _ _ _ _ _ _ hs hw hv,lift_cfg]
  have hS:(originTape L).set (out.length+1) ((originTape L).getD (out.length+1) 0)=originTape L:=
    stay _ _ (by rw [origin_length];omega)
  have hZ:(zeroTape L).set 0 ((zeroTape L).getD 0 0)=zeroTape L:=ATG.PaperII.PCMRight.set_same _ _
  simp only [spec,action,show ¬1+s=0 by omega,if_false,show 1+s-1=s by omega]
  change ATG.PaperII.PCMDecisionFull.cfg (1+r.dest) (moveInput F.length h r.inputMove)
    (moveHead k r.workMove) (moveHead l r.workMove2)
    (moveHead (out.length+1) (if r.out=0 then 1 else 2))
    (moveHead (out.length+1) (if r.out=0 then 1 else 2))
    (moveHead 0 1) (A.set k r.write) (B.set l r.write2)
    ((inputTape L out).set (out.length+1) (if r.out=0 then (inputTape L out).getD (out.length+1) 0 else r.out))
    ((originTape L).set (out.length+1) ((originTape L).getD (out.length+1) 0))
    ((zeroTape L).set 0 ((zeroTape L).getD 0 0))=_
  rw [hS,hZ]
  have hc:r.out=0∨r.out=1∨r.out=2:=by omega
  rcases hc with h|h|h
  · have he:=stay (inputTape L out) (out.length+1) (by rw [input_length _ _ (by omega)];omega)
    simp only [r,List.getD_eq_getElem?_getD] at h
    simp [r,h,moveHead,appendAction,he]
  · have he:(inputTape L out).set (out.length+1) 1=inputTape L (out++[false]):=input_append L out false ho
    simp only [r,List.getD_eq_getElem?_getD] at h
    simp [r,h,moveHead,appendAction,he]
  · have he:(inputTape L out).set (out.length+1) 2=inputTape L (out++[true]):=input_append L out true ho
    simp only [r,List.getD_eq_getElem?_getD] at h
    simp [r,h,moveHead,appendAction,he]

#print axioms lift_cfg
#print axioms input_head
#print axioms input_append
#print axioms init_wire
#print axioms wire_step
end ATG.PaperII.SourceGeneratorWire
