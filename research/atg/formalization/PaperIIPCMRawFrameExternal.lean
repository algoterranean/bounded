import PaperIIKeyMove
import PaperIIPCMDecisionFull
import PaperIISourceVirtualInput
set_option maxHeartbeats 800000
set_option maxRecDepth 5000
namespace ATG.PaperII.PCMRawFrameExternal
open PaperI.Native PCMDecisionFull
open PCMClockSplice (Good read_good)
open KeyMove (tab tab_get tab_set)
open Comparator (symbol symbol_lt)
open Loader (trit)
open PCMCutoff (iter iter_add)

/-- True shifted virtual input stream on physical work tape 2, so the
absolute location 0 is reserved for the later virtual origin. -/
def dataAt (w:Word)(j:Nat):Nat:=if j=0 then 0 else symbol w (j-1)
def dataTape (T:Nat)(w:Word):List Nat:=tab T (dataAt w)
theorem data_good (T:Nat)(w:Word):Good (dataTape T w):=by
  intro a ha
  obtain ⟨j,_,rfl⟩:=List.mem_map.mp ha
  unfold dataAt
  split
  · decide
  · exact symbol_lt _ _
theorem data_append (T:Nat)(w:Word)(b:Bool)(h:w.length+1≤T):
    (dataTape T w).set (w.length+1) (trit b)=dataTape T (w++[b]):=by
  unfold dataTape
  rw [tab_set _ _ _ _ h]
  apply congrArg (tab T)
  funext j
  by_cases hj:j=0
  · simp [hj,dataAt]
  · by_cases he:j=w.length+1
    · subst j
      simp [dataAt,symbol,List.getElem?_append_right,List.length_append]
    · rw [if_neg he]
      unfold dataAt
      rw [if_neg hj,if_neg hj]
      by_cases hn:j-1<w.length
      · simp [symbol,List.getElem?_append_left hn]
      · have hge:w.length+1≤j-1:=by omega
        have h0:w.length≤j-1:=by omega
        have h1:(w++[b]).length≤j-1:=by simp;omega
        simp [symbol,List.getElem?_eq_none h0,List.getElem?_eq_none h1]

def dataCfg (T s h:Nat)(out:Word)(A B D E:List Nat):Config:=
  cfg s h 0 0 (out.length+1) (out.length+1) 0 A B (dataTape T out) D E

/-- Physically append [true^(|F|+1),false,F,true], i.e. frame(mark F),
from the actual external read-only input. Both scans and rewinds are
real; no length oracle and no copied supplied result. -/
def a (s u w v x y z:Nat):Action:=
  if s=0 then ⟨1,2,w,1,v,1,x,1,y,1,z,1⟩
  else if s=1 then ⟨if u=3 then 2 else 1,if u=3 then 1 else 2,w,1,v,1,2,2,y,2,z,1⟩
  else if s=2 then ⟨3,1,w,1,v,1,1,2,y,2,z,1⟩
  else if s=3 then ⟨if u=0 then 4 else 3,if u=0 then 2 else 0,w,1,v,1,x,1,y,1,z,1⟩
  else if s=4 then ⟨if u=3 then 5 else 4,if u=3 then 1 else 2,w,1,v,1,if u=3 then 2 else u,2,y,2,z,1⟩
  else ⟨if u=0 then 6 else 5,if u=0 then 1 else 0,w,1,v,1,x,1,y,1,z,1⟩

def spec:Spec where
  q:=6
  action:=a
  pos:=by decide
  legal:=by
    intro s u w v x y z hs hu hw hv hx hy hz
    have hs':s=0∨s=1∨s=2∨s=3∨s=4∨s=5:=by omega
    have hu':u=0∨u=1∨u=2∨u=3:=by omega
    rcases hs' with rfl|rfl|rfl|rfl|rfl|rfl <;> rcases hu' with rfl|rfl|rfl|rfl <;> simp [a,hw,hv,hx,hy,hz]

theorem sensor_live (F:Word)(i:Nat)(hi:i<F.length):
    inputSymbol F (i+1)=trit (F.getD i false):=by
  unfold inputSymbol
  rw [if_neg (by omega),if_pos (by omega)]
  simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,trit]
theorem sensor_eof (F:Word):inputSymbol F (F.length+1)=3:=by
  unfold inputSymbol
  rw [if_neg (by omega),if_neg (by omega)]

/-- One real tick for arbitrary preserved other tapes; only the third
physical tape's write and fourth head movement are material. -/
theorem tick (F out:Word)(T s h:Nat)(A B D E:List Nat)
    (hs:s<6)(gA:Good A)(gB:Good B)(gD:Good D)(gE:Good E):
    step .decision (some (code spec)) F (dataCfg T s h out A B D E)=
    let r:=a s (inputSymbol F h) (A.getD 0 0) (B.getD 0 0)
      ((dataTape T out).getD (out.length+1) 0) (D.getD (out.length+1) 0) (E.getD 0 0)
    cfg r.dest (moveInput F.length h r.inputMove) 0 0
      (moveHead (out.length+1) r.move3) (moveHead (out.length+1) r.move4) 0
      A B ((dataTape T out).set (out.length+1) r.write3) D E:=by
  unfold dataCfg
  rw [step_live _ _ _ _ _ _ _ _ _ _ _ _ _ _ hs
    (read_good _ _ gA) (read_good _ _ gB) (read_good _ _ (data_good _ _))
    (read_good _ _ gD) (read_good _ _ gE)]
  let r:=a s (inputSymbol F h) (A.getD 0 0) (B.getD 0 0)
    ((dataTape T out).getD (out.length+1) 0) (D.getD (out.length+1) 0) (E.getD 0 0)
  have hr:r.write1=A.getD 0 0 ∧ r.write2=B.getD 0 0 ∧ r.write4=D.getD (out.length+1) 0 ∧ r.write5=E.getD 0 0 ∧ r.move1=1 ∧ r.move2=1 ∧ r.move5=1:=by
    dsimp [r]
    have hz:s=0∨s=1∨s=2∨s=3∨s=4∨s=5:=by omega
    rcases hz with rfl|rfl|rfl|rfl|rfl|rfl <;> by_cases h3:inputSymbol F h=3 <;> by_cases h0:inputSymbol F h=0 <;> simp [a,h3,h0]
  obtain ⟨h1,h2,h4,h5,hm1,hm2,hm5⟩:=hr
  change cfg r.dest (moveInput F.length h r.inputMove) (moveHead 0 r.move1) (moveHead 0 r.move2)
    (moveHead (out.length+1) r.move3) (moveHead (out.length+1) r.move4) (moveHead 0 r.move5)
    (A.set 0 r.write1) (B.set 0 r.write2) ((dataTape T out).set (out.length+1) r.write3)
    (D.set (out.length+1) r.write4) (E.set 0 r.write5)=_
  rw [h1,h2,h4,h5,hm1,hm2,hm5,PCMRight.set_same,PCMRight.set_same,PCMRight.set_same,PCMRight.set_same]
  rfl

theorem start (F out:Word)(T:Nat)(A B D E:List Nat)(gA:Good A)(gB:Good B)(gD:Good D)(gE:Good E):
    step .decision (some (code spec)) F (dataCfg T 0 0 out A B D E)=dataCfg T 1 1 out A B D E:=by
  rw [tick _ _ _ _ _ _ _ _ _ (by decide) gA gB gD gE]
  simp [a,dataCfg,moveHead,moveInput,PCMRight.set_same]

theorem headerBit (F out:Word)(T i:Nat)(A B D E:List Nat)(gA:Good A)(gB:Good B)(gD:Good D)(gE:Good E)
    (hi:i<F.length)(hT:out.length+1≤T):
    step .decision (some (code spec)) F (dataCfg T 1 (i+1) out A B D E)=
      dataCfg T 1 (i+2) (out++[true]) A B D E:=by
  rw [tick _ _ _ _ _ _ _ _ _ (by decide) gA gB gD gE,sensor_live F i hi]
  have hn:trit (F[i]?.getD false)≠3:=by cases F[i]?.getD false<;>decide
  simp [a,hn,dataCfg,moveHead,moveInput,Nat.min_eq_right (by omega : i+2≤F.length+1)]
  have hW:=data_append T out true hT
  change (dataTape T out).set (out.length+1) 2=_ at hW
  rw [hW]
  try congr 1 <;> omega

theorem headerPrefix (F out:Word)(T i:Nat)(A B D E:List Nat)(gA:Good A)(gB:Good B)(gD:Good D)(gE:Good E)
    (hi:i≤F.length)(hT:out.length+i≤T):
    iter (step .decision (some (code spec)) F) (dataCfg T 1 1 out A B D E) i=
      dataCfg T 1 (i+1) (out++List.replicate i true) A B D E:=by
  induction i with
  | zero=>simp [iter]
  | succ i ih=>
    rw [iter,ih (by omega) (by omega),headerBit _ _ _ _ _ _ _ _ gA gB gD gE (by omega) (by simp;omega)]
    simp [List.replicate_succ',List.append_assoc,Nat.add_assoc]

theorem headerEnd (F out:Word)(T:Nat)(A B D E:List Nat)(gA:Good A)(gB:Good B)(gD:Good D)(gE:Good E)
    (hT:out.length+1≤T):
    step .decision (some (code spec)) F (dataCfg T 1 (F.length+1) out A B D E)=
      dataCfg T 2 (F.length+1) (out++[true]) A B D E:=by
  rw [tick _ _ _ _ _ _ _ _ _ (by decide) gA gB gD gE,sensor_eof]
  simp [a,dataCfg,moveHead,moveInput]
  have hW:=data_append T out true hT
  change (dataTape T out).set (out.length+1) 2=_ at hW
  rw [hW]
  try congr 1 <;> omega

theorem delimiter (F out:Word)(T:Nat)(A B D E:List Nat)(gA:Good A)(gB:Good B)(gD:Good D)(gE:Good E)
    (hT:out.length+1≤T):
    step .decision (some (code spec)) F (dataCfg T 2 (F.length+1) out A B D E)=
      dataCfg T 3 (F.length+1) (out++[false]) A B D E:=by
  rw [tick _ _ _ _ _ _ _ _ _ (by decide) gA gB gD gE]
  simp [a,dataCfg,moveHead,moveInput]
  have hW:=data_append T out false hT
  change (dataTape T out).set (out.length+1) 1=_ at hW
  rw [hW]
  try congr 1 <;> omega

theorem rewind (F out:Word)(T h s:Nat)(A B D E:List Nat)(gA:Good A)(gB:Good B)(gD:Good D)(gE:Good E)
    (hh:h≤F.length+1)(hs:s=3∨s=5):
    iter (step .decision (some (code spec)) F) (dataCfg T s h out A B D E) (h+1)=
      dataCfg T (s+1) (if s=3 then 1 else 0) out A B D E:=by
  induction h with
  | zero=>
    rw [iter,iter,tick _ _ _ _ _ _ _ _ _ (by omega) gA gB gD gE]
    rcases hs with rfl|rfl <;> simp [a,inputSymbol,dataCfg,moveInput,moveHead,PCMRight.set_same]
  | succ h ih=>
    have hsensor:inputSymbol F (h+1)≠0:=by
      unfold inputSymbol
      rw [if_neg (by omega)]
      split <;> omega
    have hstep:step .decision (some (code spec)) F (dataCfg T s (h+1) out A B D E)=dataCfg T s h out A B D E:=by
      rw [tick _ _ _ _ _ _ _ _ _ (by omega) gA gB gD gE]
      rcases hs with rfl|rfl <;> simp [a,hsensor,dataCfg,moveInput,moveHead,PCMRight.set_same,Nat.min_eq_right (show h≤F.length+1 by omega)]
    rw [show h+1+1=1+(h+1) by omega,iter_add]
    change iter (step .decision (some (code spec)) F) (step .decision (some (code spec)) F (dataCfg T s (h+1) out A B D E)) (h+1)=_
    rw [hstep,ih (by omega)]

theorem copyBit (F out:Word)(T i:Nat)(A B D E:List Nat)(gA:Good A)(gB:Good B)(gD:Good D)(gE:Good E)
    (hi:i<F.length)(hT:out.length+1≤T):
    step .decision (some (code spec)) F (dataCfg T 4 (i+1) out A B D E)=
      dataCfg T 4 (i+2) (out++[F.getD i false]) A B D E:=by
  rw [tick _ _ _ _ _ _ _ _ _ (by decide) gA gB gD gE,sensor_live F i hi]
  have hn:trit (F[i]?.getD false)≠3:=by cases F[i]?.getD false<;>decide
  simp [a,hn,dataCfg,moveHead,moveInput,Nat.min_eq_right (by omega : i+2≤F.length+1)]
  have hW:=data_append T out (F[i]?.getD false) hT
  rw [hW]
  try congr 1 <;> omega

theorem copyPrefix (F out:Word)(T i:Nat)(A B D E:List Nat)(gA:Good A)(gB:Good B)(gD:Good D)(gE:Good E)
    (hi:i≤F.length)(hT:out.length+i≤T):
    iter (step .decision (some (code spec)) F) (dataCfg T 4 1 out A B D E) i=
      dataCfg T 4 (i+1) (out++F.take i) A B D E:=by
  induction i with
  | zero=>simp [iter]
  | succ i ih=>
    rw [iter,ih (by omega) (by omega),copyBit _ _ _ _ _ _ _ _ gA gB gD gE (by omega) (by simp [List.length_take];omega)]
    rw [List.take_succ_eq_append_getElem (show i<F.length by omega),List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (show i<F.length by omega)]
    simp [List.append_assoc,Nat.add_assoc]

theorem copyEnd (F out:Word)(T:Nat)(A B D E:List Nat)(gA:Good A)(gB:Good B)(gD:Good D)(gE:Good E)
    (hT:out.length+1≤T):
    step .decision (some (code spec)) F (dataCfg T 4 (F.length+1) out A B D E)=
      dataCfg T 5 (F.length+1) (out++[true]) A B D E:=by
  rw [tick _ _ _ _ _ _ _ _ _ (by decide) gA gB gD gE,sensor_eof]
  simp [a,dataCfg,moveHead,moveInput]
  have hW:=data_append T out true hT
  change (dataTape T out).set (out.length+1) 2=_ at hW
  rw [hW]
  try congr 1 <;> omega

#print axioms data_append
#print axioms tick
#print axioms headerPrefix
#print axioms rewind
#print axioms copyPrefix
end ATG.PaperII.PCMRawFrameExternal
