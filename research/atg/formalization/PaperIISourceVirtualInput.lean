import PaperIIPCMBufferedWrapper
import PaperIISourceSerialReduced
/-! Exact ordinary native source substitution with an actual read-only
virtual input: two virtual work sectors, input bits sector, left-origin
track, and real append-output buffer. The real external input is ignored.
The origin track distinguishes actual left and right sentinel; right
movement is clamped exactly as in the original read-only input.
This is the finite source adapter, not yet a complete g-to-f wire loader. -/
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
namespace ATG.PaperII.SourceVirtualInput
open PaperI.Native
open ATG.PaperII.PCMSearchBuffer (digit buffer buffer_append buffer_head)
open ATG.PaperII.PCMClockSplice (Good zeroTape zero_good read_good)
abbrev Bits := PaperI.Native.Bits
abbrev Search := ATG.PaperII.PCMSearchTwin.Spec
abbrev DSpec := ATG.PaperII.PCMDecisionFull.Spec

def inputTape (L:Nat) (F:Bits) : List Nat := 0::F.map digit++List.replicate (L-F.length) 0
def originTape (L:Nat) : List Nat := 1::List.replicate L 0

def symbol (a z:Nat) := if z=1 then 0 else if a=0 then 3 else a
def vMove (a m:Nat) := if a=3∧m=2 then 1 else m

theorem input_length (L:Nat) (F:Bits) (h:F.length≤L) : (inputTape L F).length=L+1 := by
  simp [inputTape]
  omega

theorem origin_length (L:Nat) : (originTape L).length=L+1 := by simp [originTape]

theorem input_good (L:Nat) (F:Bits) : Good (inputTape L F) := by
  intro a ha
  simp only [inputTape,List.mem_cons,List.mem_append,List.mem_map,List.mem_replicate] at ha
  rcases ha with (rfl|⟨b,_,rfl⟩)|⟨_,rfl⟩
  · decide
  · cases b<;>decide
  · decide

theorem origin_good (L:Nat) : Good (originTape L) := by
  intro a ha
  simp only [originTape,List.mem_cons,List.mem_replicate] at ha
  rcases ha with rfl|⟨_,rfl⟩<;>decide

theorem marker_at (L h:Nat) : (originTape L).getD h 0=if h=0 then 1 else 0 := by
  cases h with
  | zero=>rfl
  | succ h=>simp [originTape,List.getD_eq_getElem?_getD]

theorem data_at (L:Nat) (F:Bits) (h:Nat) :
    (inputTape L F).getD h 0=if h=0 then 0 else if h≤F.length then digit (F.getD (h-1) false) else 0 := by
  cases h with
  | zero=>rfl
  | succ h=>
    change (F.map digit++List.replicate (L-F.length) 0).getD h 0=
      if h+1=0 then 0 else if h+1≤F.length then digit (F.getD h false) else 0
    by_cases hh:h<F.length
    · rw [if_neg (by omega),if_pos (by omega),List.getD_append _ _ _ _ (by simpa using hh)]
      simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hh]
    · rw [if_neg (by omega),if_neg (by omega),List.getD_eq_getElem?_getD,List.getElem?_append_right (by simp;omega)]
      simp

theorem symbol_exact (L:Nat) (F:Bits) (h:Nat) :
    symbol ((inputTape L F).getD h 0) ((originTape L).getD h 0)=inputSymbol F h := by
  rw [data_at,marker_at]
  unfold inputSymbol symbol
  by_cases h0:h=0
  · simp [h0]
  · simp only [h0,if_false]
    by_cases hl:h≤F.length
    · rw [if_pos hl,if_pos hl]
      cases F.getD (h-1) false <;> decide
    · simp [hl]

theorem symbol_bound (a z:Nat) (ha:a<3) : symbol a z<4 := by
  unfold symbol
  split
  · omega
  · split<;>omega

theorem move_exact (F:Bits) (h m:Nat) (hh:h≤F.length+1) (hm:m<3) :
    moveHead h (vMove (inputSymbol F h) m)=moveInput F.length h m := by
  have hcases:m=0∨m=1∨m=2:=by omega
  rcases hcases with rfl|rfl|rfl
  · have he:moveHead h 0≤F.length+1:=by unfold moveHead;omega
    simp [vMove,moveInput,Nat.min_eq_right he]
  · have he:moveHead h 1≤F.length+1:=by unfold moveHead;omega
    simp [vMove,moveInput,Nat.min_eq_right he]
  · by_cases hr:h=F.length+1
    · have he:inputSymbol F h=3:=by simp [inputSymbol,hr]
      simp [vMove,he,moveInput,moveHead,hr,inputSymbol]
    · have hlt:h≤F.length:=by omega
      have he:inputSymbol F h≠3:=by
        unfold inputSymbol
        by_cases hz:h=0
        · simp [hz]
        · rw [if_neg hz,if_pos hlt]
          cases F.getD (h-1) false<;>decide
      have hroom:moveHead h 2≤F.length+1:=by unfold moveHead;omega
      simp [vMove,he,moveInput,Nat.min_eq_right hroom]

def action (P:Search) (s _ w v a z o:Nat) : ATG.PaperII.PCMDecisionFull.Action :=
  let b:=symbol a z
  let r:=P.action s b w v
  let m:=vMove b r.inputMove
  ⟨r.dest,1,r.write,r.workMove,r.write2,r.workMove2,a,m,z,m,
    (if r.out=0 then o else r.out),(if r.out=0 then 1 else 2)⟩

def spec (P:Search) : DSpec where
  q:=P.q
  action:=action P
  pos:=P.pos
  legal:=by
    intro s i w v a z o hs hi hw hv ha hz ho
    obtain ⟨hd,hm,h1,h2,h3,h4,h5⟩:=P.legal s (symbol a z) w v hs (symbol_bound a z ha) hw hv
    let r:=P.action s (symbol a z) w v
    have hmv:vMove (symbol a z) r.inputMove<3:=by unfold vMove;split <;> omega
    have hout:(if r.out=0 then o else r.out)<3:=by split <;> assumption
    have hdout:(if r.out=0 then 1 else 2)<3:=by split <;> decide
    exact ⟨hd,by change 1<3;decide,h1,h2,h3,h4,ha,hmv,hz,hmv,hout,hdout⟩

def lift (L:Nat) (F:Bits) (ext:Nat) (c:Config) : Config :=
  ATG.PaperII.PCMDecisionFull.cfg c.state ext (c.workHeads.getD 0 0) (c.workHeads.getD 1 0)
    c.inputHead c.inputHead c.output.length (c.workCells.getD 0 []) (c.workCells.getD 1 [])
    (inputTape L F) (originTape L) (buffer L c.output)

theorem lift_cfg (L:Nat) (F:Bits) (ext s h k l:Nat) (A B:List Nat) (out:Bits) :
    lift L F ext (ATG.PaperII.PCMSearchTwin.cfg L s h k l A B out)=
    ATG.PaperII.PCMDecisionFull.cfg s ext k l h h out.length A B (inputTape L F) (originTape L) (buffer L out) := rfl

theorem stay (X:List Nat) (i:Nat) (hi:i<X.length) : X.set i (X.getD i 0)=X := by
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]
  simp

theorem virtual_step (P:Search) (F G:Bits) (L ext s h k l:Nat) (A B:List Nat) (out:Bits)
    (hs:s<P.q) (he:ext≤G.length+1) (hh:h≤F.length+1) (hL:F.length+1≤L)
    (hw:A.getD k 0<3) (hv:B.getD l 0<3) (ho:out.length≤L) :
    step .decision (some (ATG.PaperII.PCMDecisionFull.code (spec P))) G
      (lift L F ext (ATG.PaperII.PCMSearchTwin.cfg L s h k l A B out))=
    lift L F ext (step .search (some (ATG.PaperII.PCMSearchTwin.code P)) F
      (ATG.PaperII.PCMSearchTwin.cfg L s h k l A B out)) := by
  let r:=P.action s (inputSymbol F h) (A.getD k 0) (B.getD l 0)
  obtain ⟨hd,hi,h1,h2,h3,h4,h5⟩:=P.legal s _ _ _ hs (inputSymbol_bound _ _) hw hv
  have ha:(inputTape L F).getD h 0<3:=read_good _ _ (input_good L F)
  have hz:(originTape L).getD h 0<3:=read_good _ _ (origin_good L)
  have hb:(buffer L out).getD out.length 0=0:=buffer_head _ _ ho
  have hbg:(buffer L out).getD out.length 0<3:=by rw [hb];decide
  rw [lift_cfg,ATG.PaperII.PCMDecisionFull.step_live _ _ _ _ _ _ _ _ _ _ _ _ _ _ hs hw hv ha hz hbg,
    ATG.PaperII.PCMSearchTwin.step_live _ _ _ _ _ _ _ _ _ _ hs hw hv,lift_cfg]
  change ATG.PaperII.PCMDecisionFull.cfg _ _ _ _ _ _ _ _ _ _ _ _=_
  have hl1:h<(inputTape L F).length:=by rw [input_length L F (by omega)];omega
  have hl2:h<(originTape L).length:=by rw [origin_length];omega
  have hstay1:=stay (inputTape L F) h hl1
  have hstay2:=stay (originTape L) h hl2
  have hmove:=move_exact F h r.inputMove hh hi
  simp only [spec,action,symbol_exact]
  change ATG.PaperII.PCMDecisionFull.cfg r.dest (moveInput G.length ext 1)
    (moveHead k r.workMove) (moveHead l r.workMove2)
    (moveHead h (vMove (inputSymbol F h) r.inputMove)) (moveHead h (vMove (inputSymbol F h) r.inputMove))
    (moveHead out.length (if r.out=0 then 1 else 2))
    (A.set k r.write) (B.set l r.write2) ((inputTape L F).set h ((inputTape L F).getD h 0))
    ((originTape L).set h ((originTape L).getD h 0))
    ((buffer L out).set out.length (if r.out=0 then (buffer L out).getD out.length 0 else r.out))=_
  rw [hstay1,hstay2,hmove]
  have h5':r.out<3:=h5
  have hOut:r.out=0∨r.out=1∨r.out=2:=by omega
  rcases hOut with hc|hc|hc
  · have hStay:=ATG.PaperII.PCMRight.set_same (buffer L out) out.length
    simp only [r,List.getD_eq_getElem?_getD] at hc
    simp [r,hc,appendAction,moveInput,moveHead,Nat.min_eq_right he,hStay]
  · have hAppend:(buffer L out).set out.length 1=buffer L (out++[false]):=buffer_append L out false ho
    simp only [r,List.getD_eq_getElem?_getD] at hc
    simp [r,hc,appendAction,moveInput,moveHead,Nat.min_eq_right he,hAppend]
  · have hAppend:(buffer L out).set out.length 2=buffer L (out++[true]):=buffer_append L out true ho
    simp only [r,List.getD_eq_getElem?_getD] at hc
    simp [r,hc,appendAction,moveInput,moveHead,Nat.min_eq_right he,hAppend]

#print axioms input_length
#print axioms origin_length
#print axioms input_good
#print axioms origin_good
#print axioms marker_at
#print axioms data_at
#print axioms symbol_exact
#print axioms symbol_bound
#print axioms move_exact
#print axioms lift_cfg
#print axioms stay
#print axioms virtual_step
end ATG.PaperII.SourceVirtualInput
