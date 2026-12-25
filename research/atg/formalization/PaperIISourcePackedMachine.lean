import PaperIISourcePackedCells
/-! Four real native microsteps per original search transition: inspect
origin headers, read/write actual data and append actual source bit,
then complete physical two-cell movements. Only the original two
physical work tapes are used. -/
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
namespace ATG.PaperII.SourcePackedMachine
open PaperI.Native ATG.PaperII.SourceSearchTwin ATG.PaperII.SourcePackedCells
abbrev Bits := PaperI.Native.Bits

def st (s p : Nat) := 1+13*s+p
def q (P : Spec) := st (P.q+1) 0
def isOrigin (a : Nat) := if a=2 then 1 else 0
def fixHeader (a : Nat) := if a=2 then 2 else 1
def flags (a b : Nat) := 2*a+b
def high (i : Nat) := i/2
def low (i : Nat) := i%2
def firstMove (a : Nat) := if a=2 then 2 else 0
def extraLeft (a orig : Nat) := if a=0∧orig=0 then 1 else 0
def extraMove (a : Nat) := if a=1 then 0 else 1
def stateDest (P : Spec) (r : Action) := min P.q r.dest

def act (P : Spec) (s p a w v : Nat) : Action :=
  if s≥P.q ∧ p=0 then ⟨q P,1,w,1,v,1,0⟩
  else if p=0 then ⟨st s (1+flags (isOrigin w) (isOrigin v)),1,fixHeader w,2,fixHeader v,2,0⟩
  else if p≤4 then
    if s<P.q then
      let r:=P.action s a w v
      let fl:=flags (extraLeft r.workMove (high (p-1))) (extraLeft r.workMove2 (low (p-1)))
      ⟨st (stateDest P r) (5+fl),r.inputMove,r.write,firstMove r.workMove,r.write2,firstMove r.workMove2,r.out⟩
    else ⟨q P,1,w,1,v,1,0⟩
  else if p≤8 then
    ⟨st s (p+4),1,w,extraMove (high (p-5)),v,extraMove (low (p-5)),0⟩
  else ⟨st s 0,1,w,extraMove (high (p-9)),v,extraMove (low (p-9)),0⟩

def action (P : Spec) (s a w v : Nat) : Action :=
  if s=0 then ⟨st 0 0,1,2,1,2,1,0⟩
  else act P ((s-1)/13) ((s-1)%13) a w v

theorem st_room (P : Spec) (s p : Nat) (hs:s≤P.q) (hp:p<13) :
    st s p<q P := by unfold q st;omega

theorem action_decode (P : Spec) (s p a w v : Nat) (hp:p<13) :
    action P (st s p) a w v=act P s p a w v := by
  unfold action st
  have h1:(1+13*s+p-1)/13=s:=by omega
  have h2:(1+13*s+p-1)%13=p:=by omega
  simp [h1,h2]

theorem fix_lt (a : Nat) : fixHeader a<3 := by unfold fixHeader;split<;>decide
theorem origin_le (a : Nat) : isOrigin a≤1 := by unfold isOrigin;split<;>decide
theorem first_lt (a : Nat) : firstMove a<3 := by unfold firstMove;split<;>decide
theorem extra_le (a o : Nat) : extraLeft a o≤1 := by unfold extraLeft;split<;>decide
theorem extra_lt (a : Nat) : extraMove a<3 := by unfold extraMove;split<;>decide

def spec (P : Spec) : Spec where
  q:=q P
  action:=action P
  pos:=by unfold q st;omega
  legal:=by
    intro z a w v hz ha hw hv
    change (action P z a w v).dest≤q P+1 ∧ (action P z a w v).inputMove<3 ∧
      (action P z a w v).write<3 ∧ (action P z a w v).workMove<3 ∧
      (action P z a w v).write2<3 ∧ (action P z a w v).workMove2<3 ∧ (action P z a w v).out<3
    unfold action
    split
    · have hh:st 0 0<q P:=st_room P 0 0 (by omega) (by decide)
      simp;omega
    · let s:=(z-1)/13
      let p:=(z-1)%13
      have hs:s≤P.q:=by dsimp [s];unfold q st at hz;omega
      have hp:p<13:=Nat.mod_lt _ (by decide)
      change (act P s p a w v).dest≤q P+1 ∧ _
      unfold act
      split
      · simp [hw,hv]
      · split
        · have hh:flags (isOrigin w) (isOrigin v)≤3:=by unfold flags;have:=origin_le w;have:=origin_le v;omega
          have hr:=st_room P s _ hs (show 1+flags (isOrigin w) (isOrigin v)<13 by omega)
          simp [fix_lt];omega
        · split
          · split
            · rename_i hs'
              let r:=P.action s a w v
              obtain ⟨hd,hi,h1,h2,h3,h4,h5⟩:=P.legal s a w v hs' ha hw hv
              have hh:flags (extraLeft r.workMove (high (p-1))) (extraLeft r.workMove2 (low (p-1)))≤3:=by
                unfold flags;have:=extra_le r.workMove (high (p-1));have:=extra_le r.workMove2 (low (p-1));omega
              have hr:=st_room P (stateDest P r) _ (Nat.min_le_left _ _) (show 5+flags (extraLeft r.workMove (high (p-1))) (extraLeft r.workMove2 (low (p-1)))<13 by omega)
              change st (stateDest P r) (5+flags (extraLeft r.workMove (high (p-1))) (extraLeft r.workMove2 (low (p-1))))≤q P+1 ∧
                r.inputMove<3 ∧ r.write<3 ∧ firstMove r.workMove<3 ∧ r.write2<3 ∧ firstMove r.workMove2<3 ∧ r.out<3
              exact ⟨by omega,hi,h1,first_lt _,h3,first_lt _,h5⟩
            · simp [hw,hv]
          · split
            · rename_i h'
              have hr:=st_room P s (p+4) hs (by omega)
              simp [hw,hv,extra_lt];omega
            · have hr:=st_room P s 0 hs (by decide)
              simp [hw,hv,extra_lt];omega

theorem flags_decode (a b : Nat) (ha:a≤1) (hb:b≤1) :
    high (flags a b)=a ∧ low (flags a b)=b := by unfold high low flags;omega

theorem header_origin (m h : Nat) : isOrigin (SourcePackedCells.header m h)=if h=0 then 1 else 0 := by
  by_cases hh:h=0 <;> simp [SourcePackedCells.header,isOrigin,hh] <;> try split <;> simp

theorem header_fix (m h : Nat) : fixHeader (SourcePackedCells.header m h)=if h=0 then 2 else 1 := by
  by_cases hh:h=0 <;> simp [SourcePackedCells.header,fixHeader,hh] <;> try split <;> simp

theorem move_macro (h a : Nat) (ha:a<3) :
    let p:=moveHead (2*h+1) (firstMove a)
    let e:=extraMove (extraLeft a (if h=0 then 1 else 0))
    moveHead (moveHead p e) e=2*moveHead h a := by
  have hc:a=0∨a=1∨a=2:=by omega
  rcases hc with rfl|rfl|rfl <;> by_cases hh:h=0 <;>
    simp [moveHead,firstMove,extraMove,extraLeft,hh] <;> omega

theorem move_room (h a T : Nat) (ha:a<3) (hT:2*h+2≤T) :
    let p:=moveHead (2*h+1) (firstMove a)
    let e:=extraMove (extraLeft a (if h=0 then 1 else 0))
    p≤T ∧ moveHead p e≤T := by
  have hc:a=0∨a=1∨a=2:=by omega
  rcases hc with rfl|rfl|rfl <;> by_cases hh:h=0 <;>
    simp [moveHead,firstMove,extraMove,extraLeft,hh] <;> omega

#print axioms st_room
#print axioms action_decode
#print axioms fix_lt
#print axioms origin_le
#print axioms first_lt
#print axioms extra_le
#print axioms extra_lt
#print axioms flags_decode
#print axioms header_origin
#print axioms header_fix
#print axioms move_macro
#print axioms move_room
end ATG.PaperII.SourcePackedMachine
