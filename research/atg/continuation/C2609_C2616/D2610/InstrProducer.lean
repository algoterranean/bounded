import OuterInit
namespace D2610
open ATG.BinaryPVCut ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVCompare
open ATG.BinaryPVSelect D2554.Formed D2562 D2578 D2586 D2594 D2602
noncomputable section
set_option maxHeartbeats 3000000

-- Compact instruction has FOUR fields of width 4|s|: actual tag and
-- three native occurrence rows. It contains no claimed next state.
def instrDigit (s u j:Nat):Nat:=D2570.digit (B s) u j
def instr (s t r u v:Nat):Nat:=D2570.pack (B s) [t,r,u,v]
def instrField {n:Nat}(s r j:Term n):Term n:=fieldT (frameT s) r j

theorem instrField_exact {n:Nat}(s r j:Term n)(e:Args n):
  evalTerm (instrField s r j) e=instrDigit (evalTerm s e) (evalTerm r e) (evalTerm j e):=by
  rw [instrField,field_exact,digitOf,frame_exact,instrDigit,D2570.digit,B,Nat.pow_mul]

theorem instr_exact (s t r u v:Nat)
    (H:∀ a∈[t,r,u,v],a < B s):
    instr s t r u v < (B s)^4 ∧
    instrDigit s (instr s t r u v) 0=t ∧
    instrDigit s (instr s t r u v) 1=r ∧
    instrDigit s (instr s t r u v) 2=u ∧
    instrDigit s (instr s t r u v) 3=v:=by
  have hd (i a:Nat)(h:([t,r,u,v]:List Nat)[i]?=some a):
      instrDigit s (instr s t r u v) i=a:=D2570.pack_digit h H
  exact ⟨D2570.pack_bound (Nat.two_pow_pos _) H,hd 0 t rfl,hd 1 r rfl,hd 2 u rfl,hd 3 v rfl⟩

-- Actual input tuple: preceding full state row, compact instruction,
-- paid width s. Generate all seven fields of the next row.
def p0 : Term 3:=.var 0
def ins : Term 3:=.var 1
def sw : Term 3:=.var 2
def q0 : Term 3:=fieldS sw p0 z
def k0 : Term 3:=fieldS sw p0 one
def n0 : Term 3:=fieldS sw p0 two
def tg : Term 3:=instrField sw ins z
def r0 : Term 3:=instrField sw ins one
def r1 : Term 3:=instrField sw ins two
def r2 : Term 3:=instrField sw ins three
def extFlag : Term 3:=eqT tg three
def firstQ : Term 3:=addRow sw k0 q0 r0
def secondQ : Term 3:=addRow sw (succ k0) firstQ r1
def thirdQ : Term 3:=addRow sw (add k0 two) secondQ r2
def newQ : Term 3:=chooseT extFlag thirdQ firstQ
def newK : Term 3:=chooseT extFlag (add k0 three) (succ k0)
def newN : Term 3:=chooseT extFlag (succ n0) n0
def nextStateCode : Code 3:=.compose (packTerms sw [newQ,newK,newN,tg,r0,r1,r2])

def nextState (s p u:Nat):Nat:=
  let q:=stateDigit s p 0
  let k:=stateDigit s p 1
  let n:=stateDigit s p 2
  let t:=instrDigit s u 0
  let r:=instrDigit s u 1
  let a:=instrDigit s u 2
  let b:=instrDigit s u 3
  let Q:=addRaw s k q r
  if t=3 then
    encodeState s (addRaw s (k+2) (addRaw s (k+1) Q a) b) (k+3) (n+1) t r a b
  else encodeState s Q (k+1) n t r a b

theorem nextStateCode_exact (s p u:Nat)
    (hk:stateDigit s p 1≤s.size)
    (he:instrDigit s u 0=3 → stateDigit s p 1+3≤s.size):
    evalCode nextStateCode ![p,u,s]=nextState s p u:=by
  let e:Args 3:=![p,u,s]
  have hq:evalTerm q0 e=stateDigit s p 0:=fieldS_exact _ _ _ _
  have hk0:evalTerm k0 e=stateDigit s p 1:=fieldS_exact _ _ _ _
  have hn:evalTerm n0 e=stateDigit s p 2:=fieldS_exact _ _ _ _
  have ht:evalTerm tg e=instrDigit s u 0:=instrField_exact _ _ _ _
  have hr:evalTerm r0 e=instrDigit s u 1:=instrField_exact _ _ _ _
  have ha:evalTerm r1 e=instrDigit s u 2:=instrField_exact _ _ _ _
  have hb:evalTerm r2 e=instrDigit s u 3:=instrField_exact _ _ _ _
  have hq1:evalTerm firstQ e=addRaw s (stateDigit s p 1) (stateDigit s p 0) (instrDigit s u 1):=by
    rw [firstQ,addRow_exact,hq,hk0,hr]
    · rfl
    · rw [hk0];exact hk
  change evalTerm (packTerms sw [newQ,newK,newN,tg,r0,r1,r2]) e=_
  rw [packTerms_exact]
  simp only [List.map_cons,List.map_nil]
  rw [newQ,newK,newN,chooseT_eval,chooseT_eval,chooseT_eval,extFlag,eqT_eval,ht,hq1,hr,ha,hb]
  change D2570.pack (radix s) [
    (if (if instrDigit s u 0=3 then 1 else 0)=0 then _ else evalTerm thirdQ e),
    (if (if instrDigit s u 0=3 then 1 else 0)=0 then evalTerm k0 e+1 else evalTerm k0 e+3),
    (if (if instrDigit s u 0=3 then 1 else 0)=0 then evalTerm n0 e else evalTerm n0 e+1),
    instrDigit s u 0,instrDigit s u 1,instrDigit s u 2,instrDigit s u 3]=_
  rw [hk0,hn]
  by_cases he':instrDigit s u 0=3
  · have hq3:evalTerm thirdQ e=
      addRaw s (stateDigit s p 1+2)
        (addRaw s (stateDigit s p 1+1)
          (addRaw s (stateDigit s p 1) (stateDigit s p 0) (instrDigit s u 1))
          (instrDigit s u 2)) (instrDigit s u 3):=by
      rw [thirdQ,addRow_exact,secondQ,addRow_exact,hq1,ha,hb]
      · rw [show evalTerm (add k0 two) e=evalTerm k0 e+2 from rfl,
          show evalTerm (succ k0) e=evalTerm k0 e+1 from rfl,hk0]
        rfl
      · change evalTerm k0 e+1≤s.size
        rw [hk0];have h:=he he';omega
      · change evalTerm k0 e+2≤s.size
        rw [hk0];have h:=he he';omega
    rw [hq3]
    simp [nextState,he',encodeState,radix,stateRadix]
  · simp [nextState,he',encodeState,radix,stateRadix]

#print axioms instr_exact
#print axioms nextStateCode_exact
end
end D2610
