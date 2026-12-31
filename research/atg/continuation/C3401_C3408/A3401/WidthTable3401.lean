import WrapDispatch3369
namespace ATG.PAResearch.A3401
open ATG.PAResearch.A3369
set_option maxRecDepth 15000
set_option maxHeartbeats 8000000

-- Exact local width phase of the literal finite rectangle. State =
-- 2^partialBits + partialValue for 1..7; 8 back, 9 end.
def widthTag(s a v:Nat):Nat:=
  if s=8 then if v=2 then 1 else 8
  else if s=9 then if v=1 then 9 else if v=0 then 10 else 69
  else if a=3 then if s=1 then 9 else 69
  else if a=0 then 69
  else if s<4 then 2*s+(a-1)
  else if 2*(s-4)+(a-1)=4 then 1 else 8

def widthActs(s a w v:Nat):List Nat:=
  if s=8 then [w,v,1,1,if v=2 then 2 else 0,0]
  else if s=9 then if v=1 then [w,v,1,1,2,0] else if v=0 then [w,2,1,1,2,0] else [w,v,1,1,1,0]
  else if a=0 ∨ a=3 then [w,v,1,1,1,0]
  else if s<4 then [w,v,2,1,1,0]
  else if 2*(s-4)+(a-1)=4 then [w,1,2,1,2,0] else [w,v,2,1,0,0]

def widthOrdinal(s a w v:Nat):Nat:=36*s+9*a+3*w+v

theorem widthTableExact : ∀s:Fin 10, ∀a:Fin 4, ∀w v:Fin 3, 0<s.val→
    staticTag (widthOrdinal s.val a.val w.val v.val)=widthTag s.val a.val v.val∧
    ∀j:Fin 6,staticAction (widthOrdinal s.val a.val w.val v.val) j.val=(widthActs s.val a.val w.val v.val)[j.val]?.getD 0:=by decide

#print axioms widthTableExact
end ATG.PAResearch.A3401
