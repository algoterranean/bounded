namespace D2170Controls
open ATG.BinaryPVFormation ATG.G2036 D2154 D2162 D2170 D2138Controls
def predNum (q : Nat) := eagerTerm (predV (.var 0 : Term 1)) #[q]
def onesNum (q : Nat) := eagerTerm (onesOf (.var 0 : Term 1)) #[q]
def markNum (q : Nat) := eagerTerm (markedDegree (.var 0 : Term 1)) #[q]
def capNum (q a B : Nat) := eagerCode cappedCode #[q,a,B]
def newNum (k r q l : Nat) :=
  eagerTerm (newMarked k (.var 0 : Term 3) (.var 1) (.var 2)) #[r,q,l]
def unmarkNum (k r q l : Nat) :=
  eagerTerm (newCarrier k (.var 0 : Term 3) (.var 1) (.var 2)) #[r,q,l]
#eval (((List.range 64).all fun q=> predNum q == q-1),64)
#eval (((List.range 32).all fun q=>
  onesNum q == 2^q.size-1 && markNum q == 2^(q.size+1)-1 &&
  (markNum q).size==q.size+1 && markNum q/2==onesNum q),32)
#eval (((List.range 8).all fun q=> (List.range 3).all fun a=> (List.range 5).all fun B=>
  capNum (markNum q/2) a B==capNum q a B),120)
#eval (((List.range 2).all fun k0=> (List.range 2).all fun r=> (List.range 3).all fun q0=>
  (List.range 2).all fun l=>
    let k:=k0+1; let q:=q0+1
    let m:=newNum k r q l
    let d:=k*(q.size+r.size+l.size+3)
    m.size==d+1 && m==2^(d+1)-1 &&
    capNum (m/2) 3 11 == capNum (unmarkNum k r q l) 3 11),24)
-- Actual ROOT2151 measured fixture: degree 18, elapsed 365. The old input
-- source/target degrees and budget L each have one raw unary bit.
#eval let m:=newNum 3 1 1 1
  (m,m.size,m/2,capNum (m/2) 4 365,eagerCode D2034.paidCode #[m/2,4,365])
end D2170Controls
