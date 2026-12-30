import Diagram
open PaperI.Native ATG.PaperII.Loader ATG.PaperII.FiniteDiagram1470
namespace Orbit1481
def digit (x i : Nat) : Bool := x.testBit i
def bits3 (x : Nat) : Bits := (List.range 3).map (digit x)
def firstF : Bits := ATG.PaperII.encodeCNF (([5,6,7] : List Nat).map fun x =>
    (List.range 3).map fun i => ⟨i, !digit x i⟩)
def decode (w : Bits) : Nat :=
    (if w[0]?.getD false then 1 else 0) +
    (if w[1]?.getD false then 2 else 0) +
    (if w[2]?.getD false then 4 else 0)
def f1 (A u : Nat) : Bool := u<4 && A.testBit (u/2)
def f2 (A B u : Nat) : Bool :=
    if 0<u && u<5 then
      let j := (u-1)/2
      let v := 2*j+1
      B.testBit j && !f1 A v && !f1 A (v+1)
    else false
def firstReply (u : Nat) : Reply := choose Hyes firstF 2 1 (bits3 u ++ [true])
def formula1 (A : Nat) (r : Reply) : Bits := if f1 A (decode r.assignment) then Fno else Ftaut
def formula2 (A B : Nat) (r : Reply) : Bits := if f2 A B (decode r.assignment) then Fno else Ftaut
def exampleCalls (A B u : Nat) : List Call :=
  let r := firstReply u
  let f := formula1 A r
  let g := formula2 A B r
  [⟨.literal firstF,.literal [],r⟩,
   ⟨.literal f,.literal [false],choose Hyes f 2 1 [false,true]⟩,
   ⟨.literal g,.literal [false,false],choose Hyes g 2 1 [false,true]⟩]
def actual (A B u : Nat) : Bool := verify (markedCode .decision Hyes) 2 (exampleCalls A B u)
def cases : List (Nat × Nat × Nat) := [(3,3,4),(3,3,0),(0,3,0),(0,3,4),(1,2,2)]
#eval cases.map fun (A,B,u) => (A,B,u,actual A B u, !f1 A u && !f2 A B u)
#eval (List.range 4).all fun A => (List.range 4).all fun B =>
  (List.range 5).any fun u => !f1 A u && !f2 A B u
end Orbit1481
