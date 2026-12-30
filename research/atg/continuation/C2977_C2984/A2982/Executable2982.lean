import Radix2982
import Conjugate2982
namespace A2982
open PNP.TM PaperI.Native PaperI.ConventionalTrack
open PNP.Intuitionistic.SATArithmetic.BlockMachine
open A2958
set_option maxHeartbeats 1200000

def StateCount (q:Nat):Nat:=(q+2)*K
def atState {q:Nat}(s:Fin (q+2))(m:Mem)(o c:Carry)(j:Fin 6)(p:Fin 4)(tag:Fin 6):Fin (StateCount q):=
  fullDigits q (s,m,o,c,j,p,tag)

def rowRunning {q:Nat}(s:Fin (q+2))(m:Mem)(o c:Carry)(j:Fin 6)(p:Fin 4)(tag:Fin 6)
    (a:Symbol)(d:Direction):Transition (StateCount q):=
  ⟨.running (atState s m o c j p tag),a,d⟩

-- Direct read microinstruction: all fields executable data, no Fintype.equivFin.
def readLocal {q:Nat}(s:Fin (q+2))(m:Mem)(o c:Carry)(j:Fin 6)(p:Fin 4)(a:Symbol):Transition (StateCount q):=
  if p=0 then
    match a with
    | .zero=>rowRunning s m o c j 1 0 a .right
    | .one=>rowRunning s m o c j 2 0 a .right
    | .mark=>if j=0 then rowRunning s m o c j 3 0 a .stay else ⟨.halted .reject,a,.stay⟩
    | .blank=>⟨.halted .reject,a,.stay⟩
  else if p=1 ∨ p=2 then
    rowRunning s (if p=2 then store m j (symbolCode a) else m) o c (advance j) 0 0 a .right
  else ⟨.halted .accept,a,.stay⟩

def fwdLocal {q:Nat}(s:Fin (q+2))(m:Mem)(o c:Carry)(j:Fin 6)(p:Fin 4)(tag:Fin 6)
    (A:ForwardPlan)(a:Symbol):Transition (StateCount q):=
  let flag (old:Bool):=rowRunning s m o (remember c j old) j (if old then 2 else 1) tag
     (bitToSymbol (outputFlag A c j old)) .right
  if p=0 then
    match a with
    | .zero=>flag false
    | .one=>flag true
    | .mark=>if j=0 then rowRunning s m o c j 3 tag a .stay else ⟨.halted .reject,a,.stay⟩
    | .blank=>⟨.halted .reject,a,.stay⟩
  else if p=1 ∨ p=2 then
    rowRunning s m o c (advance j) 0 tag (outputValue A j (p==2) a) .right
  else ⟨.halted .accept,a,.stay⟩

def backLocal {q:Nat}(s:Fin (q+2))(m:Mem)(o c:Carry)(j:Fin 6)(p:Fin 4)(tag:Fin 6)
    (L:Carry)(a:Symbol):Transition (StateCount q):=
  let flag (old:Bool):=rowRunning s m o (remember c j old) (retreat j) 0 tag
      (bitToSymbol (backFlag L c j old)) .left
  if p=0 then rowRunning s m o c j 1 tag a .left
  else if p=1 then
    match a with
    | .zero=>flag false
    | .one=>flag true
    | .mark=>if j=5 then rowRunning s m o c j 3 tag a .stay else ⟨.halted .reject,a,.stay⟩
    | .blank=>⟨.halted .reject,a,.stay⟩
  else ⟨.halted .accept,a,.stay⟩

def action (C:Code)(z:FullState C.q)(a:Symbol):Transition (StateCount C.q) :=
  let (s,m,o,c,j,p,tag):=z
  let r:=rowFromMemory C s.val m
  if tag=0 then
    if s.val≥C.q then ⟨.halted (if s.val=C.q then .accept else .reject),a,.stay⟩
    else if p=3 then rowRunning s m o zeroCarry 5 0 1 a .left
    else readLocal s m o c j p a
  else if tag=1 then
    if p=3 then rowRunning s m c zeroCarry 0 0 2 a .right
    else backLocal s m o c j p 1 zeroCarry a
  else if tag=2 then rowRunning s m o zeroCarry 0 0 3 a .right
  else if tag=3 then
    if p=3 then rowRunning s m o zeroCarry 5 0 4 a .left
    else fwdLocal s m o c j p 3 (actualPlan r m) a
  else if tag=4 then
    if p=3 then rowRunning (nextSource C s m) zeroMem zeroCarry zeroCarry 0 0 5 a .right
    else backLocal s m o c j p 4 (actualLeft r o) a
  else rowRunning s zeroMem zeroCarry zeroCarry 0 0 0 a .right

def radixMachine (C:Code):TM (StateCount C.q):=
  ⟨fun q a=>action C ((fullDigits C.q).symm q) a,atState ⟨0,by omega⟩ zeroMem zeroCarry zeroCarry 0 0 0⟩


end A2982
