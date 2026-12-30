import Executable2982
import Code2966
namespace A2982
open PNP.TM PaperI.Native PaperI.ConventionalTrack A2958 A2966
open ATG.PaperII (Word)
open ATG.PaperII.Loader

def radixExit (C:Code)(x:Fin (StateCount C.q)):Option (Fin (C.q+2)):=
  let (s,_,_,_,_,_,tag):=(fullDigits C.q).symm x
  if tag=5 then some s else none
def radixReady (C:Code)(s:Fin (C.q+2)):Fin (StateCount C.q):=
  atState s zeroMem zeroCarry zeroCarry 0 0 0
def radixCaller (C:Code){m:Nat}(G:TM m):=
  combine (radixMachine C) G (radixExit C) (radixReady C)
-- Fixed prelude P and growth G are actual finite dense tables supplied as
-- constants. Their source count does not depend on q, degree, or query.
def compile (E:Word){p m:Nat}(P:TM p)(G:TM m):Word:=
  match parseMarked .decision E with
  | none=>[]
  | some C=>serialize (PNP.TM.seq P (radixCaller C G))

theorem exit_exact (C:Code)(s:Fin (C.q+2))(m:Mem)(o c:Carry)(j:Fin 6)(p:Fin 4)(tag:Fin 6):
    radixExit C (atState s m o c j p tag)=if tag=5 then some s else none:=by
  simp [radixExit,atState]

theorem compile_parse (C:Code)(h:parseMarked .decision (markedCode .decision C)=some C)
    {p m:Nat}(P:TM p)(G:TM m):
    parse (compile (markedCode .decision C) P G)=
      some ⟨_,PNP.TM.seq P (radixCaller C G)⟩:=by
  simp [compile,h,serialize_parse]

#print axioms exit_exact
#print axioms compile_parse
end A2982
