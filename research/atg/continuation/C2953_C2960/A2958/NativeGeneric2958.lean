import GenericDispatcher2958
import PaperIConventionalPreparedTrace
namespace A2958
open PNP.TM
open PaperI.ConventionalTrack PaperI.Native
noncomputable section
set_option maxHeartbeats 500000
set_option maxRecDepth 3000

def nativeExit (C:Code) (x:Fin (Fintype.card (FullState C.q))) :
    Option (Fin (C.q+2)) :=
  let (s,m,o,c,j,p,tag):=(packFull C.q).symm x
  if tag=5 then some s else none

theorem nativeExit_exact (C:Code) (s:Fin (C.q+2)) (m:Mem) (o c:Carry)
    (j:Fin 6) (p:Fin 4) (tag:Fin 6) :
    nativeExit C (fullState s m o c j p tag)=if tag=5 then some s else none := by
  unfold nativeExit fullState
  rw [(packFull C.q).symm_apply_apply (s,m,o,c,j,p,tag)]

def nativeCaller (C:Code) {M:Nat} (G:TM M) :=
  combine (fullMachine C) G (nativeExit C) (readyState C)

theorem nativeCaller_old (C:Code) {M:Nat} (G:TM M) (s:Fin (C.q+2))
    (m:Mem) (o c:Carry) (j:Fin 6) (p:Fin 4) (tag:Fin 6) (ht:tag≠5) (a:Symbol) :
    (nativeCaller C G).transition (oldIndex (B:=C.q+2) (M:=M) (fullState s m o c j p tag)) a =
     liftOld (B:=C.q+2) (M:=M) ((fullMachine C).transition (fullState s m o c j p tag) a) := by
  apply combine_old
  rw [nativeExit_exact,if_neg ht]

theorem nativeCaller_enter (C:Code) {M:Nat} (G:TM M) (s:Fin (C.q+2))
    (m:Mem) (o c:Carry) (j:Fin 6) (p:Fin 4) (a:Symbol) :
    (nativeCaller C G).transition (oldIndex (B:=C.q+2) (M:=M) (fullState s m o c j p 5)) a =
     ⟨.running (growIndex (A:=Fintype.card (FullState C.q)) s G.start),a,.right⟩ := by
  apply combine_enter
  rw [nativeExit_exact,if_pos rfl]

#print axioms nativeExit_exact
#print axioms nativeCaller_old
#print axioms nativeCaller_enter
end
end A2958
