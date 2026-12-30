import NativeGeneric2958
namespace A2958
open PNP.TM PNP.TM.SegmentScan PNP.TM.Tape
open PaperI.ConventionalTrack PaperI.Native
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 8000
theorem dyn_read_embed (C:Code) {M:Nat} (G:TM M) (s:Fin (C.q+2)) (hs:s.val<C.q) (o c:Carry)
    (a:Fin (Fintype.card ReadState)) (sym:Symbol) (b:Fin (Fintype.card ReadState))
    (h:(readMachine.transition a sym).nextState=.running b) :
    (nativeCaller C G).transition (oldIndex (B:=C.q+2) (M:=M) (readEmbed s o c a)) sym=
      ⟨.running (oldIndex (B:=C.q+2) (M:=M) (readEmbed s o c b)),(readMachine.transition a sym).write,(readMachine.transition a sym).move⟩ := by
  generalize he:packRead.symm a=z
  obtain ⟨m,j,p⟩:=z
  have ha:a=readState m j p:=(packRead.apply_symm_apply a).symm.trans (congrArg packRead he)
  subst a
  rw [readEmbed_exact,nativeCaller_old C G s m o c j p 0 (by decide)]
  rw [←readEmbed_exact,read_active_embed C s hs o c _ _ _ h]
  rfl

theorem dyn_back_embed (C:Code) {M:Nat} (G:TM M) (s:Fin (C.q+2)) (m:Mem) (o:Carry)
    (a:Fin (Fintype.card FwdState)) (sym:Symbol) (b:Fin (Fintype.card FwdState))
    (h:((backMachine zeroCarry).transition a sym).nextState=.running b) :
    (nativeCaller C G).transition (oldIndex (B:=C.q+2) (M:=M) (sweepEmbed s m o 1 a)) sym=
      ⟨.running (oldIndex (B:=C.q+2) (M:=M) (sweepEmbed s m o 1 b)),((backMachine zeroCarry).transition a sym).write,((backMachine zeroCarry).transition a sym).move⟩ := by
  generalize he:packFwd.symm a=z
  obtain ⟨c,j,p⟩:=z
  have ha:a=fwdState c j p:=(packFwd.apply_symm_apply a).symm.trans (congrArg packFwd he)
  subst a
  rw [sweepEmbed_exact,nativeCaller_old C G s m o c j p 1 (by decide)]
  rw [←sweepEmbed_exact,back_inactive_embed C s m o _ _ _ h]
  rfl

theorem dyn_forward_embed (C:Code) {M:Nat} (G:TM M) (s:Fin (C.q+2)) (m:Mem) (o:Carry)
    (a:Fin (Fintype.card FwdState)) (sym:Symbol) (b:Fin (Fintype.card FwdState))
    (h:((fwdMachine (actualPlan (rowFromMemory C s.val m) m)).transition a sym).nextState=.running b) :
    (nativeCaller C G).transition (oldIndex (B:=C.q+2) (M:=M) (sweepEmbed s m o 3 a)) sym=
      ⟨.running (oldIndex (B:=C.q+2) (M:=M) (sweepEmbed s m o 3 b)),((fwdMachine (actualPlan (rowFromMemory C s.val m) m)).transition a sym).write,((fwdMachine (actualPlan (rowFromMemory C s.val m) m)).transition a sym).move⟩ := by
  generalize he:packFwd.symm a=z
  obtain ⟨c,j,p⟩:=z
  have ha:a=fwdState c j p:=(packFwd.apply_symm_apply a).symm.trans (congrArg packFwd he)
  subst a
  rw [sweepEmbed_exact,nativeCaller_old C G s m o c j p 3 (by decide)]
  rw [←sweepEmbed_exact,forward_embed C s m o _ _ _ h]
  rfl

theorem dyn_backward_embed (C:Code) {M:Nat} (G:TM M) (s:Fin (C.q+2)) (m:Mem) (o:Carry)
    (a:Fin (Fintype.card FwdState)) (sym:Symbol) (b:Fin (Fintype.card FwdState))
    (h:((backMachine (actualLeft (rowFromMemory C s.val m) o)).transition a sym).nextState=.running b) :
    (nativeCaller C G).transition (oldIndex (B:=C.q+2) (M:=M) (sweepEmbed s m o 4 a)) sym=
      ⟨.running (oldIndex (B:=C.q+2) (M:=M) (sweepEmbed s m o 4 b)),((backMachine (actualLeft (rowFromMemory C s.val m) o)).transition a sym).write,((backMachine (actualLeft (rowFromMemory C s.val m) o)).transition a sym).move⟩ := by
  generalize he:packFwd.symm a=z
  obtain ⟨c,j,p⟩:=z
  have ha:a=fwdState c j p:=(packFwd.apply_symm_apply a).symm.trans (congrArg packFwd he)
  subst a
  rw [sweepEmbed_exact,nativeCaller_old C G s m o c j p 4 (by decide)]
  rw [←sweepEmbed_exact,backward_embed C s m o _ _ _ h]
  rfl


#print axioms dyn_read_embed
#print axioms dyn_back_embed
#print axioms dyn_forward_embed
#print axioms dyn_backward_embed
end
end A2958
