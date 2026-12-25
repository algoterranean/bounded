import PaperIIControllerNormalizeTranslate1066
/-! Physical actions and entire translated live normalized row. -/
set_option maxHeartbeats 550000
namespace ATG.PaperII.ControllerNormalizeTranslate1066
open PaperI.Native PCMKernelClosure PCMRecordFields PCMRecordCompose PCMRecordLocal ConePack Loader

theorem actions_exact (C:Code)(x:Word)(h:Nat)(r:Row)(hr:rowOK .search C.q r=true):
    actionBits (input C x h r)=blocks (beBits 2) (NormalizedSearch.translatedActions r):=by
  obtain ⟨hD,hL,hA⟩:=(rowOK_iff .search C.q r).mp hr
  have h6:r.actions.length=6:=by simpa [fields,tapes] using hL
  have h0:=action_exact C x h r 0 (by omega)
  have h1:=action_exact C x h r 1 (by omega)
  have h3:=action_exact C x h r 3 (by omega)
  have h4:=action_exact C x h r 4 (by omega)
  have h5:=action_exact C x h r 5 (by omega)
  have h3':r.actions.getD 3 1=r.actions.getD 3 0:=by
    simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by omega:3<r.actions.length)]
  have h4':r.actions.getD 4 1=r.actions.getD 4 0:=by
    simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by omega:4<r.actions.length)]
  have h5b:r.actions.getD 5 0<3:=by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by omega:5<r.actions.length)]
    exact hA _ (List.getElem_mem (by omega))
  have ho:outMove (input C x h r)=beBits 2 (NormalizedSearch.outMove r):=by
    rw [outMove,h5]
    unfold NormalizedSearch.outMove
    rcases show r.actions.getD 5 0=0∨r.actions.getD 5 0=1∨r.actions.getD 5 0=2 by omega with e|e|e <;> rw [e] <;> decide
  unfold actionBits acts packFields
  simp only [List.map_cons,List.map_nil,bit,h5,h0,h1,h3,h4,ho]
  rw [PCMFlattenFull.flatten_encoded]
  unfold NormalizedSearch.translatedActions
  rw [h3',h4']
  rfl

theorem translatedRow_exact (C:Code)(x:Word)(h:Nat)(r:Row)(hh:h≤x.length+1)(hr:rowOK .search C.q r=true):
    translatedRow (input C x h r)=rowBits .decision (NormalizedSearch.q C x) (NormalizedSearch.translate C x h r):=by
  rw [translatedRow,add,destBits_exact _ _ _ _ hh hr,actions_exact _ _ _ _ hr]
  rfl

#print axioms actions_exact
#print axioms translatedRow_exact
end ATG.PaperII.ControllerNormalizeTranslate1066
