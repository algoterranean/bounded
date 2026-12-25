import PaperIConventionalNativeFlag

/-! Combine the genuine physical left/right sweep coordinate equations
with the actual native work-array update. For every active legal row,
the entire transformed physical grid is exactly the new native grid.
No source configuration, transition or missing work cell is invented. -/
namespace PaperI.ConventionalTrack
open PaperI.Native
noncomputable section
set_option maxHeartbeats 1000000

theorem write_getD_total (xs : List Nat) (a : Nat) {i k : Nat}
    (hi:i<xs.length) :
    (xs.set i a).getD k 0=if k=i then a else xs.getD k 0 := by
  by_cases h:k=i
  · subst k
    simp [List.getD_eq_getElem?_getD,List.getElem?_set,hi]
  · simp [List.getD_eq_getElem?_getD,List.getElem?_set,Ne.symm h,h]

theorem work_after (F:Bits) (c:PaperI.Native.Config) (r:Row) (j:Fin 6) (hj:j≠0) :
    (applyRow .decision F c r).workCells.getD (j.val-1) [] =
      (c.workCells.getD (j.val-1) []).set (c.workHeads.getD (j.val-1) 0) (r.actions.getD (j.val-1) 0) := by
  have hj':j.val-1<5 := by have:=j.isLt;omega
  simp [applyRow,tapes,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range hj']

theorem native_full_payloads (F:Bits) (C:Code) (T i H:Nat) (c:PaperI.Native.Config)
    (h:Inv .decision (some C) F T i c) (hi:i≤T)
    (r:Row) (hr:r.dest≤C.q+1 ∧ r.actions.length=fields .decision ∧ ∀ a∈r.actions,a<3)
    (k:Nat) (hk:k<H+1) (j:Fin 6) :
    let A:=actualPlan r (expectedMem F c)
    let L:=actualLeft r (originMask c)
    (((fullGrid A L (nativeGrid F c H))[k]'(by rw [full_length,native_grid_length];exact hk)) j).value=
      (nativeColumn F (applyRow .decision F c r) k j).value := by
  dsimp only
  rw [payload_full (actualPlan r (expectedMem F c)) (actualLeft r (originMask c)) (nativeGrid F c H) k
    (by rwa [native_grid_length]) j,native_grid_at F c H k hk]
  by_cases hj:j=0
  · subst j
    simp [actualPlan,nativeColumn,nativeCell]
  · have hj':j.val-1<5:=by have:=j.isLt;omega
    let old:=c.workHeads.getD (j.val-1) 0
    let xs:=c.workCells.getD (j.val-1) []
    let a:=r.actions.getD (j.val-1) 0
    have hh:old ≤ i :=h.2.2.2.1 _ (getD_mem (by rw [h.2.2.1];exact hj'))
    have hxs:xs.length=T+1:=(h.2.2.2.2.2.1 _ (getD_mem (by rw [h.2.2.2.2.1];exact hj'))).1
    have hbound:old<xs.length:=by omega
    have ha:a<3:=valid_getD hr.2.2 _ _ (by decide)
    have hpost:=inv_applyRow h hr
    have hp:=cell_work_bound F C T (i+1) (applyRow .decision F c r) hpost j hj k
    have hpre:=cell_work_bound F C T i c h j hj k
    have hw:=work_after F c r j hj
    have hjb:decide (j≠0)=true:=decide_eq_true hj
    simp only [nativeColumn,actualPlan,hj,hjb,Bool.and_true,nativeHead,if_false]
    apply Fin.ext
    change (if decide (k=old) then (⟨a%4,Nat.mod_lt _ (by decide)⟩:Fin 4) else nativeCell F c k j).val = _
    rw [hp,hw]
    change _=(xs.set old a).getD k 0
    rw [write_getD_total xs a hbound]
    by_cases he:k=old
    · simp [he,Nat.mod_eq_of_lt (by omega : a<4)]
    · simpa [he,xs] using hpre

theorem slot_eq (x y : Slot) (hf:x.flag=y.flag) (hv:x.value=y.value) : x=y := by
  cases x; cases y; simp_all

theorem native_full_grid_exact (F:Bits) (C:Code) (T i H:Nat) (c:PaperI.Native.Config)
    (h:Inv .decision (some C) F T i c) (hi:i≤T) (hH:i≤H) (hF:F.length+1≤H)
    (r:Row) (hr:r.dest≤C.q+1 ∧ r.actions.length=fields .decision ∧ ∀ a∈r.actions,a<3) :
    fullGrid (actualPlan r (expectedMem F c)) (actualLeft r (originMask c)) (nativeGrid F c H)
      = nativeGrid F (applyRow .decision F c r) H := by
  apply List.ext_getElem
  · simp [full_length,native_grid_length]
  · intro k h1 h2
    have hk:k<H+1:=by simpa [full_length,native_grid_length] using h1
    rw [native_grid_at F (applyRow .decision F c r) H k hk]
    funext j
    apply slot_eq
    · exact native_full_flags F C T i H c h hH hF r hr.2.2 k hk j
    · exact native_full_payloads F C T i H c h hi r hr k hk j

theorem active_native_grid_exact (E F:Bits) (C:Code) (T i H:Nat) (c:PaperI.Native.Config)
    (hp:parseMarked .decision E=some C) (hs:c.state<C.q)
    (h:Inv .decision (some C) F T i c) (hi:i≤T) (hH:i≤H) (hF:F.length+1≤H) :
    let r:=rowFromMemory C c.state (expectedMem F c)
    fullGrid (actualPlan r (expectedMem F c)) (actualLeft r (originMask c)) (nativeGrid F c H)
      = nativeGrid F (step .decision (some C) F c) H := by
  dsimp only
  rw [actual_row_memory C F T i c h]
  simp only [step,hs,if_true]
  exact native_full_grid_exact F C T i H c h hi hH hF _ (actualRule_legal hp hs (inv_scanned h))

#print axioms write_getD_total
#print axioms work_after
#print axioms native_full_payloads
#print axioms slot_eq
#print axioms native_full_grid_exact
#print axioms active_native_grid_exact
end
end PaperI.ConventionalTrack
