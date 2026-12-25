import PaperIIPCMSearchTwin

/-! Arbitrary genuine native search table decoding. Exact row and action
reconstruction for all 36 scanned configurations per live state. -/
namespace ATG.PaperII.PCMSearchDecode
open PaperI.Native PCMSearchTwin PCMClocked
open ATG.PaperII.Loader

def rawRow (C : Code) (s a w v : Nat) : Row :=
  C.rows.getD (s*36+(a*9+w*3+v)) ⟨0,[]⟩

def act (C : Code) (s a w v : Nat) : Action :=
  let r:=rawRow C s a w v
  ⟨r.dest,r.actions.getD 2 0,r.actions.getD 0 0,r.actions.getD 3 0,
    r.actions.getD 1 0,r.actions.getD 4 0,r.actions.getD 5 0⟩

theorem raw_legal (C : Code) (hC:Legal .search C)
    (s a w v : Nat) (hs:s<C.q) (ha:a<4) (hw:w<3) (hv:v<3) :
    let r:=rawRow C s a w v
    r.dest≤C.q+1 ∧ r.actions.length=6 ∧ ∀ u∈r.actions,u<3 := by
  have hi:s*36+(a*9+w*3+v)<C.rows.length := by
    rw [hC.2.1,search_scans];omega
  have hm:rawRow C s a w v∈C.rows := by
    unfold rawRow
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi];simp
  have h:= (rowOK_iff .search C.q _).mp (hC.2.2 _ hm)
  simpa [fields,tapes] using h

def decode (C : Code) (hC:Legal .search C) : PCMSearchTwin.Spec where
  q:=C.q
  action:=act C
  pos:=hC.1
  legal:=by
    intro s a w v hs ha hw hv
    obtain ⟨hd,hl,hall⟩:=raw_legal C hC s a w v hs ha hw hv
    have hb : ∀ i<6,(rawRow C s a w v).actions.getD i 0<3 := by
      intro i hi
      exact hall _ (PaperI.Native.getD_mem (by omega : i<(rawRow C s a w v).actions.length))
    exact ⟨hd,hb 2 (by decide),hb 0 (by decide),hb 3 (by decide),hb 1 (by decide),hb 4 (by decide),hb 5 (by decide)⟩

theorem row_exact (C : Code) (hC:Legal .search C) (s a w v : Nat)
    (hs:s<C.q) (ha:a<4) (hw:w<3) (hv:v<3) :
    row (decode C hC) s a w v=rawRow C s a w v := by
  have hl:(rawRow C s a w v).actions.length=6 :=
    (raw_legal C hC s a w v hs ha hw hv).2.1
  let r:=rawRow C s a w v
  change ⟨r.dest,[r.actions.getD 0 0,r.actions.getD 1 0,r.actions.getD 2 0,
    r.actions.getD 3 0,r.actions.getD 4 0,r.actions.getD 5 0]⟩=r
  have he : [r.actions.getD 0 0,r.actions.getD 1 0,r.actions.getD 2 0,
    r.actions.getD 3 0,r.actions.getD 4 0,r.actions.getD 5 0]=r.actions := by
    apply List.ext_getElem
    · exact hl.symm
    · intro i hi hi'
      simp only [List.length_cons,List.length_nil] at hi
      have hi0 : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by omega
      rcases hi0 with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi']
  rw [he]

theorem code_exact (C : Code) (hC:Legal .search C) : code (decode C hC)=C := by
  cases C with
  | mk q rows =>
    have hl:rows.length=q*36:=by have:=hC.2.1;simpa [search_scans] using this
    change Code.mk q _=Code.mk q rows
    apply congrArg (Code.mk q)
    apply List.ext_getElem
    · simp [decode,hl]
    · intro j hj hj'
      have hjq:j<q*36:=by omega
      have hs:j/36<q:=by omega
      have hj'':j<(List.range (q*36)).length:=by simp;omega
      change ((List.range (q*36)).map (fun j=>row (decode ⟨q,rows⟩ hC) (j/36) (j%36/9) (j%9/3) (j%3)))[j]=rows[j]
      simp only [List.getElem_map,List.getElem_range]
      rw [row_exact _ _ _ _ _ _ hs (by omega) (by omega) (by omega)]
      unfold rawRow
      change rows.getD (j/36*36+(j%36/9*9+j%9/3*3+j%3)) _=_
      have he:j/36*36+(j%36/9*9+j%9/3*3+j%3)=j:=by omega
      rw [he,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj'];rfl

theorem parsed_legal {E : Word} {C : Code} (h:parseMarked .search E=some C) :
    Legal .search C := by
  obtain ⟨body,he,hq,hl,hr,ha⟩:=parseMarked_exact h
  exact ⟨hq,(parseMarked_rows h).1,ha⟩

theorem decode_value {r : PCMEnum.Routine} {C : Code} (h:parseMarked .search r.code=some C) (F : Word) :
    searchValue (routine (decode C (parsed_legal h)) r.degreeWord.length) (mark F)=
      searchValue r (mark F) := by
  have hc:=code_exact C (parsed_legal h)
  have hp:=serialize_exact .search (code (decode C (parsed_legal h))) (code_legal _)
  rw [hc] at hp
  simp [searchValue,actualLast,routine,hp,h,unmark_mark,PCMEnum.Routine.degree,hc,Bind.bind,Option.bind]

#print axioms raw_legal
#print axioms row_exact
#print axioms code_exact
#print axioms parsed_legal
#print axioms decode_value
end ATG.PaperII.PCMSearchDecode
