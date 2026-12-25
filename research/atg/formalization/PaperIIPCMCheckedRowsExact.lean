import PaperIIPCMNativeCert
set_option maxHeartbeats 1200000
namespace ATG.PaperII.PCMCheckedRowsExact
open PaperI.Native PCMNativeCert

/-- Exact old checker, at already established literal legal code,
marked input, and parsed flat trace. No clock or terminal condition
is imposed yet. Every rank, decoded row and actual chronology is needed. -/
theorem checkedRows_data_iff (k:Kind) (E F:Word) (c:Cert) (C:Code) (raw:Word)
    (R:List Word) (W:List WireRow) (Z:List Config)
    (hp:parseMarked k E=some C) (hf:unmark F=some raw)
    (hu:unpackTrace k C.q raw.length (tau c) c.trace=some (R,W)):
    checkedRows k E F c=some (C,Z) ↔
      checkRank C.q R=true ∧ decodeList (decodeWire k C.q raw.length (tau c)) W=some Z ∧
      RowsSem k (some C) raw (tau c) Z := by
  have hm:traceMachine k E=some C:=traceMachine_valid hp
  have hcheck:checkWireTrace k E F (tau c) R W=true ↔
      checkRank C.q R=true ∧ ∃ X,decodeList (decodeWire k C.q raw.length (tau c)) W=some X ∧
      RowsSem k (some C) raw (tau c) X := by
    rw [wireTrace_exact hf,hm]
    simp only [codeQ,checkRank_exact]
  unfold checkedRows
  simp only [hp,hf,hu,Bind.bind,Option.bind]
  by_cases hc:checkWireTrace k E F (tau c) R W=true
  · obtain ⟨hr,X,hX,hsem⟩:=hcheck.mp hc
    simp only [hc,if_true,hX,Option.some.injEq,Prod.mk.injEq,true_and,hr]
    constructor
    · intro h;subst Z;exact ⟨rfl,hsem⟩
    · rintro ⟨h,_⟩;exact h
  · have hn:¬(checkRank C.q R=true ∧ ∃ X,decodeList (decodeWire k C.q raw.length (tau c)) W=some X ∧
      RowsSem k (some C) raw (tau c) X):=fun h=>hc (hcheck.mpr h)
    simp only [hc,if_false,reduceCtorEq,false_iff]
    rintro ⟨hr,hz,hsem⟩
    exact hn ⟨hr,Z,hz,hsem⟩

/-- Exact returned original code and original decoded configuration
list; the witnesses are actual parsed rank/wire lists, not abstract
trace choices. -/
theorem checkedRows_exact (k:Kind) (E F:Word) (c:Cert) (C:Code) (Z:List Config):
    checkedRows k E F c=some (C,Z) ↔
      parseMarked k E=some C ∧ ∃ raw R W,
      unmark F=some raw ∧ unpackTrace k C.q raw.length (tau c) c.trace=some (R,W) ∧
      checkRank C.q R=true ∧ decodeList (decodeWire k C.q raw.length (tau c)) W=some Z ∧
      RowsSem k (some C) raw (tau c) Z := by
  constructor
  · intro h
    obtain ⟨hp,raw,hf,hsem⟩:=checkedRows_sound h
    cases hu:unpackTrace k C.q raw.length (tau c) c.trace with
    | none=>simp [checkedRows,hp,hf,hu,Bind.bind,Option.bind] at h
    | some p=>
      obtain ⟨R,W⟩:=p
      obtain ⟨hr,hz,_⟩:=(checkedRows_data_iff _ _ _ _ _ _ _ _ _ hp hf hu).mp h
      exact ⟨hp,raw,R,W,hf,hu,hr,hz,hsem⟩
  · rintro ⟨hp,raw,R,W,hf,hu,hr,hz,hsem⟩
    exact (checkedRows_data_iff _ _ _ _ _ _ _ _ _ hp hf hu).mpr ⟨hr,hz,hsem⟩

/-- Same statement with the actual return type's isSome predicate.
This is the interface for the native outer parser and aggregate. -/
theorem checkedRows_some_iff (k:Kind) (E F:Word) (c:Cert):
    (checkedRows k E F c).isSome=true ↔
      ∃ C raw R W Z,parseMarked k E=some C ∧ unmark F=some raw ∧
      unpackTrace k C.q raw.length (tau c) c.trace=some (R,W) ∧ checkRank C.q R=true ∧
      decodeList (decodeWire k C.q raw.length (tau c)) W=some Z ∧ RowsSem k (some C) raw (tau c) Z := by
  constructor
  · intro h
    obtain ⟨p,hp⟩:=Option.isSome_iff_exists.mp h
    obtain ⟨C,Z⟩:=p
    obtain ⟨hc,raw,R,W,hf,hu,hr,hz,hsem⟩:=(checkedRows_exact _ _ _ _ _ _).mp hp
    exact ⟨C,raw,R,W,Z,hc,hf,hu,hr,hz,hsem⟩
  · rintro ⟨C,raw,R,W,Z,hc,hf,hu,hr,hz,hsem⟩
    apply Option.isSome_iff_exists.mpr
    exact ⟨(C,Z),(checkedRows_exact _ _ _ _ _ _).mpr ⟨hc,raw,R,W,hf,hu,hr,hz,hsem⟩⟩

theorem checkedRows_some_data_iff (k:Kind) (E F:Word) (c:Cert) (C:Code) (raw:Word)
    (R:List Word) (W:List WireRow)
    (hp:parseMarked k E=some C) (hf:unmark F=some raw)
    (hu:unpackTrace k C.q raw.length (tau c) c.trace=some (R,W)):
    (checkedRows k E F c).isSome=true ↔
      checkRank C.q R=true ∧ ∃ Z,decodeList (decodeWire k C.q raw.length (tau c)) W=some Z ∧
      RowsSem k (some C) raw (tau c) Z := by
  constructor
  · intro h
    obtain ⟨C',raw',R',W',Z,hp',hf',hu',hr,hz,hsem⟩:=(checkedRows_some_iff _ _ _ _).mp h
    have he:C'=C:=Option.some.inj (hp'.symm.trans hp)
    subst C'
    have he:raw'=raw:=Option.some.inj (hf'.symm.trans hf)
    subst raw'
    have he:(R',W')=(R,W):=Option.some.inj (hu'.symm.trans hu)
    obtain ⟨rfl,rfl⟩:=Prod.mk.inj he
    exact ⟨hr,Z,hz,hsem⟩
  · rintro ⟨hr,Z,hz,hsem⟩
    exact (checkedRows_some_iff _ _ _ _).mpr ⟨C,raw,R,W,Z,hp,hf,hu,hr,hz,hsem⟩

/-- The returned decoded chronological list is the unique genuine
actual native run, including any already-frozen terminal rows. -/
theorem checkedRows_actual {k E F c C Z raw}
    (h:checkedRows k E F c=some (C,Z)) (hf:unmark F=some raw):
    Z=makeChain (step k (some C) raw) (initial k (some C) (tau c)) (tau c) := by
  obtain ⟨hp,raw',hf',hsem⟩:=checkedRows_sound h
  have he:raw'=raw:=Option.some.inj (hf'.symm.trans hf)
  subst raw'
  exact chain_unique _ hsem.2.2 (makeChain_valid _ _ _)
    (hsem.2.1.trans (makeChain_head _ _ _).symm) (hsem.1.trans (makeChain_length _ _ _).symm)

/-- Negative outer front cases are rejected before any clock logic. -/
theorem checkedRows_bad_code (k:Kind) (E F:Word) (c:Cert) (h:parseMarked k E=none):
    checkedRows k E F c=none := by simp [checkedRows,h,Bind.bind,Option.bind]

theorem checkedRows_bad_mark (k:Kind) (E F:Word) (c:Cert) (h:unmark F=none):
    checkedRows k E F c=none := by
  cases hp:parseMarked k E <;> simp [checkedRows,hp,h,Bind.bind,Option.bind]

theorem checkedRows_bad_trace (k:Kind) (E F:Word) (c:Cert) (C:Code) (raw:Word)
    (hp:parseMarked k E=some C) (hf:unmark F=some raw)
    (hu:unpackTrace k C.q raw.length (tau c) c.trace=none):
    checkedRows k E F c=none := by simp [checkedRows,hp,hf,hu,Bind.bind,Option.bind]

end ATG.PaperII.PCMCheckedRowsExact

#print axioms ATG.PaperII.PCMCheckedRowsExact.checkedRows_data_iff
#print axioms ATG.PaperII.PCMCheckedRowsExact.checkedRows_exact
#print axioms ATG.PaperII.PCMCheckedRowsExact.checkedRows_some_iff
#print axioms ATG.PaperII.PCMCheckedRowsExact.checkedRows_some_data_iff
#print axioms ATG.PaperII.PCMCheckedRowsExact.checkedRows_actual
#print axioms ATG.PaperII.PCMCheckedRowsExact.checkedRows_bad_code
#print axioms ATG.PaperII.PCMCheckedRowsExact.checkedRows_bad_mark
#print axioms ATG.PaperII.PCMCheckedRowsExact.checkedRows_bad_trace
