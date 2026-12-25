import GuardedUpperStrict
import PaperITransitionProof

namespace ATG.GuardedResourcePrograms
open PaperI.Native PaperI.NativeFormula PaperI.TransitionProof ATG.GuardedPrefixTruthTable
open ATG.GuardedGateCompiler
noncomputable section

theorem rankRows_unique_literal {q : Nat} {R : List Bits}
    (h : RankOK q (width q) R) : R=rankRows q := by
  have h' := rankRows_ok q
  apply List.ext_get (h.1.trans h'.1.symm)
  intro i hi hi'
  have hl : i<q+2 := by rw [←h.1]; exact hi
  have h1 := h.2.1 i hl
  have h2 := h'.2.1 i hl
  have he : R.getD i []=(rankRows q).getD i [] := by
    apply beValue_injective (h1.1.trans h2.1.symm)
    exact h1.2.trans h2.2.symm
  simpa [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hi'] using he

/-- Actual supplied packed checker uniquely determines the complete physical word. -/
theorem checked_word_unique {k : Kind} {E F w : Bits} {C : Code} {T : Nat}
    (hp : parseMarked k E=some C)
    (hw : checkPackedTrace k E (mark F) T w=true) :
    w=actualWord k C F T := by
  obtain ⟨R,Z,hgood,he,hwire⟩ := (checkPacked_exact (unmark_mark F)).mp hw
  have h := (wireTrace_exact (unmark_mark F)).mp hwire
  rw [traceMachine_valid hp] at h he
  change RankOK C.q (width C.q) R ∧ _ at h
  obtain ⟨hR,cs,hdec,hsem⟩ := h
  have hCs := (checkRows_exact _ _ _ _ _).mpr hsem
  have hcanonical := (checkRows_exact k (some C) F T _).mpr
    ⟨makeChain_length _ _ _,makeChain_head _ _ _,makeChain_valid _ _ _⟩
  have huniq := checkRows_unique hCs hcanonical
  have hZ : Z=cs.map (encodeWire k C.q F.length T) :=
    decodeList_canonical (fun _ _ h=>decodeWire_canonical h) hdec
  rw [he,rankRows_unique_literal hR,hZ,huniq]
  rfl

theorem checked_guarded_word {E F w : Bits} {C : Code} {T H : Nat}
    (hp : parseMarked .search E=some C) (hT : T≤H)
    (hw : checkPackedTrace .search E (mark F) T w=true) :
    w=guardedWord E H T (mark F) := by
  rw [checked_word_unique hp hw]
  simp [guardedWord,hT,hp,unmark_mark]

#print axioms rankRows_unique_literal
#print axioms checked_word_unique
#print axioms checked_guarded_word
end
end ATG.GuardedResourcePrograms
