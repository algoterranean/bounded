import NativeRosterRun
namespace ATG.PaperII.BatchModel.NativeRoster
open PaperI.Native ATG.PaperII.Loader
open ATG.PaperII.BatchModel (Raw Pack Row Checker ValidPack val HullSAT Rep PackClosure GlobalSafety SearchClosure Unbounded mask_correct Recipe)

def yesRaws (p : Pack) : List Raw := (p.rows.filter (fun r=>r.bit)).map Row.raw

theorem mem_yes (p : Pack) (F : Raw) :
    F ∈ yesRaws p ↔ ∃ r ∈ p.rows, r.bit = true ∧ r.raw=F := by
  simp [yesRaws,List.mem_map,List.mem_filter]
  constructor
  · rintro ⟨r,⟨hr,hb⟩,he⟩; exact ⟨r,hr,hb,he⟩
  · rintro ⟨r,hr,hb,he⟩; exact ⟨r,⟨hr,hb⟩,he⟩

def packCode (p : Pack) : Code := code (yesRaws p)

theorem packCode_legal (p : Pack) : Legal .decision (packCode p) := code_legal _

theorem packCode_parses (p : Pack) :
    parseMarked .decision (markedCode .decision (packCode p)) = some (packCode p) :=
  serialize_exact _ _ (packCode_legal p)

/-- Genuine ordinary native code, independent of the query, with a
full first-terminal chronological record and degree-ONE clock. -/
theorem literal_decision_term (L : List Raw) (F : Raw) :
    ∃ T Z W, Term (code L) F 1 T Z W ∧
      (Z.getD T (initial .decision (some (code L)) T)).state =
        if F∈L then (code L).q else (code L).q+1 := by
  by_cases h : F ∈ L
  · obtain ⟨hh,hstate⟩:=yes_history L F h
    obtain ⟨W,hterm⟩:=(term_clock_exact (code L) F 1 (F.length+2) _
      ).mpr ⟨by omega,hh,by simp⟩
    exact ⟨_,_,W,hterm,by simpa [h] using hstate⟩
  · obtain ⟨T,hT,hh,hstate⟩:=no_history L F h
    obtain ⟨W,hterm⟩:=(term_clock_exact (code L) F 1 T _
      ).mpr ⟨by omega,hh,by simpa using hT⟩
    exact ⟨_,_,W,hterm,by simpa [h] using hstate⟩

theorem packCode_yes_correct (R : Checker) (m : Nat) (L : List Raw) (p : Pack)
    (hp : ValidPack R m L p) (F : Raw) (hf : F∈yesRaws p) :
    ∃ w, val F w = true := by
  obtain ⟨r,hr,hb,he⟩:=(mem_yes p F).mp hf
  exact ⟨r.witness,he ▸ hp.2.2.1 r hr hb⟩

/-- Real machine terms for every literal input independently of the
validity of the generated pack. Validity is needed for sound labels. -/
theorem packCode_term (p : Pack) (F : Raw) :
    ∃ T Z W, Term (packCode p) F 1 T Z W ∧
      (Z.getD T (initial .decision (some (packCode p)) T)).state =
        if F∈yesRaws p then (packCode p).q else (packCode p).q+1 :=
  literal_decision_term (yesRaws p) F

/-- The historical physical query is the unmarked body. Distinguish
the actual marked raw CNF roster from the tape word. -/
def strippedYes (p : Pack) : List Raw := (yesRaws p).filterMap unmark

theorem stripped_membership (p : Pack) (F : Raw) :
    F ∈ strippedYes p ↔ mark F ∈ yesRaws p := by
  constructor
  · intro h
    obtain ⟨w,hw,he⟩:=List.mem_filterMap.mp h
    exact unmark_exact he ▸ hw
  · intro h
    exact List.mem_filterMap.mpr ⟨_,h,unmark_mark F⟩

def markedPackCode (p : Pack) : Code := code (strippedYes p)

theorem marked_pack_term (p : Pack) (F : Raw) :
    ∃ T Z W, Term (markedPackCode p) F 1 T Z W ∧
      (Z.getD T (initial .decision (some (markedPackCode p)) T)).state =
        if mark F∈yesRaws p then (markedPackCode p).q else (markedPackCode p).q+1 := by
  obtain ⟨T,Z,W,hterm,hstate⟩:=literal_decision_term (strippedYes p) F
  exact ⟨T,Z,W,hterm,by simpa [markedPackCode,stripped_membership] using hstate⟩

/-- Exact historical packed trace and packed clock encoders. This is
an actual physical check, not merely the existence of an abstract trace. -/
theorem marked_pack_packed (p : Pack) (F : Raw) :
    let C := markedPackCode p
    ∃ T Z W record clock,
      Term C F 1 T Z W ∧
      checkPackedTrace .decision (markedCode .decision C) (mark F) T record = true ∧
      checkPackedClock (F.length+2) T 1 clock = true ∧
      (Z.getD T (initial .decision (some C) T)).state =
        if mark F∈yesRaws p then C.q else C.q+1 := by
  obtain ⟨T,Z,W,ht,hs⟩ := marked_pack_term p F
  let C:=markedPackCode p
  have hp : parseMarked .decision (markedCode .decision C)=some C :=
    serialize_exact _ _ (code_legal _)
  have hz := (checkRows_exact .decision (some C) F T Z).mpr ht.2.1.1
  have hc:=checked_packed_roundtrip_valid hp hz
  have htpos:=ht.2.1.2.1
  have hb := (term_clock_exact C F 1 T Z).mp ⟨W,ht⟩
  obtain ⟨clock,hclock⟩:=packedClock_exists (by omega : 1≤F.length+2)
    (by omega : 1≤T) hb.2.2
  exact ⟨T,Z,W,_,clock,ht,hc,hclock,hs⟩

#print axioms stripped_membership
#print axioms marked_pack_term
#print axioms marked_pack_packed
#print axioms mem_yes
#print axioms packCode_legal
#print axioms packCode_parses
#print axioms literal_decision_term
#print axioms packCode_yes_correct
#print axioms packCode_term
end ATG.PaperII.BatchModel.NativeRoster
