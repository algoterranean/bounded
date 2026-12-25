import PaperIILiteralVPVSourceHull
/-! Exact marker bridge from arbitrary raw source words to canonical
Cook--Nguyen finite-set strings, without conflating raw zero padding
with canonical string equality. -/
namespace ATG.PaperII.MarkedTypedBridge
open PaperI.Native ATG.PaperII ATG.PaperII.SourceModel ATG.PaperII.SaturatedSourceHull
open ATG.PaperII.LiteralVPVSourceHull
open ATG.GrammarVPVSorted ATG.CanonicalStrings
noncomputable section
abbrev Bits := PaperI.Native.Bits

def markedStr (w : Bits) : Car .str := ⟨mark w,Or.inr (by simp [mark])⟩
def rawOf (s : Car .str) : Bits := s.val.dropLast

theorem raw_marked (w : Bits) : rawOf (markedStr w)=w := by
  simp [rawOf,markedStr,mark]

theorem marked_raw (s : Car .str) (h:s.val≠[]) : markedStr (rawOf s)=s := by
  apply Subtype.ext
  change mark (s.val.dropLast)=s.val
  have hl:=s.property.resolve_left h
  have hl':s.val.getLast h=true:=by
    rw [List.getLast?_eq_some_getLast h] at hl
    exact Option.some.inj hl
  rw [mark,←hl',List.dropLast_concat_getLast h]

/-- Actual finite raw/marked operations are required in the source class;
this is a specific word closure obligation, not a generic SAT premise. -/
structure MarkerClosed (U : Large Bits) (g : Nat→Routine) : Prop where
  markRep : ∀ f,Represented U g f→Represented U g (fun x=>mark (f x))
  stripRep : ∀ f,Represented U g f→Represented U g (fun x=>(f x).dropLast)

theorem marked_rep (U : Large Bits) (g : Nat→Routine) (cl : MarkerClosed U g)
    (f : Bits→Bits) (hf:Represented U g f) : TypedRep U g .str (fun x=>markedStr (f x)) :=
  cl.markRep f hf

theorem raw_rep (U : Large Bits) (g : Nat→Routine) (cl : MarkerClosed U g)
    (s : Bits→Car .str) (hs:TypedRep U g .str s) : Represented U g (fun x=>rawOf (s x)) :=
  cl.stripRep (fun x=>(s x).val) hs

theorem marked_rep_surjective (U : Large Bits) (g : Nat→Routine) (cl : MarkerClosed U g)
    (s : Bits→Car .str) (hs:TypedRep U g .str s) (hm:U.mem (fun x=>(s x).val≠[])) :
    ∃ (f : Bits→Bits) (hf:Represented U g f),
      qrep (fun x=>markedStr (f x)) (marked_rep U g cl f hf)=qrep s hs := by
  let f:=fun x=>rawOf (s x)
  have hf:=raw_rep U g cl s hs
  exact ⟨f,hf,(qrep_eq _ _ _ _).mpr (U.mono (fun x hx=>marked_raw (s x) hx) hm)⟩

/-- A marked raw word has same coordinate value iff its canonical
marked string names are equal in the actual typed quotient. -/
theorem marked_name_eq (U : Large Bits) (g : Nat→Routine) (cl : MarkerClosed U g)
    (f h : Bits→Bits) (hf:Represented U g f) (hh:Represented U g h) :
    qrep (fun x=>markedStr (f x)) (marked_rep U g cl f hf)=
      qrep (fun x=>markedStr (h x)) (marked_rep U g cl h hh) ↔ EqU U f h := by
  rw [qrep_eq]
  constructor
  · intro he
    apply U.mono _ he
    intro x hx
    have he:=congrArg rawOf hx
    simpa [raw_marked] using he
  · intro he
    exact U.mono (fun _ hx=>congrArg markedStr hx) he

/-- Concrete logical bridge: a coordinate verifying assignment to a
marked formula must itself be marked, and every possible represented
raw assignment is available as a canonical marked string. -/
def markedVerify (F a : Car .str) : Prop :=
  F.val≠[] ∧ a.val≠[] ∧ ATG.PaperII.DynamicLCC.rawV (rawOf F) (rawOf a)=true

theorem typed_sat_exact (U : Large Bits) (g : Nat→Routine) (cl : MarkerClosed U g)
    (F : Bits→Bits) (_hf:Represented U g F) :
    (∃ a : Bits→Car .str,TypedRep U g .str a ∧
      U.mem (fun x=>markedVerify (markedStr (F x)) (a x))) ↔ HullSAT U g F := by
  constructor
  · rintro ⟨a,ha,hv⟩
    exact ⟨fun x=>rawOf (a x),raw_rep U g cl a ha,
      U.mono (fun x hx=>by simpa [markedVerify,raw_marked] using hx.2.2) hv⟩
  · rintro ⟨a,ha,hv⟩
    refine ⟨fun x=>markedStr (a x),marked_rep U g cl a ha,?_⟩
    apply U.mono _ hv
    intro x hx
    rw [markedVerify,raw_marked,raw_marked]
    simp [markedStr,mark]
    exact hx

#print axioms raw_marked
#print axioms marked_raw
#print axioms marked_rep
#print axioms raw_rep
#print axioms marked_rep_surjective
#print axioms marked_name_eq
#print axioms typed_sat_exact
end
end ATG.PaperII.MarkedTypedBridge
