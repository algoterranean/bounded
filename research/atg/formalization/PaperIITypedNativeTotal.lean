import PaperIIMarkedTypedBridge
/-! Actual native terminal totality on the very same unary-number and
canonical finite-set string representatives used by the literal VPV
model. No malformed raw word is discarded: all raw words have marked
canonical representatives. -/
namespace ATG.PaperII.TypedNativeTotal
open PaperI.Native ATG.PaperII ATG.PaperII.Loader
open ATG.PaperII.SourceModel ATG.PaperII.SaturatedSourceHull
open ATG.PaperII.LiteralVPVSourceHull ATG.PaperII.MarkedTypedBridge
open ATG.PaperII.CanonicalRecords ATG.PaperII.CanonicalBounded
open ATG.GrammarVPVSorted ATG.CanonicalStrings
abbrev Bits := PaperI.Native.Bits
abbrev Str := Car .str

def valid (E : Str) : Prop := ∃ A,parseMarked .decision E.val=some A
def marked (F : Str) : Prop := F.val≠[]
def typedVerdict (E : Str) (d : Nat) (F : Str) (t : Nat) (z w : Str) (b : Bool) : Prop :=
  marked F ∧ ∃ A,parseMarked .decision E.val=some A ∧ NativeVerdict A d (rawOf F) t z.val w.val b

def TypedSAT (U : Large Bits) (g : Nat→Routine) (F : Bits→Str) : Prop :=
  ∃ a : Bits→Str,TypedRep U g .str a ∧ U.mem (fun x=>markedVerify (F x) (a x))

theorem typed_sat_general (U : Large Bits) (g : Nat→Routine) (mc : MarkerClosed U g)
    (F : Bits→Str) (hm:U.mem (fun x=>marked (F x))) :
    TypedSAT U g F ↔ HullSAT U g (fun x=>rawOf (F x)) := by
  constructor
  · rintro ⟨a,ha,hv⟩
    exact ⟨fun x=>rawOf (a x),raw_rep U g mc a ha,U.mono (fun _ h=>h.2.2) hv⟩
  · rintro ⟨a,ha,hv⟩
    refine ⟨fun x=>markedStr (a x),marked_rep U g mc a ha,?_⟩
    apply U.mono _ (U.inter hm hv)
    intro x hx
    exact ⟨hx.1,by simp [markedStr,mark],by rw [raw_marked]; exact hx.2⟩

def TypedTotal (U : Large Bits) (g : Nat→Routine) : Prop :=
  ∃ (E : Bits→Str) (d : Bits→Nat),TypedRep U g .str E ∧ TypedRep U g .num d ∧
    U.mem (fun x=>valid (E x)) ∧ U.mem (fun x=>0<d x) ∧
    ∀ F : Bits→Str,TypedRep U g .str F→U.mem (fun x=>marked (F x))→
      ∃ (t : Bits→Nat) (z w : Bits→Str) (b : Bool),
        TypedRep U g .num t ∧ TypedRep U g .str z ∧ TypedRep U g .str w ∧
        U.mem (fun x=>typedVerdict (E x) (d x) (F x) (t x) (z x) (w x) b) ∧
        (b=true↔TypedSAT U g F)

def codeStr (A : Code) : Str :=
  ⟨markedCode .decision A,Or.inr (by unfold markedCode; simp only [mark,List.getLast?_append]; rfl)⟩
def traceStr (A : Code) (F : Bits) (B : Nat) : Str :=
  ⟨traceAt A F B,Or.inr (by simp [traceAt,traceWord,packTrace,mark])⟩
def clockStr (A : Code) (F : Bits) (B d : Nat) : Str :=
  ⟨clockAt A F B d,Or.inr (by simp [clockAt,clockWord,packClock,mark])⟩

theorem typed_source_total (P : Problem) (cc : CanonicalClosure P) (mc : MarkerClosed P.U P.g) :
    TypedTotal P.U P.g := by
  let E:=fun x=>codeStr (code P x)
  let d:=degree
  refine ⟨E,d,cc.representedCode,cc.representedDegree,?_,?_,?_⟩
  · apply P.U.mono _ P.U.whole
    intro x _
    exact ⟨code P x,serialize_exact _ _ (ATG.PaperII.SourceCodeBudget.source_code_legal _ _ _ _ _ _)⟩
  · exact P.U.mono (fun x _=>by unfold d degree; omega) P.U.whole
  intro F hF hm
  obtain ⟨i,hi⟩:=raw_rep P.U P.g mc F hF
  obtain ⟨C,D,b,hb,hv⟩:=canonical_source P i
  let t:=timeName P i C D
  let z:=fun x=>traceStr (code P x) (value (P.g i) x) (budget C D x)
  let w:=fun x=>clockStr (code P x) (value (P.g i) x) (budget C D x) (d x)
  refine ⟨t,z,w,b,cc.representedTime _ _ _,cc.representedTrace _ _ _,cc.representedClock _ _ _,?_,?_⟩
  · apply P.U.mono _ (P.U.inter hm (P.U.inter hi hv))
    intro x hx
    refine ⟨hx.1,code P x,serialize_exact _ _ (ATG.PaperII.SourceCodeBudget.source_code_legal _ _ _ _ _ _),?_⟩
    change NativeVerdict (code P x) (degree x) (rawOf (F x)) (timeName P i C D x)
      (traceName P i C D x) (clockName P i C D x) b
    have he:rawOf (F x)=value (P.g i) x:=hx.2.1
    rw [he]
    exact hx.2.2
  · exact hb.trans ((sats_source P.U P.g P.h cc.h_to_g cc.g_to_h i).symm.trans
      ((sats_same P.U P.g hi).symm.trans (typed_sat_general P.U P.g mc F hm).symm))

#print axioms typed_sat_general
#print axioms typed_source_total
end ATG.PaperII.TypedNativeTotal
