import PaperIIPCMIndexedBounded
import PaperIISourceRecRemaining
import PaperIITypedNativeTotal

/-! Actual saturated source model with indexed negative candidates. The
old literal typed model and raw SAT predicate remain unchanged. Only
the negative relation in the coordinate LCC is indexed externally. -/
set_option maxRecDepth 10000
namespace ATG.PaperII.PCMIndexedHull
open PaperI.Native Loader SourceModel SourceStageAdequacy SourcePrefixBudget DynamicStages DynamicLCC
open FiniteFairIndices SourceLCC SourceCodeBudget CanonicalRecords CanonicalBounded
open PCMIndexedPrefix PCMIndexedBounded
open SaturatedSourceHull
abbrev Bits := PaperI.Native.Bits
abbrev Pair := Nat×Nat

structure IndexedProblem where
  U : Large Bits
  g : Nat→Routine
  h : Nat→Routine
  R : Pair→NegativeFamily
  neg : Nat→Bits→Bits→Bits→Bool
  pairs : Bits→List Pair
  default : Bool
  compatible : IndexedLCC U (fun j x=>value (g j) x) (fun j x=>value (h j) x) neg
  unbounded : ∀ K,U.mem (fun x=>K≤x.length)
  fair : ∀ k,U.mem (fun x=>∃ tail,pairs x=squarePrefix k++tail)
  negSem : ∀ i x p T,value (g p.1) x=value (g i) x → rawV (value (g i) x) (value (h p.2) x)≠true →
      (checkOK ((R p).negativeCode x) ((R p).report x (value (g i) x) T) ↔
        neg p.2 x (value (g i) x) (value (h p.2) x)=true)
  negReady : ∀ i x p,p∈pairs x → let T:=elected g h R (pairs x) x (value (g i) x)
      value (g p.1) x=value (g i) x → rawV (value (g i) x) (value (h p.2) x)≠true →
        ((R p).report x (value (g i) x) T).ticks≤T →
          checkReady ((R p).negativeCode x) (value (g i) x) T ((R p).report x (value (g i) x) T)
  negTime : ∀ i p x T,((R p).report x (value (g i) x) T).ticks≤
      (R p).coeff*(x.length+2)^(R p).degree

def code (P : IndexedProblem) (x : Bits) := sourceCode P.g P.h P.R (P.pairs x) x P.default
def degree (x : Bits) := x.length+2
def budget (C D : Nat) (x : Bits) := C*(x.length+2)^D
def timeName (P : IndexedProblem) (i C D : Nat) (x : Bits) :=
  boundedTime (code P x) (value (P.g i) x) (budget C D x)
def traceName (P : IndexedProblem) (i C D : Nat) (x : Bits) :=
  traceAt (code P x) (value (P.g i) x) (budget C D x)
def clockName (P : IndexedProblem) (i C D : Nat) (x : Bits) :=
  clockAt (code P x) (value (P.g i) x) (budget C D x) (degree x)

theorem canonical_source (P : IndexedProblem) (i : Nat) :
    ∃ C D b,
      (b=true↔Positive P.U (fun j x=>value (P.g j) x) (fun j x=>value (P.h j) x) rawV i) ∧
      P.U.mem (fun x=>NativeVerdict (code P x) (degree x) (value (P.g i) x)
        (timeName P i C D x) (traceName P i C D x) (clockName P i C D x) b) := by
  obtain ⟨C,D,b,hb,hh⟩:=indexed_bounded_source_lcc P.U P.g P.h P.R P.neg i P.pairs P.default P.compatible
    P.unbounded P.fair (P.negSem i) (P.negReady i) (P.negTime i)
  refine ⟨C,D,b,hb,?_⟩
  apply P.U.mono _ hh
  intro x hx
  obtain ⟨hB,Z,z,w,W,hTerm,hz,hw,hv⟩:=hx
  exact canonical_event (code P x) (value (P.g i) x) (budget C D x) (degree x) _ b Z W
    (source_code_legal _ _ _ _ _ _) hTerm hB hv

/-- A concrete closure interface for actual native source representatives.
No success verdict occurs in any assumption, and fixed bounds C,D may be
chosen independently of any terminal. Inclusion of each explicit bounded
constructor in the ordinary FP hull is the next resource/class compiler
obligation, not a consequence of polynomial output lengths alone. -/
structure CanonicalClosure (P : IndexedProblem) : Prop where
  h_to_g : ∀ j,Represented P.U P.g (value (P.h j))
  g_to_h : ∀ j,Represented P.U P.h (value (P.g j))
  representedCode : Represented P.U P.g (fun x=>markedCode .decision (code P x))
  representedDegree : RepresentedNat P.U P.g degree
  representedTime : ∀ i C D,RepresentedNat P.U P.g (timeName P i C D)
  representedTrace : ∀ i C D,Represented P.U P.g (traceName P i C D)
  representedClock : ∀ i C D,Represented P.U P.g (clockName P i C D)

/-- The coordinate proof supplies one common actual code and one common
ordinary degree for every represented input. Witnesses are the fixed
bounded canonical names, never the full-list unbounded elapsed tally.
Every U-equivalent input obtains the same result. -/
theorem saturated_total (P : IndexedProblem) (cl : CanonicalClosure P) : HullTotal P.U P.g := by
  refine ⟨code P,degree,cl.representedCode,cl.representedDegree,P.U.mono (fun x _=>source_code_legal _ _ _ _ _ _) P.U.whole,
    P.U.mono (fun x _=>by unfold degree; omega) P.U.whole,?_⟩
  intro F hF
  obtain ⟨i,hi⟩:=hF
  obtain ⟨C,D,b,hb,hh⟩:=canonical_source P i
  refine ⟨timeName P i C D,traceName P i C D,clockName P i C D,b,cl.representedTime _ _ _,
    cl.representedTrace _ _ _,cl.representedClock _ _ _,?_,?_⟩
  · apply P.U.mono _ (P.U.inter hi hh)
    intro x hx
    rw [hx.1]
    exact hx.2
  · exact hb.trans ((sats_source P.U P.g P.h cl.h_to_g cl.g_to_h i).symm.trans (sats_same P.U P.g hi).symm)


open TypedNativeTotal MarkedTypedBridge LiteralVPVSourceHull
theorem typed_source_total (P : IndexedProblem) (cc : CanonicalClosure P) (mc : MarkerClosed P.U P.g) :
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


open TypedNativeTotal LiteralNativeSentence LiteralStandardSeparation SourceRecRemaining SourceMarkerClosure
open LiteralVPVSourceHull StandardNativeDecision
open ATG.GrammarVPVTextbookTheory ATG.GrammarVPVTextbookLK2

theorem indexed_literal (P:IndexedProblem) (cc:CanonicalClosure P)
    (hg:Covers P.g) (hr:UniformRecursion) (hn:¬NativeClockedSAT):
    ¬Provable LiteralVPV (literalTotal ATG.PaperII.FormedVerifierName.nativeNames) ∧
    ¬Provable LiteralVPV (.neg (literalTotal ATG.PaperII.FormedVerifierName.nativeNames)) := by
  refine ⟨literal_standard_nonproof _ hn,?_⟩
  exact LiteralCoordNonproof.literal_nonproof_of_coord P.U P.g (cn_of_recursion P.U P.g hg hr) _
    (coord_total_of_typed _ P.U P.g (typed_source_total P cc (marker_closed P.U P.g hg)))

#print axioms canonical_source
#print axioms saturated_total
#print axioms typed_source_total
#print axioms indexed_literal
end ATG.PaperII.PCMIndexedHull
