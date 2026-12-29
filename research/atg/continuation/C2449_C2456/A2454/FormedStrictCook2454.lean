import IOUST2Assembly2446
import MarkedWord2438
import PaperIISourceMarkerClosure
namespace ATG.PaperII.FormedStrictCook2454
open ATG.C2438
open ATG.PaperII.IOUSStrictCook2421 ATG.PaperII.NativeT2Assembly2446
open ATG.PaperII.SourceModel ATG.PaperII.SaturatedSourceHull ATG.PaperII.LiteralVPVSourceHull
open ATG.PaperII.SourceMarkerClosure ATG.PaperII.MarkedTypedBridge
open ATG.PaperII.BinaryCarrier1071 ATG.PaperII.BinaryStructure1071 ATG.PaperII.BinarySourceTerms1071
open ATG.PaperII.BinarySourceInduction1071 ATG.PaperII.DynamicLCC
open ATG.PaperII.ExactSourceTransfer2434
open ATG.BinaryPVFOL ATG.BinaryPVFormation ATG.BinaryPVCut ATG.BinaryPVOpenInduction
open ATG.GrammarVPVSorted ATG.CanonicalStrings
open PaperI.Native PNP.Complexity
open ATG.PaperII.PCMClosure ATG.PaperII.PCMFinite ATG.PaperII.PCMFiniteModel ATG.PaperII.PCMClockedChecker
noncomputable section
set_option maxHeartbeats 1500000
abbrev Bits:=PaperI.Native.Bits

theorem markNum_bits (a:Bits):(markNum a).bits=mark a := by
  unfold markNum mark
  exact decode_canon_bits _ (Or.inr (by simp))

theorem canon_markNum (a:Bits):canonBits (markNum a)=markedStr a := by
  apply Subtype.ext
  exact markNum_bits a

/-- A raw represented SAT assignment can be named by its true positive
    high-marker numeric word, with all zero suffixes preserved. -/
theorem marked_numeric_rep (U:Large Bits)(g:Nat→Routine)(hg:Covers g)
    (a:Bits→Bits)(ha:Represented U g a):
    BRep U g (fun x=>markNum (a x)) := by
  unfold BRep
  have h:=marked_rep U g (marker_closed U g hg) a ha
  exact typed_saturate U g h (U.mono (fun x _=>canon_markNum (a x)) U.whole)

/-- The raw query is the drop-last decoding of a represented formed
    number. No general word-function closure or arbitrary selection
    principle is assumed. -/
theorem formed_query_rep (U:Large Bits)(g:Nat→Routine)(C:BClosed U g)(hg:Covers g)
    {n:Nat}(q:Term n)(r:Fin n→Bits→Nat)(hr:∀ j,BRep U g (r j)):
    Represented U g (fun x=>(evalTerm q (fun j=>r j x)).bits.dropLast) := by
  exact raw_rep U g (marker_closed U g hg)
    (fun x=>canonBits (evalTerm q (fun j=>r j x)))
    (term_rep U g C q r hr)

/-- Exact *standard* Cook compiler contract at the formed syntax level.
    Both outputs are actual fixed formed terms, not arbitrary coordinate
    functions. Raw SAT assignments enter the projection via a positive
    high-marker natural, preserving their length. -/
structure FormedCook {n:Nat}(t:Term n)(p:OpenFormula (n+1)) where
  query : Term n
  project : Term (n+1)
  complete : ∀ x:Args n,
    (∃ y:Nat,y≤evalTerm t x ∧ standardEval (push y x) p) →
    ∃ a:Bits,rawV (evalTerm query x).bits.dropLast a=true
  sound : ∀ (x:Args n)(a:Bits),rawV (evalTerm query x).bits.dropLast a=true →
    evalTerm project (push (markNum a) x)≤evalTerm t x ∧
    standardEval (push (evalTerm project (push (markNum a) x)) x) p

/-- A finite formed compiler immediately gives the actual native
    query-level interface for *all* represented source environments. -/
def sourceCook_of_formed (U:Large Bits)(g:Nat→Routine)(C:BClosed U g)(hg:Covers g)
    {n:Nat}(t:Term n)(p:OpenFormula (n+1))(r:Fin n→Bits→Nat)
    (hr:∀ j,BRep U g (r j))(K:FormedCook t p) : StrictCook U g t p r where
  F := fun x=>(evalTerm K.query (fun j=>r j x)).bits.dropLast
  rep := formed_query_rep U g C hg K.query r hr
  complete := by
    intro x h
    apply K.complete
    obtain ⟨y,hy,hp⟩:=h
    exact ⟨y,hy,(standard_open p _).mp hp⟩
  decode := by
    intro a ha
    let w:=fun x=>markNum (a x)
    have hw:BRep U g w:=marked_numeric_rep U g hg a ha
    let y:=fun x=>evalTerm K.project (fun j=>rpush w r j x)
    have hy:BRep U g y:=term_rep U g C K.project (rpush w r) (rpush_rep U g w r hw hr)
    refine ⟨y,hy,U.mono ?_ U.whole⟩
    intro x _ h
    have hs:=K.sound (fun j=>r j x) (a x) h
    have he:(fun j=>rpush w r j x)=push (markNum (a x)) (fun j=>r j x):=rpush_at w r x
    change evalTerm K.project (fun j=>rpush w r j x)≤_ ∧
      Holds standardStructure (extend (evalTerm K.project (fun j=>rpush w r j x)) (fun j=>r j x)) (embedOpen p)
    rw [he]
    exact ⟨hs.1,(standard_open p _).mpr hs.2⟩

/-- Pointwise formed compiler yields a universal native strict compiler
    using the actual binary source closure, constructed from the
    native uniform CN compiler rather than an assumed model. -/
theorem generalStrictCompiler_of_formed
    (h:∀ {n:Nat}(t:Term n)(p:OpenFormula (n+1)),Nonempty (FormedCook t p)) :
    GeneralStrictCompiler := by
  intro U g hg n t p r hr
  let C:BClosed U g:=sourceClosed U g (ATG.PaperII.SourceCNComplete.cn_closed U g hg)
  exact ⟨sourceCook_of_formed U g C hg t p r hr (Classical.choice (h t p))⟩

theorem U3_of_formed_cook (io:IOUS V FP H)
    (h:ATG.C2430.ConventionalNPCoNP)
    (cook:∀ {n:Nat}(t:Term n)(p:OpenFormula (n+1)),Nonempty (FormedCook t p)):
    ¬ ATG.SevenNativeTheory2423.ProvableWith ATG.SevenNativeTheory2423.T2PlusExtra
      (.not BinaryTDec) :=
  U3_ious_compiled io (generalStrictCompiler_of_formed cook) h

theorem I4_of_formed_cook (io:IOUS V FP H)
    (h:ATG.C2430.ConventionalNPCoNP)(hne:PneqNP)
    (cook:∀ {n:Nat}(t:Term n)(p:OpenFormula (n+1)),Nonempty (FormedCook t p)):
    ¬ ATG.SevenNativeTheory2423.ProvableWith ATG.SevenNativeTheory2423.T2PlusExtra BinaryTDec ∧
    ¬ ATG.SevenNativeTheory2423.ProvableWith ATG.SevenNativeTheory2423.T2PlusExtra (.not BinaryTDec) :=
  I4_ious_compiled io (generalStrictCompiler_of_formed cook) h hne

#print axioms U3_of_formed_cook
#print axioms I4_of_formed_cook
#print axioms marked_numeric_rep
#print axioms formed_query_rep
#print axioms sourceCook_of_formed
#print axioms generalStrictCompiler_of_formed
end
end ATG.PaperII.FormedStrictCook2454
