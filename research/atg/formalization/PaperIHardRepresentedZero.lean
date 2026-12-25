import PaperIHardZeroProgram

/-! Actual through-zero history is now a named word in the very same
hard compiler hull. Rank bits come from pure bounded exponentiation
graph; no extra string generator, no assumed code-rank axiom. -/
namespace PaperI.HardNative
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATG.NonstandardArithmetic ATG.NonstandardStrings Filter
open ATG.GuardedAdviceHull ATG.GuardedAdvicePrograms
open PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.LiveProof PaperI.TerminalAmbient PaperI.TransitionProof
noncomputable section
set_option maxHeartbeats 1000000

theorem hard_zero_represented (G : AdviceSeed) (L : Nat→Layout) (raw : Nat→Bits)
    (q b n E F : AProgram)
    (hf : ∀ᶠ i in (U : Filter Nat),Fits (L i))
    (hmeta : ∀ᶠ i in (U : Filter Nat),nr G q i=(L i).q∧nr G b i=width (L i).q∧
      nr G n i=(raw i).length∧sr G E i=marked (L i)∧sr G F i=mark (raw i)) :
    hardRepresentedPrefix G q b n E F (hull G).zero := by
  let Z:=zeroProg q b n
  have htrace : Eval (hull G)
    (nTuple (namedNum G q) (namedNum G b) (namedNum G n) (namedNum G .zero))
    (sTuple (namedStr G E) (namedStr G Z) (namedStr G F)) (validNativeTraceFormula .search) := by
    apply (named_trace_los G q b n .zero E F Z).mpr
    apply (hf.and hmeta).mono
    rintro i ⟨HF,hq,hb,hn,hE,hF⟩
    have hz:sr G Z i=zeroWord (L i).q (raw i).length := by
      rw [zeroProg_run G q b n i (by rw [hq,hb]),hq,hn]
    rw [hq,hb,hn,hE,hF,hz]
    change Eval listModel (dynamicEnv (L i).q (width (L i).q) (raw i).length 0)
      (traceStrings (marked (L i)) (zeroWord (L i).q (raw i).length) (mark (raw i))) (validNativeTraceFormula .search)
    exact (valid_native_formula_exact (marked_valid (L i) HF)).mpr (zeroWord_valid (L i) HF (raw i))
  refine ⟨namedStr G Z,?_,?_⟩
  · have hl:=htrace.2.2.2.1
    exact hl
  · exact htrace

#print axioms hard_zero_represented
end
end PaperI.HardNative
