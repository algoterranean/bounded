import PaperIHardExtendProgram

namespace PaperI.HardNative
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATG.NonstandardArithmetic ATG.NonstandardStrings Filter
open ATG.GuardedAdviceHull ATG.GuardedAdvicePrograms
open PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.LiveProof PaperI.TransitionProof PaperI.TerminalAmbient
noncomputable section
set_option maxHeartbeats 1500000

theorem hard_successor_represented (G : AdviceSeed) (L : Nat→Layout)
    (q b n E F : AProgram)
    (hf : ∀ᶠ i in (U : Filter Nat),Fits (L i))
    (hmeta : ∀ᶠ i in (U : Filter Nat),nr G q i=(L i).q∧nr G b i=width (L i).q∧
      nr G n i=(L i).h+1∧sr G E i=marked (L i)∧sr G F i=mark (hardLongInput (L i).h))
    (j : (hull G).Num) (hj : hardRepresentedPrefix G q b n E F j) :
    hardRepresentedPrefix G q b n E F ((hull G).add j (hull G).one) := by
  obtain ⟨W,_,hw⟩:=hj
  let t:=nName G j
  let Z:=sName G W
  let A:=extendProg q b n t E Z
  have hrec : Eval (hull G)
    (nTuple (namedNum G q) (namedNum G b) (namedNum G n) (namedNum G t))
    (sTuple (namedStr G E) (namedStr G Z) (namedStr G F)) (validNativeTraceFormula .search) := by
    unfold t Z
    rw [namedNum_name,namedStr_name]
    exact hw
  have hh:=(named_trace_los G q b n t E F Z).mp hrec
  have htrace : Eval (hull G)
    (nTuple (namedNum G q) (namedNum G b) (namedNum G n) (namedNum G (.add t .one)))
    (sTuple (namedStr G E) (namedStr G A) (namedStr G F)) (validNativeTraceFormula .search) := by
    apply (named_trace_los G q b n (.add t .one) E F A).mpr
    apply (hf.and (hmeta.and hh)).mono
    rintro i ⟨HF,⟨hq,hb,hn,hE,hF⟩,hc⟩
    have hl : (hardLongInput (L i).h).length=(L i).h+1 := by simp [hardLongInput]
    rw [←hl] at hn
    have hn' : nr G n i=(L i).h+1 := by rw [←hl]; exact hn
    rw [hq,hb,hn,hE,hF] at hc
    have hc' := (valid_native_formula_exact (marked_valid (L i) HF)).mp hc
    have ha:=extendProg_run G q b n t E Z i (L i) HF hq hb hn' hE hc'
    rw [hq,hb,hn,hE,hF]
    change Eval listModel (dynamicEnv (L i).q (width (L i).q) (hardLongInput (L i).h).length (nr G t i+1))
      (traceStrings (marked (L i)) (sr G A i) (mark (hardLongInput (L i).h))) (validNativeTraceFormula .search)
    exact (valid_native_formula_exact (marked_valid (L i) HF)).mpr ha
  have ht : namedNum G (.add t .one)=(hull G).add j (hull G).one := by
    change (hull G).add (namedNum G t) (hull G).one=_
    unfold t
    rw [namedNum_name]
  rw [ht] at htrace
  exact ⟨namedStr G A,htrace.2.2.2.1,htrace⟩

#print axioms hard_successor_represented
end
end PaperI.HardNative
