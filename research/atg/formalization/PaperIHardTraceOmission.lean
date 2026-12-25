import PaperIHardHullPullback

/-! A supplied full actual search history through the long PMM path is
omitted whether or not the terminal computation reports a SAT failure.
This supplies the full-prefix missing premise for the same terminal
appointment argument, independently of the positive lower statement. -/
namespace PaperI.HardNative
open ATG.TwoSorted ATG.PaperII ATG.PaperII.RawParser
open PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.TransitionProof PaperI.LiveProof
open PaperI.TerminalAmbient
open ATG.GuardedAdviceHull ATG.GuardedAdvicePrograms
open ATG.NonstandardArithmetic ATG.NonstandardStrings Filter
noncomputable section
set_option maxHeartbeats 1000000
set_option linter.constructorNameAsVariable false

theorem named_trace_los (G : AdviceSeed) (q b n t E F Z : AProgram) :
    Eval (hull G) (nTuple (namedNum G q) (namedNum G b) (namedNum G n) (namedNum G t))
      (sTuple (namedStr G E) (namedStr G Z) (namedStr G F)) (validNativeTraceFormula .search) ↔
    ∀ᶠ i in (U : Filter Nat),Eval listModel (dynamicEnv (nr G q i) (nr G b i) (nr G n i) (nr G t i))
      (traceStrings (sr G E i) (sr G Z i) (sr G F i)) (validNativeTraceFormula .search) := by
  let N : NR:=nTuple (nr G q) (nr G b) (nr G n) (nr G t)
  let S : SR:=sTuple (sr G E) (sr G Z) (sr G F)
  have hn:Nrep N=(emb G).nImage (nTuple (namedNum G q) (namedNum G b) (namedNum G n) (namedNum G t)) := by
    funext j
    by_cases h0:j=0 <;> by_cases h1:j=1 <;> by_cases h2:j=2 <;> simp [Nrep,N,nTuple,HullEmbedding.nImage,h0,h1,h2,emb,namedNum,nDen]
  have hs:Srep S=(emb G).sImage (sTuple (namedStr G E) (namedStr G Z) (namedStr G F)) := by
    funext j
    by_cases h0:j=0 <;> by_cases h1:j=1 <;> simp [Srep,S,sTuple,HullEmbedding.sImage,h0,h1,emb,namedStr,sDen]
  rw [actual_absolute,←hn,←hs,bounded_los]
  apply Filter.eventually_congr
  apply Filter.Eventually.of_forall
  intro i
  have hn' : natAt N i = dynamicEnv (nr G q i) (nr G b i) (nr G n i) (nr G t i) := by
    funext j
    by_cases h0:j=0 <;> by_cases h1:j=1 <;> by_cases h2:j=2 <;> simp [natAt,N,nTuple,dynamicEnv,h0,h1,h2]
  have hs' : strAt S i=traceStrings (sr G E i) (sr G Z i) (sr G F i) := by
    funext j
    by_cases h0:j=0 <;> by_cases h1:j=1 <;> simp [strAt,S,sTuple,traceStrings,h0,h1]
  rw [hn',hs']
  rfl

/-- Actual omitted top trace, on any long marked word, using the real
checked native product-state coordinates. All named parameters are
ordinary APrograms in the same hull. -/
theorem absent_full_hard_history (G : AdviceSeed) (L : Nat→Layout)
    (hf : ∀ᶠ i in (U : Filter Nat),Fits (L i))
    (om : PathOmission G L)
    (q b n t h N k base E F : AProgram) (raw : Nat→Bits)
    (hE : ∀ᶠ i in (U : Filter Nat),sr G E i=marked (L i)∧sr G F i=mark (raw i))
    (hm : ∀ᶠ i in (U : Filter Nat),nr G q i=(L i).q∧nr G b i=width (L i).q∧
      nr G n i=(raw i).length∧nr G h i=(L i).h∧nr G N i=(L i).N∧nr G k i=(L i).k∧
      nr G base i=pathBase (L i)∧(L i).h<(raw i).length∧(L i).h+2+(L i).k≤nr G t i) :
    ¬∃ Z : (hull G).Str,
      Eval (hull G) (nTuple (namedNum G q) (namedNum G b) (namedNum G n) (namedNum G t))
        (sTuple (namedStr G E) Z (namedStr G F)) (validNativeTraceFormula .search) := by
  rintro ⟨Z,hZ⟩
  let Za:=sName G Z
  have hrec : Eval (hull G) (nTuple (namedNum G q) (namedNum G b) (namedNum G n) (namedNum G t))
      (sTuple (namedStr G E) (namedStr G Za) (namedStr G F)) (validNativeTraceFormula .search) := by
    rwa [namedStr_name]
  have hl:=(named_trace_los G q b n t E F Za).mp hrec
  let A:=extractProg q b n t h N k base Za
  have hno:=om A
  have hfalse : ∀ᶠ i in (U : Filter Nat),False := (hf.and (hE.and (hm.and (hl.and hno)))).mono (by
    rintro i ⟨HF,⟨hE',hF'⟩,⟨hq,hb,hn,hh,hN,hk,hbase,hlong,hclock⟩,hcheck,hno⟩
    rw [hE',hF',hq,hb,hn] at hcheck
    have hc:checkPackedTrace .search (marked (L i)) (mark (raw i)) (nr G t i) (sr G Za i)=true :=
      (valid_native_formula_exact (marked_valid (L i) HF)).mp hcheck
    have he : sr G A i=mark (pathAssignment (L i)) :=
      extractProg_eval G.m G.cap (G.host i) (G.input i) (G.advice i) q b n t h N k base Za
        (L i) (raw i) (sr G Za i) (nr G t i) hq hb hn rfl hh hN hk hbase rfl HF hc hlong hclock
    rw [he] at hno
    exact hno ((verify_iff _ _).mpr ⟨pathAssignment (L i),rfl,pathCNF (L i),rfl,pathAssignment_verifies _ HF⟩))
  exact hfalse.exists.choose_spec

#print axioms named_trace_los
#print axioms absent_full_hard_history
end
end PaperI.HardNative
