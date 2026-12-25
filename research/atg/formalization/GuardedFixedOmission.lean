import GuardedFixedScanner

namespace ATG.GuardedResourcePrograms
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.NonstandardArithmetic ATG.NonstandardStrings
open ATG.StandardV0 ATG.CanonicalStrings ATG.CoordinateResourcePrograms ATG.BoundedSelectorEval
open ATG.GuardedPureMod ATG.GuardedGateCompiler ATG.GuardedPrefixTruthTable
open ATGPaperIIITrace ATGPaperIIIPureBitLength ATGPaperIIICNExponent ATGPaperIIIModSyntax
open ATGPaperIIIModNative ATGPaperIIINativeScanFormula PaperI.Native PaperI.NativeFormula
open Filter PaperI.RankFormula PaperI.TransitionProof PaperI.DynamicProof
noncomputable section

variable (G : GuardedSeed)

def projectionProgram (q : Nat) (r w : GProgram) : GProgram :=
  .comp (projectionFormula q) (.consN r .nilN) (.consS w .nilS)
    (.add (.mul (.add r .one) (constN q)) .one)

theorem projectionProgram_pure (q : Nat) (r w : GProgram) (hr : Pure r) (hw : Pure w) :
    Pure (projectionProgram q r w) :=
  ⟨⟨hr,trivial⟩,⟨hw,trivial⟩,⟨⟨⟨hr,trivial⟩,constN_pure q⟩,trivial⟩⟩

theorem projectionProgram_correct (q : Nat) (r w : GProgram) (i : Nat) (hq : 0<q)
    (hw : checkPackedTrace .search (markedCode q)
      (mark (host (trim (G.input i)) (nr G r i))) (1+24*nr G r i) (sr G w i)=true) :
    ModLocal q (nr G r i) (trim (G.input i)) (sr G (projectionProgram q r w) i) := by
  have he := checked_guarded_word (modCode_valid q hq) (H:=1+24*nr G r i) le_rfl hw
  have he' : sr G (projectionProgram q r w) i=primeWord q (nr G r i) (trim (G.input i)) := by
    unfold sr nr execute projectionProgram at *
    simp only [run,constN_run,getN,getNS,getSS,getS]
    exact comp_projection_exact q _ _ _ hq le_rfl _ _ rfl he
  rw [he']
  exact (modFormula_semantics q _ _ _ hq).mp (primeWord_correct q _ _ hq)

theorem target_at_guard (B L q : Nat) (hL : 0<L)
    (hhost : ∀ i,G.host i=2^((i+1)^L)) (i : Nat)
    (h : 2^((i+1)^B)+q≤2^((i+1)^L)) :
    nr G (targetTerm B L q) i=2^((i+1)^B)+q := by
  unfold nr execute
  rw [hhost]
  exact targetTerm_at _ _ B L q (i+1) _ hL (h.trans (by omega))

theorem fixedNames_values (B L q K i : Nat) : let r:=nr G (targetTerm B L q) i
    nr G (fixedNames B L q K 0) i=1+24*r ∧
    nr G (fixedNames B L q K 1) i=(2*(G.host i+2)+2)^K ∧
    nr G (fixedNames B L q K 2) i=bitlen (1+24*r) ∧
    nr G (fixedNames B L q K 3) i=bitlen ((2*(G.host i+2)+2)^K) ∧
    nr G (fixedNames B L q K 4) i=24*r := by
  dsimp only
  have h0 : nr G (fixedNames B L q K 0) i=1+24*nr G (targetTerm B L q) i := by
    unfold nr execute
    simp only [fixedNames,elapsedProgram,run,constN_run,getN]
  have h1 : nr G (fixedNames B L q K 1) i=(2*(G.host i+2)+2)^K :=
    paddedHost_run _ _ _ _ _
  have h2 : nr G (fixedNames B L q K 2) i=bitlen (nr G (fixedNames B L q K 0) i) :=
    bitlenTerm_run _ _ _ _ _
  have h3 : nr G (fixedNames B L q K 3) i=bitlen (nr G (fixedNames B L q K 1) i) :=
    bitlenTerm_run _ _ _ _ _
  refine ⟨h0,h1,h2.trans (congrArg bitlen h0),h3.trans (congrArg bitlen h1),?_⟩
  unfold nr execute
  simp only [fixedNames,run,constN_run,getN]

theorem fixedStrings_values (B L q i : Nat) :
    sr G (fixedStrings B L q 0) i=mark (host (trim (G.input i)) (nr G (targetTerm B L q) i)) ∧
    sr G (fixedStrings B L q 1) i=markedCode q := by
  constructor
  · unfold sr nr execute
    rw [fixedStrings,hostProgram_run]
    rfl
  · exact fixedWord_run _ _ _ _ _ (markedCode_canon q)

/-- A model omitting the larger modular witness omits a specific literal
fixed-code prefix axiom itself, even without adjoining specialized grants. -/
theorem actual_omit_fixedScanner (b e B L q K : Nat) (hq : 0<q)
    (hL : 0<L) (hK : 4≤K) (hscale : 12^e≤K^b)
    (hhost : ∀ i,G.host i=2^((i+1)^L))
    (hguard : ∀ᶠ i in (U : Filter Nat),Guard b e (2^((i+1)^B)+q) (2^((i+1)^L)))
    (hfail : ∀ t : GProgram, Allowed G t → ∀ᶠ i in (U : Filter Nat),
      ¬ModLocal q (2^((i+1)^B)+q) (trim (G.input i)) (sr G t i)) :
    ¬Holds (hull G) (fixedEnv G B L q K) (fixedSEnv G B L q)
      (fixedPrefixGrant b e (markedCode q) (modCode q)) := by
  let n := fixedEnv G B L q K
  let s := fixedSEnv G B L q
  let nr' : NR := fun j=>nr G (fixedNames B L q K j)
  let sr' : SR := fun j=>sr G (fixedStrings B L q j)
  have hn : Nrep nr'=(emb G).nImage n := rfl
  have hs : Srep sr'=(emb G).sImage s := rfl
  have hAnte : Eval (hull G) n s (fixedPrefixAnte b e (markedCode q)) := by
    apply (actual_absolute G _ _ _).mpr
    rw [←hn,←hs,bounded_los]
    apply hguard.mono
    intro i hi
    have hR := target_at_guard G B L q hL hhost i hi.1
    obtain ⟨h0,h1,h2,h3,h4⟩ := fixedNames_values G B L q K i
    obtain ⟨hs0,hs1⟩ := fixedStrings_values G B L q i
    have hpos : 0<nr G (targetTerm B L q) i := by rw [hR]; positivity
    have hg : Guard b e (nr G (targetTerm B L q) i) (G.host i+2) := by
      rw [hR,hhost]
      exact guard_host_mono hi (by omega)
    have hpad := polynomial_host_padding (D:=4) hpos (by decide) hK hscale hg (elapsed_le_poly _ hpos)
    change Eval listModel (natAt nr' i) (strAt sr' i) (pureGuard cnExp b e) ∧
      Eval listModel (natAt nr' i) (strAt sr' i) (wordMatrix (markedCode q) 1) ∧
      (sr' 0 i).length=nr' 4 i+1 ∧ (sr' 0 i).getD (nr' 4 i) false=true
    refine ⟨(pureGuard_standard_exact _ _ _ _).mpr ?_,(wordMatrix_standard _ _ _ _).mpr hs1,?_,?_⟩
    · change 0<nr' 1 i ∧ Guard b e (nr' 0 i) (nr' 1 i) ∧
        nr' 2 i=bitlen (nr' 0 i) ∧ nr' 3 i=bitlen (nr' 1 i)
      dsimp [nr']
      rw [h0,h1,h2,h3]
      exact ⟨by positivity,hpad,rfl,rfl⟩
    · dsimp [sr',nr']
      rw [hs0,h4]
      simp [mark,host_length]
    · dsimp [sr',nr']
      rw [hs0,h4]
      have hm := append_getD_right (host (trim (G.input i)) (nr G (targetTerm B L q) i)) [true] false 0
      simpa [mark,host_length] using hm
  intro h
  obtain ⟨z,hz⟩ := h hAnte
  let t := sName G z
  have hz' := (actual_absolute G _ _ _).mp hz
  have hzrep : Srep (push (sr G t) sr')=(emb G).sImage (push z s) := by
    funext j
    cases j with
    | zero=>exact sName_den G z
    | succ j=>rfl
  rw [←hn,←hzrep,bounded_los] at hz'
  let w := projectionProgram q (targetTerm B L q) t
  have hwallowed : Allowed G w := fun h=>projectionProgram_pure _ _ _ (targetTerm_pure _ _ _) (sName_allowed G z h)
  have hf := hfail w hwallowed
  have hc := (hz'.and hguard).mono (fun i hi=>by
    have hR := target_at_guard G B L q hL hhost i hi.2.1
    obtain ⟨h0,_,_,_,h4⟩ := fixedNames_values G B L q K i
    obtain ⟨hs0,hs1⟩ := fixedStrings_values G B L q i
    let raw := host (trim (G.input i)) (nr G (targetTerm B L q) i)
    have hlen : (natAt nr' i) 4=raw.length := by
      change nr G (fixedNames B L q K 4) i=_
      rw [h4,host_length]
    have hcheck := (fixedPrefixCheck_standard (modCode_valid q hq) _ _ raw hs1 hs0 hlen).mp hi.1
    change checkPackedTrace .search (markedCode q) (mark raw) (nr G (fixedNames B L q K 0) i) (sr G t i)=true at hcheck
    rw [h0] at hcheck
    have hm := projectionProgram_correct G q (targetTerm B L q) t i hq hcheck
    rw [hR] at hm
    exact hm)
  exact (Ultrafilter.eventually_not (f:=U)).mp hf hc

#print axioms projectionProgram_correct
#print axioms fixedNames_values
#print axioms fixedStrings_values
#print axioms actual_omit_fixedScanner
end
end ATG.GuardedResourcePrograms
