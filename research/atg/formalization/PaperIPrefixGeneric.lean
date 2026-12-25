import PaperIPrefixStandard
import PaperIIIModTheory
/-! Actual common-capacity SAT compiler for a general marked output formula,
and the precise modulo-prefix specialization. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
namespace PaperI.PrefixGeneric
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open PaperI.NativeFormula PaperI.PrefixCNF PaperI.PrefixRecord PaperI.PrefixAcquire PaperI.PrefixAssemble PaperI.PrefixInternal PaperI.PrefixAssignment PaperI.PrefixTokens PaperI.PrefixPopulate PaperI.PrefixReverse PaperI.PrefixVerifier PaperI.PrefixBudget
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIIModSyntax ATGPaperIIIModTheory
open scoped Classical

section Generic
variable {M : Model} (F : BasicFacts M) (H : FullFormula.Satisfies M V0.Axiom) (s : SEnv M)
include F H s

/-- Marker extraction property of the actual old-language formula when
interpreted on a declared-length unrepresented bit assignment. -/
def MarkerForcingI (M : Model) (ν : NEnv M) (W : M.Num) (s : SEnv M) (p : Formula) : Prop :=
  ∀ a : M.Num→Prop,VirtualEval M ν W s a p→∃ marker,suc M marker=W∧a marker

/-- Generic true formula produces a represented shifted satisfying
assignment on its actual local gate slots. -/
theorem represented_formula_slotsI (ν : NEnv M) (B : M.Num) (p : Formula) (hp : NoSE p=true)
    (hw : MWell (M.length (s 1)) B (formulaDepth p) (expandM M ν (M.length (s 1)) s p)) :
    let W:=M.length (s 1)
    let d:=formulaDepth p
    let e:=expandM M ν W s p
    ∃ V : M.Str,M.length V=suc M (M.add (M.add W (mspan M B d)) (nv M 2)) ∧
      ¬M.bit M.zero V∧¬M.bit M.one V ∧
      (∀ i,strict M i W→(M.bit (M.add i (nv M 2)) V↔M.bit i (s 1))) ∧
      MSlotsCheck M W B W d e (fun i=>M.bit i V) ∧
      (M.bit (M.add W (nv M 2)) V↔Eval M ν s p) := by
  dsimp only
  let W:=M.length (s 1)
  let d:=formulaDepth p
  let e:=expandM M ν W s p
  let m:=M.add W (mspan M B d)
  obtain ⟨A,hlen,ha,hv⟩:=represented_values_exist M H ν s B d p hp hw
  obtain ⟨V,hl,h0,h1,hshift⟩:=shifted_assignment_exists M H A m
  have hWm : M.le W m := F.B8 _ _
  have hv' : ValueAgreement M W B W d e (fun i=>M.bit i (s 1)) (fun i=>M.bit (M.add i (nv M 2)) V) :=
    fun i hi hj=>(hshift i hj).trans (hv i hi hj)
  have ha' : ∀ i,strict M i W→(M.bit (M.add i (nv M 2)) V↔M.bit i (s 1)) :=
    fun i hi=>(hshift i (strict_le_trans F H s _ _ _ hi hWm)).trans (ha i hi)
  have hcheck :=valueAgreement_check F H s W B W d e _ _ hw ha' hv'
  refine ⟨V,hl,h0,h1,ha',(slotsCheck_iff F H s W B W d e _ hw h0).mpr hcheck,?_⟩
  have hh := (mgateCheck_sound W B W d e _ hw hcheck).trans
    ((tree_eval_localI W B d e hw _ _ ha').trans (expandM_trace F H s ν (s 1) p hp))
  rwa [replaceTrace_self] at hh

theorem formula_global_raw_reverseI (p : Formula) (hp : NoSE p=true) (ν : NEnv M) (W B : M.Num)
    (Z V A : M.Str)
    (hw : MWell W B (formulaDepth p) (expandM M ν W s p))
    (hmarker : MarkerForcingI M ν W s p)
    (hz : let d:=formulaDepth p
      PopulatedTableI M W B (commonD M (commonU M W B d)) (commonLen M (commonU M W B d)) d (expandM M ν W s p) Z)
    (hbits : let d:=formulaDepth p; let U:=commonU M W B d
      ∀ j,strict M j (suc M (MMarkerAddr M (rowsI M B d) (commonLen M U)))→
       (M.bit j V↔MEmitBit M (commonD M U) (rowsI M B d) (commonLen M U) j Z))
    (h : let d:=formulaDepth p
      GlobalRawVerifier M V A (MTokenCount M (rowsI M B d) (commonLen M (commonU M W B d)))) :
    ∃ T : M.Str,M.length T=W ∧
      (∀ j,strict M j W→(M.bit j T↔M.bit (M.add j (nv M 2)) A)) ∧
      Eval M ν (replaceTrace M s T) p := by
  let d:=formulaDepth p
  let e:=expandM M ν W s p
  let a:=fun i=>M.bit (M.add i (nv M 2)) A
  obtain ⟨h0,h1,hrows⟩:=global_verifier_to_physicalI F H s W B d e Z V A hw hz hbits h
  obtain ⟨hslots,hroot⟩:=physical_rows_imply_slotsI F H s W B d e Z V A hw hz hbits h0 h1 hrows
  have hg:= (slotsCheck_iff F H s W B W d e (fun i=>M.bit i A) hw h0).mp hslots
  have he : e.eval a := (mgateCheck_sound W B W d e a hw hg).mp hroot
  have hv : VirtualEval M ν W s a p := (expandM_virtualI F H s ν W a p).mp he
  obtain ⟨marker,hmarker',hb⟩:=hmarker a hv
  obtain ⟨T,hT,hTbits⟩:=shifted_trace_projectionI F H s A W marker hmarker' hb
  refine ⟨T,hT,hTbits,?_⟩
  have he' : e.eval (fun i=>M.bit i T) :=
    (tree_eval_localI W B d e hw a _ (fun i hi=>(hTbits i hi).symm)).mp he
  change (expandM M ν W s p).eval (fun i=>M.bit i T) at he'
  rw [←hT] at he'
  exact (expandM_trace F H s ν T p hp).mp he'

theorem fixed_formula_raw_bridgeI (p : Formula) (hp : NoSE p=true) (ν : NEnv M) (W B : M.Num)
    (Z V : M.Str)
    (hw : MWell W B (formulaDepth p) (expandM M ν W s p))
    (hmarker : MarkerForcingI M ν W s p)
    (hz : let d:=formulaDepth p
      PopulatedTableI M W B (commonD M (commonU M W B d)) (commonLen M (commonU M W B d)) d (expandM M ν W s p) Z)
    (hV : let d:=formulaDepth p
      M.length V=suc M (MMarkerAddr M (rowsI M B d) (commonLen M (commonU M W B d))))
    (hbits : let d:=formulaDepth p; let U:=commonU M W B d
      ∀ j,strict M j (suc M (MMarkerAddr M (rowsI M B d) (commonLen M U)))→
       (M.bit j V↔MEmitBit M (commonD M U) (rowsI M B d) (commonLen M U) j Z)) :
    (∃ A : M.Str,Eval M ν (rawInputs M V A) actualRawVerifierFormula)↔
    (∃ T : M.Str,M.length T=W∧Eval M ν (replaceTrace M s T) p) := by
  let d:=formulaDepth p
  let e:=expandM M ν W s p
  let U:=commonU M W B d
  let L:=commonLen M U
  let D:=commonD M U
  let rows:=rowsI M B d
  let Nn:=MTokenCount M rows L
  constructor
  · rintro ⟨A,hA⟩
    obtain ⟨N',h⟩:=(actualRawVerifierFormula_semI F H (rawInputs M V A) ν).mp hA
    change GlobalRawVerifier M V A N' at h
    have he:=token_count_from_lengthI F H s V Nn N' hV h.1
    subst N'
    obtain ⟨T,hT,_,hEval⟩:=formula_global_raw_reverseI F H s p hp ν W B Z V A hw hmarker hz hbits h
    exact ⟨T,hT,hEval⟩
  · rintro ⟨T,hT,hEval⟩
    let s':=replaceTrace M s T
    have hlen : M.length (s' 1)=W := hT
    have he : expandM M ν (M.length (s' 1)) s' p=e := by
      rw [hlen];exact expandM_replace_traceI F H s ν W T p
    have hw' : MWell (M.length (s' 1)) B d (expandM M ν (M.length (s' 1)) s' p) := by rw [hlen,expandM_replace_traceI F H s];exact hw
    obtain ⟨A,hA,h0,h1,hshift,hslots,hroot⟩:=represented_formula_slotsI F H s' ν B p hp hw'
    change M.length A=suc M (M.add (M.add (M.length (s' 1)) (mspan M B d)) (nv M 2)) at hA
    change MSlotsCheck M (M.length (s' 1)) B (M.length (s' 1)) d (expandM M ν (M.length (s' 1)) s' p) (fun i=>M.bit i A) at hslots
    change (M.bit (M.add (M.length (s' 1)) (nv M 2)) A↔Eval M ν s' p) at hroot
    rw [he,hlen] at hslots
    rw [hlen] at hroot hA
    have hrtrue:=hroot.mpr hEval
    have hrows : ∀ row,strict M row rows→RawHitI M (PhysicalRowCode M V L row) (fun i=>M.bit i A) := by
      intro row hr
      obtain ⟨r,hchoice,hsmall,u,a,b,ha,hcap,hfield⟩:=rowRecord_commonI F H s W B row d e hw hr
      have hrowtok:=rowToken_populatedI F H s W B D L row d e Z hz hr r a b hcap hfield
      have hpop:=all_rows_populatedI F H s W B d e Z hw hz
      exact (physical_raw_clause_satI F H s D rows L row Z V A r u a b (commonLen_posI F H s U)
        hpop hbits hr ha hsmall.hp hsmall.pol hrowtok h0 h1).mpr
          (rowChoice_satI F H s W B D row d e r _ h0 hslots hrtrue hchoice)
    have hg:=physical_to_global_verifierI F H s W B d e Z V A hw hz hV hbits hA h0 h1 hrows
    exact ⟨A,(actualRawVerifierFormula_semI F H (rawInputs M V A) ν).mpr ⟨Nn,hg⟩⟩

/-- The modulo prefix is marked by its first two actual formula conjuncts. -/
theorem mod_marker_forcingI (q : Nat) (ν : NEnv M) (W : M.Num) :
    MarkerForcingI M ν W s (modFormula q) := by
  intro a hh
  let area := mterm M ν W s ((mul (succ (free 0)) (numeral q)) 0)
  change W=suc M area∧(strict M area W∧a area)∧_ at hh
  exact ⟨area,hh.1.symm,hh.2.1.2⟩

omit F H s in
theorem mod_noSE (q : Nat) : NoSE (modFormula q)=true := by
  simp [modFormula,addr,nextRel,NoSE,NativeFormula.and,NativeFormula.or,imp,NativeFormula.not,iff,
    eq,lt,bit,all,existsN,free,len,succ,add,mul,numeral,zero,one]

def modWidthI (M : Model) (q : Nat) (t : M.Num) := suc M (M.mul (suc M t) (nv M q))
def modMajorantI (M : Model) (q : Nat) (t : M.Num) (X : M.Str) :=
  M.add (M.add (M.add (nv M 2) t) (modWidthI M q t)) (M.length X)

theorem modMajorant_boundsI (q : Nat) (t : M.Num) (X : M.Str) :
    M.le (nv M 2) (modMajorantI M q t X)∧
    M.le t (modMajorantI M q t X)∧M.le (modWidthI M q t) (modMajorantI M q t X)∧
    M.le (M.length X) (modMajorantI M q t X) := by
  unfold modMajorantI
  have h1:=F.B8 (nv M 2) t
  have ht : M.le t (M.add (nv M 2) t) := by rw [add_comm F H s];exact F.B8 _ _
  have hW : M.le (modWidthI M q t) (M.add (M.add (nv M 2) t) (modWidthI M q t)) := by rw [add_comm F H s];exact F.B8 _ _
  exact ⟨le_trans F H s _ _ _ h1 (le_trans F H s _ _ _ (F.B8 _ _) (F.B8 _ _)),
    le_trans F H s _ _ _ ht (le_trans F H s _ _ _ (F.B8 _ _) (F.B8 _ _)),
    le_trans F H s _ _ _ hW (F.B8 _ _),
    by rw [add_comm F H s _ (M.length X)];exact F.B8 _ _⟩

theorem modFormula_given_lengthI (q : Nat) (t : M.Num) (X Z : M.Str)
    (h : Eval M (fun _=>t) (fun i=>if i=0 then X else Z) (modFormula q)) :
    M.length Z=modWidthI M q t := by
  change M.length Z=suc M (M.mul (suc M t) (evalTerm M (fun _=>t) (fun i=>if i=0 then X else Z) (natTerm q))) ∧ _ at h
  rw [ATGPaperIIIModEntail.evalNatTerm_generic] at h
  exact h.1

theorem modFormula_Holds_MOD_I (q : Nat) (t : M.Num) (X : M.Str) :
    (∃ Z : M.Str,M.length Z=modWidthI M q t∧Eval M (fun _=>t) (replaceTrace M (fun _=>X) Z) (modFormula q))↔
      Holds M (fun _=>t) (fun _=>X) (MOD q) := by
  have he : ∀ Z : M.Str,Eval M (fun _=>t) (replaceTrace M (fun _=>X) Z) (modFormula q)↔
      Eval M (fun _=>t) (fun i=>if i=0 then X else Z) (modFormula q) := by
    intro Z
    apply formula_local (M:=M) (modFormula q) (modFormula_scoped q)
    · intro i hi;rfl
    · intro i hi;have hi':i=0∨i=1:=by omega
      rcases hi' with rfl|rfl <;> rfl
  have hs : ∀ Z : M.Str,Eval M (fun _=>t) (push Z (fun _=>X)) (modMatrix q)↔
      Eval M (fun _=>t) (fun i=>if i=0 then X else Z) (modFormula q) := by
    intro Z
    rw [modMatrix,eval_subBound]
    have he' : subSEnv M (push Z (fun _=>X)) (fun i=>if i=0 then 1 else 0)=(fun i=>if i=0 then X else Z) := by
      funext i;by_cases hi : i=0 <;> simp [subSEnv,Function.comp_def,hi,push]
    rw [he'];rfl
  constructor
  · rintro ⟨Z,hlen,h⟩
    exact ⟨Z,(hs Z).mpr ((he Z).mp h)⟩
  · rintro ⟨Z,h⟩
    have hh:=(hs Z).mp h
    exact ⟨Z,modFormula_given_lengthI F H s q t X Z hh,(he Z).mpr hh⟩

/-- Actual common-capacity modulo prefix emitter in an arbitrary bare V0
model. It does not request a prefix array, use a scanner, or use SAT as
an oracle to construct its marked CNF. -/
theorem mod_prefix_raw_compilerI (q : Nat) (t : M.Num) (X : M.Str) :
    let ν : NEnv M:=fun _=>t
    let p:=modFormula q
    let d:=formulaDepth p
    let W:=modWidthI M q t
    let S:=modMajorantI M q t X
    let B:=mpow M S (fanDegree p)
    let U:=commonU M W B d
    let L:=commonLen M U
    let D:=commonD M U
    let rows:=rowsI M B d
    ∃ Z V : M.Str,PopulatedTableI M W B D L d (expandM M ν W (fun _=>X) p) Z∧
      M.length V=suc M (MMarkerAddr M rows L)∧
      (∀ j,strict M j (M.length V)→(M.bit j V↔MEmitBit M D rows L j Z))∧
      ((∃ A : M.Str,Eval M ν (rawInputs M V A) actualRawVerifierFormula)↔
        Holds M ν (fun _=>X) (MOD q)) := by
  dsimp only
  let s':SEnv M:=fun _=>X
  let ν : NEnv M:=fun _=>t
  let p:=modFormula q
  let d:=formulaDepth p
  let W:=modWidthI M q t
  let S:=modMajorantI M q t X
  let B:=mpow M S (fanDegree p)
  let U:=commonU M W B d
  let L:=commonLen M U
  let D:=commonD M U
  let rows:=rowsI M B d
  obtain ⟨hS,ht,hW,hX⟩:=modMajorant_boundsI F H s q t X
  have he : (fun i : Nat=>if i=0 then t else if i=1 then t else if i=2 then t else t)=ν := by funext i;simp [ν]
  obtain ⟨hwell,Z,V,hZ,hV,hbits⟩:=prefix_raw_compilerI F H s' p (mod_noSE q) S W t t t t hS hW ht ht ht ht (fun _=>hX)
  rw [he] at hwell hZ
  refine ⟨Z,V,hZ,hV,hbits,?_⟩
  have hh := fixed_formula_raw_bridgeI F H s' p (mod_noSE q) ν W B Z V hwell
    (mod_marker_forcingI F H s' q ν W) hZ hV (by dsimp only;intro j hj;exact hbits j (hV.symm ▸ hj))
  exact hh.trans (modFormula_Holds_MOD_I F H s q t X)

end Generic

section StandardMod
open PaperI.PrefixStandard ATG.PaperII PaperI.Native
open ATG.StandardV0 ATG.CanonicalStrings
abbrev CM := stdCanonical
abbrev SH := std_satisfies_V0

/-- Uniform exact common-capacity standard modulo-prefix compiler.
The only unknown bits are the modulo tableau; no native scanner is used. -/
noncomputable def modCommonCompiler (q t : Nat) (X : Word) : Word :=
  let W:=(t+1)*q+1
  let S:=2+t+W+X.length
  let p:=modFormula q
  let d:=formulaDepth p
  let B:=S^fanDegree p
  let U:=W+span B d+B+8
  let N:=U+2+U*U
  let L:=5+N+(U*(N+3)+U*(U*U))+6
  let D:=L+N+U
  encodeCNF (descriptorCNF (selectedTable W B d D L (expand X X W (fun _=>t) p)))

theorem std_modWidth_value (q t : Nat) :
    (show Nat from modWidthI CM q t)=(t+1)*q+1 := by
  change (t+1)*(show Nat from nv CM q)+1=_
  rw [std_nvI]

theorem std_modMajorant_value (q t : Nat) (X : CM.Str) :
    (show Nat from modMajorantI CM q t X)=2+t+((t+1)*q+1)+X.val.length := by
  change (show Nat from nv CM 2)+t+(show Nat from modWidthI CM q t)+X.val.length=_
  rw [std_nvI,std_modWidth_value]

theorem std_mod_expandI (q t W : Nat) (X : CM.Str) :
    expandM CM (fun _=>t) W (stdStrings X X) (modFormula q)=
      expandM CM (fun _=>t) W (fun _=>X) (modFormula q) := by
  let s : SEnv CM:=fun _=>X
  let E : CM.Str:=⟨[],Or.inl rfl⟩
  have he : stdStrings X X=replaceTrace CM s E := by
    funext i;unfold stdStrings replaceTrace s
    by_cases hi : i=0
    · simp [hi]
    · by_cases h1 : i=1 <;> simp [hi,h1,E]
  rw [he]
  exact expandM_replace_traceI (F s) SH s (fun _=>t) W E (modFormula q)

theorem std_mod_wellI (q t : Nat) (X : CM.Str) :
    let W:=(show Nat from modWidthI CM q t)
    let S:=(show Nat from modMajorantI CM q t X)
    let B:=(show Nat from mpow CM S (fanDegree (modFormula q)))
    Well W B (formulaDepth (modFormula q)) (expand X.val X.val W (fun _=>t) (modFormula q)) := by
  dsimp only
  have hS : 2≤(show Nat from modMajorantI CM q t X) := by rw [std_modMajorant_value];omega
  have hW : (show Nat from modWidthI CM q t)≤(show Nat from modMajorantI CM q t X) := by rw [std_modWidth_value,std_modMajorant_value];omega
  have hX : X.val.length≤(show Nat from modMajorantI CM q t X) := by rw [std_modMajorant_value];omega
  have ht : t≤(show Nat from modMajorantI CM q t X) := by rw [std_modMajorant_value];omega
  have hfan := fanout_exp_bound X.val X.val (show Nat from modWidthI CM q t) (show Nat from modMajorantI CM q t X)
    hS hW hX hX (fun _=>t) (fun _=>ht) (modFormula q)
  have heB : mpow CM (modMajorantI CM q t X) (fanDegree (modFormula q)) = (show CM.Num from (show Nat from modMajorantI CM q t X)^fanDegree (modFormula q)) := std_mpowI _ _
  rw [heB]
  exact well_dimensions _ _ _ _ (expand_atoms _ _ _ _ _) hfan (depth_expand _ _ _ _ _)

/-- Exact standard C_t identity for any represented compiler outputs from
mod_prefix_raw_compilerI in the canonical standard model. -/
theorem std_mod_emitted_word_exactI (q t : Nat) (X Z V : CM.Str)
    (hz : let W:=modWidthI CM q t;let B:=mpow CM (modMajorantI CM q t X) (fanDegree (modFormula q))
      let d:=formulaDepth (modFormula q);let U:=commonU CM W B d
      PopulatedTableI CM W B (commonD CM U) (commonLen CM U) d (expandM CM (fun _=>t) W (fun _=>X) (modFormula q)) Z)
    (hV : let W:=modWidthI CM q t;let B:=mpow CM (modMajorantI CM q t X) (fanDegree (modFormula q))
      let d:=formulaDepth (modFormula q);let U:=commonU CM W B d
      CM.length V=suc CM (MMarkerAddr CM (rowsI CM B d) (commonLen CM U)))
    (hbits : let W:=modWidthI CM q t;let B:=mpow CM (modMajorantI CM q t X) (fanDegree (modFormula q))
      let d:=formulaDepth (modFormula q);let U:=commonU CM W B d
      ∀ j,strict CM j (CM.length V)→(CM.bit j V↔MEmitBit CM (commonD CM U) (rowsI CM B d) (commonLen CM U) j Z)) :
    V.val=modCommonCompiler q t X.val := by
  let s : SEnv CM:=fun _=>X
  let W:=modWidthI CM q t
  let S:=modMajorantI CM q t X
  let p:=modFormula q
  let d:=formulaDepth p
  let B:=mpow CM S (fanDegree p)
  let U:=commonU CM W B d
  let L:=commonLen CM U
  let D:=commonD CM U
  obtain ⟨hS,ht,hW,hX⟩:=modMajorant_boundsI (F s) SH s q t X
  have hwell := expandM_wellI (F s) SH s S W (fun _=>t) hS hW (fun _=>ht) (fun _=>hX) p
  have hw := std_mod_wellI q t X
  have he := std_mod_expandI q t W X
  have hwell' : MWell W B d (expandM CM (fun _=>t) W (stdStrings X X) p) := by rw [he];exact hwell
  have hz' : PopulatedTableI CM W B D L d (expandM CM (fun _=>t) W (stdStrings X X) p) Z := by rw [he];exact hz
  have hh := std_emitted_word_exactI X X p (mod_noSE q) (fun _=>t) W B d Z V hwell' hw hz' hV hbits
  rw [hh]
  have hW' : (show Nat from W)=(t+1)*q+1 := std_modWidth_value q t
  have hB' : (show Nat from B)=(2+t+((t+1)*q+1)+X.val.length)^fanDegree p := by
    change (show Nat from mpow CM S (fanDegree p))=_
    rw [std_mpowI]
    change (show Nat from modMajorantI CM q t X)^fanDegree p=_
    rw [std_modMajorant_value]
  simp only [modCommonCompiler,std_commonD_value,std_commonLen_value,std_commonU_value]
  change _=_
  rw [hW',hB']

theorem std_mod_common_literal_exactI (q t : Nat) (X : CM.Str) (a : Word) :
    let V:=modCommonCompiler q t X.val
    Eval listModel (fun _=>t) (fun i=>if i=0 then V else mark a) actualRawVerifierFormula↔
      RawParser.verify V (mark a)=true := by
  dsimp only
  let s : SEnv CM:=fun _=>X
  let W:=modWidthI CM q t
  let S:=modMajorantI CM q t X
  let p:=modFormula q
  let d:=formulaDepth p
  let B:=mpow CM S (fanDegree p)
  let U:=commonU CM W B d
  let L:=commonLen CM U
  let D:=commonD CM U
  obtain ⟨Z,V,hz,hV,hbits,hbridge⟩:=mod_prefix_raw_compilerI (F s) SH s q t X
  have hEq:=std_mod_emitted_word_exactI q t X Z V hz hV hbits
  obtain ⟨hS,ht,hW,hX⟩:=modMajorant_boundsI (F s) SH s q t X
  have hwell:=expandM_wellI (F s) SH s S W (fun _=>t) hS hW (fun _=>ht) (fun _=>hX) p
  have hw:=std_mod_wellI q t X
  have he:=std_mod_expandI q t W X
  have hwell' : MWell W B d (expandM CM (fun _=>t) W (stdStrings X X) p) := by rw [he];exact hwell
  have hz' : PopulatedTableI CM W B D L d (expandM CM (fun _=>t) W (stdStrings X X) p) Z := by rw [he];exact hz
  have hparser:=std_actualRawParser_agreementI X X p (mod_noSE q) (fun _=>t) W B d Z V a hwell' hw hz' hV hbits
  let A : CM.Str:=⟨mark a,std_mark_canon a⟩
  have heval:=std_evalI (fun _=>t) (rawInputs CM V A) actualRawVerifierFormula
  have henv : (fun i=>(rawInputs CM V A i).val)=(fun i=>if i=0 then V.val else mark a) := by
    funext i;unfold rawInputs;split <;> rfl
  rw [henv] at heval
  have hh:=heval.symm.trans hparser
  rw [hEq] at hh
  exact hh

theorem std_modCommonCompiler_sat (q : Nat) (hq : 0<q) (t : Nat) (X : CM.Str) :
    ∃ a : Word,RawParser.verify (modCommonCompiler q t X.val) (mark a)=true := by
  let s : SEnv CM:=fun _=>X
  obtain ⟨Z,V,hz,hV,hbits,hbridge⟩:=mod_prefix_raw_compilerI (F s) SH s q t X
  obtain ⟨A,hA⟩:=hbridge.mpr (std_MOD_holds q hq (fun _=>t) s)
  obtain ⟨N,h⟩:=(actualRawVerifierFormula_semI (F (rawInputs CM V A)) SH (rawInputs CM V A) (fun _=>t)).mp hA
  obtain ⟨cap,hA_len,hmark,_,_,_⟩:=h.2.2.2
  have hn : A.val≠[] := by
    intro he;change A.val.length=(show Nat from cap)+1+1 at hA_len;simp [he] at hA_len
  obtain ⟨a,ha⟩:=std_assignment_markI A hn
  subst A
  have hEq:=std_mod_emitted_word_exactI q t X Z V hz hV hbits
  have heval:=(std_evalI (fun _=>t) (rawInputs CM V ⟨mark a,std_mark_canon a⟩) actualRawVerifierFormula).mp hA
  have henv : (fun i=>(rawInputs CM V ⟨mark a,std_mark_canon a⟩ i).val)=(fun i=>if i=0 then V.val else mark a) := by
    funext i;unfold rawInputs;split <;> rfl
  rw [henv,hEq] at heval
  exact ⟨a,(std_mod_common_literal_exactI q t X a).mp heval⟩

end StandardMod
#print axioms represented_formula_slotsI
#print axioms formula_global_raw_reverseI
#print axioms fixed_formula_raw_bridgeI
#print axioms mod_marker_forcingI
#print axioms mod_noSE
#print axioms modMajorant_boundsI
#print axioms modFormula_given_lengthI
#print axioms modFormula_Holds_MOD_I
#print axioms mod_prefix_raw_compilerI
#print axioms std_modWidth_value
#print axioms std_modMajorant_value
#print axioms std_mod_expandI
#print axioms std_mod_wellI
#print axioms std_mod_emitted_word_exactI
#print axioms std_mod_common_literal_exactI
#print axioms std_modCommonCompiler_sat
end PaperI.PrefixGeneric
