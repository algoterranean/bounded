import PaperIHardCompilerArgs
import PaperIHardTraceOmission
import PaperIHardReservedTerminal

/-! The actual represented variable-code prefix-CNF family in the same
hard advice hull. Its coordinate words are the corresponding standard
common compiler; its top UNSAT (internal) follows from actual omitted
path extraction. Only genuine initial and one-row prefix construction
remain for the boundary argument. -/
namespace PaperI.HardNative
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATG.NonstandardArithmetic ATG.NonstandardStrings ATG.CanonicalStrings Filter
open ATG.GuardedAdviceHull ATG.GuardedAdvicePrograms ATG.GuardedModuloCompiler ATG.StandardV0
open PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.TerminalAmbient
open PaperI.PrefixCNF PaperI.PrefixVerifier PaperI.PrefixGeneric PaperI.PrefixInternal PaperI.PrefixPopulate PaperI.PrefixStandard PaperI.PrefixBudget
open PaperI.OrdinaryVerifier PaperI.ActualDecisionSyntax
noncomputable section
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

def hardPrefixNums (G : AdviceSeed) (q b n : AProgram) (j : (hull G).Num) :=
  nTuple (namedNum G q) (namedNum G b) (namedNum G n) j
def hardPrefixStrs (G : AdviceSeed) (E F : AProgram) :=
  sTuple (namedStr G E) (defaultStr G) (namedStr G F)
def hardPrefixArgs (G : AdviceSeed) (q b n E F : AProgram) (j : (hull G).Num) :=
  hardArgs (hull G) (hardPrefixNums G q b n j) (hardPrefixStrs G E F)
def hardPrefixFamily (G : AdviceSeed) (q b n E F : AProgram) (j : (hull G).Num) : (hull G).Str :=
  hardCompilerRaw (hull G) (actual_satisfies_V0 G) (hardPrefixArgs G q b n E F j) (hardPrefixStrs G E F)

theorem hardPrefixFamily_correct (G : AdviceSeed) (q b n E F : AProgram) (j : (hull G).Num) :
    RawValidI (hull G) (hardPrefixFamily G q b n E F j) ∧
    (OrdinarySatI (hull G) (hardPrefixFamily G q b n E F j) ↔
      ∃ W : (hull G).Str, (hull G).length W=(hardPrefixArgs G q b n E F j) 4 ∧
        Eval (hull G) (hardPrefixNums G q b n j)
          (sTuple (namedStr G E) W (namedStr G F)) (validNativeTraceFormula .search)) := by
  let M:=hull G
  let ν:=hardPrefixNums G q b n j
  let s:=hardPrefixStrs G E F
  let a:=hardPrefixArgs G q b n E F j
  have hv : ∀ i,ν i=ν (min i 3) := by
    intro i;by_cases hi:i<3
    · rw [Nat.min_eq_left (by omega : i≤3)]
    · rw [Nat.min_eq_right (by omega : (3 : Nat) ≤ i)]
      simp [ν,hardPrefixNums,nTuple,show i ≠ 0 by omega,show i ≠ 1 by omega,show i ≠ 2 by omega]
  have hs : ∀ i,M.length (s i)=M.length (s 0)∨M.length (s i)=M.length (s 2)∨M.length (s i)=M.zero := by
    intro i
    by_cases h0:i=0
    · subst i;exact Or.inl rfl
    · by_cases h1:i=1
      · subst i;exact Or.inr (Or.inr rfl)
      · exact Or.inr (Or.inl (by simp [s,hardPrefixStrs,sTuple,h0,h1]))
  have hc:=hardArgs_common M ν s
  dsimp only at hc
  have hL : a 6=commonLen M (commonU M (a 4) (a 5) (formulaDepth (validNativeTraceFormula .search))) := by
    change hardArgs M ν s 6=_
    rw [show a 4=evalTerm M ν s hardWTerm from hc.2.2.2.2.1,
      show a 5=mpow M (evalTerm M ν s hardSTerm) (fanDegree (validNativeTraceFormula .search)) from hc.2.2.2.2.2.1]
    exact hc.2.2.2.2.2.2.1
  have hD : a 7=commonD M (commonU M (a 4) (a 5) (formulaDepth (validNativeTraceFormula .search))) := by
    change hardArgs M ν s 7=_
    rw [show a 4=evalTerm M ν s hardWTerm from hc.2.2.2.2.1,
      show a 5=mpow M (evalTerm M ν s hardSTerm) (fanDegree (validNativeTraceFormula .search)) from hc.2.2.2.2.2.1]
    exact hc.2.2.2.2.2.2.2
  have hw:=hardArgs_well M (actual_satisfies_V0 G) ν s hv hs
  have hh:=hardCompiler_correct M (actual_satisfies_V0 G) a s hw hL hD
  refine ⟨hh.1,hh.2.trans ?_⟩
  have hν : (fun i=>a (min i 3))=ν := by
    funext i;rw [hv i]
    by_cases hi:i<3
    · interval_cases i <;> first | exact hc.1 | exact hc.2.1 | exact hc.2.2.1
    · rw [Nat.min_eq_right (by omega : (3 : Nat) ≤ i)]
      exact hc.2.2.2.1
  rw [hν]
  have he (W : M.Str) : replaceTrace M s W=sTuple (namedStr G E) W (namedStr G F) := by
    funext i;by_cases h0:i=0 <;> by_cases h1:i=1 <;> simp [replaceTrace,s,sTuple,hardPrefixStrs,h0,h1]
  simp only [he]
  rfl

def hardPrefixStandard (G : AdviceSeed) (q b n E F : AProgram) (j : Nat→Nat) (i : Nat) : List Bool :=
  let ν:=nTuple (nr G q i) (nr G b i) (nr G n i) (j i)
  let s : SEnv stdCanonical:=sTuple ⟨sr G E i,sr_canon G E i⟩ ⟨[],Or.inl rfl⟩ ⟨sr G F i,sr_canon G F i⟩
  (hardCompilerRaw stdCanonical std_satisfies_V0 (hardArgs stdCanonical ν s) s).val

theorem hardPrefixFamily_coordinates (G : AdviceSeed) (q b n E F : AProgram) (j : (hull G).Num) :
    (emb G).str (hardPrefixFamily G q b n E F j)=
      ofStrings (hardPrefixStandard G q b n E F (nr G (nName G j))) := by
  let R : NR:=nTuple (nr G q) (nr G b) (nr G n) (nr G (nName G j))
  let S : SR:=sTuple (sr G E) (fun _=>[]) (sr G F)
  let ν:=hardPrefixNums G q b n j
  let s:=hardPrefixStrs G E F
  let a:=hardPrefixArgs G q b n E F j
  have hn:Nrep R=(emb G).nImage ν := by
    funext i
    by_cases h0:i=0 <;> by_cases h1:i=1 <;> by_cases h2:i=2 <;>
      simp [Nrep,R,ν,nTuple,hardPrefixNums,HullEmbedding.nImage,h0,h1,h2,emb,namedNum,nDen]
    exact nName_den G j
  have hs:Srep S=(emb G).sImage s := by
    funext i
    by_cases h0:i=0 <;> by_cases h1:i=1 <;>
      simp [Srep,S,s,sTuple,hardPrefixStrs,HullEmbedding.sImage,h0,h1,emb,namedStr,sDen,defaultStr,sr,execute,runA]
    rfl
  have hcan : ∀ k i,Canon (S k i) := by
    intro k i
    by_cases h0:k=0
    · subst k;exact sr_canon G E i
    · by_cases h1:k=1
      · subst k;exact Or.inl rfl
      · simpa [S,sTuple,h0,h1] using sr_canon G F i
  have ha := hardArgs_coords G ν s R S hn hs
  have hh:=hardCompilerRaw_coordinates G a s _ S hcan ha hs
  refine hh.trans ((str_seq_eq _ _).mpr (Filter.Eventually.of_forall fun i=>?_))
  have hNs : natAt (fun k i=>hardArgs stdModel (natAt R i) (strAt S i) k) i=
      hardArgs stdCanonical (nTuple (nr G q i) (nr G b i) (nr G n i) (nr G (nName G j) i))
        (canonicalAt S hcan i) := by
    funext k
    have hNum : natAt R i=nTuple (nr G q i) (nr G b i) (nr G n i) (nr G (nName G j) i) := by
      funext u;by_cases h0:u=0 <;> by_cases h1:u=1 <;> by_cases h2:u=2 <;> simp [natAt,R,nTuple,h0,h1,h2]
    change evalTerm stdModel (natAt R i) (strAt S i) (hardArgsTerm k)=_
    rw [hNum]
    exact (std_termI (nTuple (nr G q i) (nr G b i) (nr G n i) (nr G (nName G j) i)) (canonicalAt S hcan i) (hardArgsTerm k)).symm
  have hSs : canonicalAt S hcan i=
      sTuple (⟨sr G E i,sr_canon G E i⟩ : stdCanonical.Str) ⟨[],Or.inl rfl⟩ ⟨sr G F i,sr_canon G F i⟩ := by
    funext k;apply Subtype.ext
    by_cases h0:k=0 <;> by_cases h1:k=1 <;> simp [canonicalAt,S,sTuple,h0,h1]
  rw [hNs,hSs]
  rfl

#print axioms hardPrefixFamily_correct
#print axioms hardPrefixFamily_coordinates
end
end PaperI.HardNative
