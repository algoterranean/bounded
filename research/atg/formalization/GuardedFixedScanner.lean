import GuardedPackedWitness

namespace ATG.GuardedResourcePrograms
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.NonstandardArithmetic ATG.NonstandardStrings
open ATG.StandardV0 ATG.CanonicalStrings ATG.CoordinateResourcePrograms ATG.BoundedSelectorEval
open ATG.GuardedPureMod ATG.GuardedGateCompiler ATG.GuardedPrefixTruthTable
open ATGPaperIIITrace ATGPaperIIIPureBitLength ATGPaperIIICNExponent ATGPaperIIIModSyntax
open ATGPaperIIIModNative ATGPaperIIINativeScanFormula PaperI.Native PaperI.NativeFormula
open Filter
noncomputable section

def fixedWord (E : Bits) : GProgram :=
  .comp (fixedOne (trueIndices E) (free 0) 0) .nilN .nilS (constN E.length)

theorem fixedWord_pure (E : Bits) : Pure (fixedWord E) :=
  ⟨trivial,trivial,constN_pure _⟩

theorem fixedWord_run (m : Nat) (H : Nat→Nat) (n : Nat) (X E : Bits) (hE : Canon E) :
    getS (run m H n X (fixedWord E))=E := by
  unfold fixedWord
  simp only [run,constN_run,getN,getS]
  apply canon_ext (trim_canon _) hE
  intro i
  by_cases hi : i<E.length
  · rw [comp_trim_bit _ _ _ _ _ hi,fixedOne_raw_eval]
    change i∈trueIndices E ↔ ATG.NonstandardStrings.rawBit i E
    rw [trueIndices_iff]
    simp [ATG.NonstandardStrings.rawBit,List.getD_eq_getElem?_getD]
  · have hlen := (trim_length (comp (fixedOne (trueIndices E) (free 0) 0)
        (numEnv (.nums [])) (strEnv (.strs [])) E.length)).trans_eq (comp_length _ _ _ _)
    exact ⟨fun h=>(hi ((rawBit_lt h).trans_le hlen)).elim,fun h=>(hi (rawBit_lt h)).elim⟩

def powerProgram (x : GProgram) : Nat→GProgram
  | 0=>.one
  | k+1=>.mul (powerProgram x k) x

theorem powerProgram_pure (x : GProgram) (hx : Pure x) (k : Nat) : Pure (powerProgram x k) := by
  induction k with
  | zero=>trivial
  | succ k ih=>exact ⟨ih,hx⟩

theorem powerProgram_run (m : Nat) (H : Nat→Nat) (n : Nat) (X : Bits) (x : GProgram) (k : Nat) :
    getN (run m H n X (powerProgram x k))=(getN (run m H n X x))^k := by
  induction k with
  | zero=>rfl
  | succ k ih=>
    change getN (run m H n X (powerProgram x k))*getN (run m H n X x)=_
    rw [ih,pow_succ]

def paddedHost (K : Nat) : GProgram := powerProgram (.add (.mul (constN 2) .base) (constN 2)) K

theorem paddedHost_pure (K : Nat) : Pure (paddedHost K) :=
  powerProgram_pure (.add (.mul (constN 2) .base) (constN 2)) ⟨⟨constN_pure 2,trivial⟩,constN_pure 2⟩ K

theorem paddedHost_run (m : Nat) (H : Nat→Nat) (n : Nat) (X : Bits) (K : Nat) :
    getN (run m H n X (paddedHost K))=(2*(n+2)+2)^K := by
  rw [paddedHost,powerProgram_run]
  simp [run,constN_run,getN]

theorem elapsed_le_poly (r : Nat) (hr : 0<r) : 1+24*r≤(2*r+2)^4 := by
  have h₁ : 4≤2*r+2 := by omega
  have h₂ : 16≤(2*r+2)^2 := by exact Nat.pow_le_pow_left h₁ 2
  have h₃ : 2*r≤(2*r+2)^2 := by nlinarith
  have h₄ := Nat.mul_le_mul h₂ h₃
  rw [←pow_add] at *
  nlinarith

def fixedNames (B L q K : Nat) : Nat→GProgram
  | 0=>elapsedProgram (targetTerm B L q)
  | 1=>paddedHost K
  | 2=>bitlenTerm (elapsedProgram (targetTerm B L q))
  | 3=>bitlenTerm (paddedHost K)
  | 4=>.mul (constN 24) (targetTerm B L q)
  | _=>.zero

theorem fixedNames_pure (B L q K j : Nat) : Pure (fixedNames B L q K j) := by
  have hr := targetTerm_pure B L q
  have he : Pure (elapsedProgram (targetTerm B L q)) := ⟨trivial,⟨constN_pure 24,hr⟩⟩
  match j with
  | 0=>exact he
  | 1=>exact paddedHost_pure _
  | 2=>exact bitlenTerm_pure _ he
  | 3=>exact bitlenTerm_pure _ (paddedHost_pure _)
  | 4=>exact ⟨constN_pure 24,hr⟩
  | j+5=>trivial

def fixedStrings (B L q : Nat) : Nat→GProgram
  | 0=>hostProgram (targetTerm B L q) .input
  | 1=>fixedWord (markedCode q)
  | _=>.empty

theorem fixedStrings_pure (B L q j : Nat) : Pure (fixedStrings B L q j) := by
  match j with
  | 0=>exact hostProgram_pure _ _ (targetTerm_pure _ _ _) trivial
  | 1=>exact fixedWord_pure _
  | j+2=>trivial

theorem markedCode_canon (q : Nat) : Canon (markedCode q) := by
  exact Or.inr (by simp only [markedCode,mark,List.getLast?_append]; simp)

def fixedEnv (G : GuardedSeed) (B L q K : Nat) : NEnv (hull G) :=
  fun j=>namedNum G (fixedNames B L q K j) (fun _=>fixedNames_pure B L q K j)
def fixedSEnv (G : GuardedSeed) (B L q : Nat) : SEnv (hull G) :=
  fun j=>namedStr G (fixedStrings B L q j) (fun _=>fixedStrings_pure B L q j)

#print axioms fixedWord_run
#print axioms powerProgram_run
#print axioms paddedHost_run
#print axioms elapsed_le_poly
#print axioms fixedNames_pure
#print axioms fixedStrings_pure
#print axioms markedCode_canon
end
end ATG.GuardedResourcePrograms
