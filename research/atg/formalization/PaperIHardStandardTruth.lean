import PaperIHardStandardBound

/-! Canonical standard truth of the literal original lower sentence under
actual fixed-clock native search failure. No claim on standard P vs NP
is needed for this semantic bridge. Conversely a false literal sentence
provides a genuinely valid native fixed-clock complete search solver. -/
namespace PaperI.HardNative
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.StandardV0
open ATG.PaperII ATG.PaperII.RawParser
open PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.DynamicProof PaperI.TransitionProof PaperI.LiveProof
open PaperI.PrefixStandard PaperI.VirtualWordSyntax PaperI.InvalidSearchTrace
noncomputable section
set_option maxHeartbeats 3000000

def fixedClockSuccess (d : Nat) (C : Code) (f : Bits) (cs : List Config) : Prop :=
  let T:=(f.length+2)^d
  let c:=cs.getD T (initial .search (some C) T)
  c.state=C.q∧verify (mark f) (mark c.output)=true

def FixedFailureAt (d : Nat) (C : Code) : Prop :=
  ∃ f w : Bits,∃ cs : List Config,verify (mark f) (mark w)=true ∧
    checkRows .search (some C) f ((f.length+2)^d) cs=true ∧ ¬fixedClockSuccess d C f cs

def NativeFixedFailure (d : Nat) : Prop :=
  ∀ E C,parseMarked .search E=some C→FixedFailureAt d C

def FixedSuccessAt (d : Nat) (C : Code) : Prop :=
  ∀ f w : Bits,∀ cs : List Config,verify (mark f) (mark w)=true→
    checkRows .search (some C) f ((f.length+2)^d) cs=true→fixedClockSuccess d C f cs

def NativeFixedSolver (d : Nat) : Prop :=
  ∃ E : Bits,∃ C : Code,parseMarked .search E=some C∧FixedSuccessAt d C

theorem fixedSuccess_iff_no_failure (d : Nat) (C : Code) :
    FixedSuccessAt d C↔¬FixedFailureAt d C := by
  constructor
  · intro h
    rintro ⟨f,w,cs,hv,hc,hf⟩
    exact hf (h f w cs hv hc)
  · intro h f w cs hv hc
    by_cases hs:fixedClockSuccess d C f cs
    · exact hs
    · exact (h ⟨f,w,cs,hv,hc,hs⟩).elim

theorem nativeSolver_iff_not_failure (d : Nat) :
    NativeFixedSolver d↔¬NativeFixedFailure d := by
  constructor
  · rintro ⟨E,C,hp,hs⟩ h
    exact (fixedSuccess_iff_no_failure d C).mp hs (h E C hp)
  · intro h
    by_cases hsol:NativeFixedSolver d
    · exact hsol
    · exfalso
      apply h
      intro E C hp
      by_cases hf:FixedFailureAt d C
      · exact hf
      · exact (hsol ⟨E,C,hp,(fixedSuccess_iff_no_failure d C).mpr hf⟩).elim

theorem standard_legal_witness (d : Nat) (E : stdCanonical.Str) (C : Code)
    (hp:parseMarked .search E.val=some C) (hf:FixedFailureAt d C) :
    ∃ Y Z : stdCanonical.Str,∃ m l T n b q : Nat,
      (stdCanonical.le m (lowerBoundValue stdCanonical d E Z Y) ∧
       stdCanonical.le l (lowerBoundValue stdCanonical d E Z Y) ∧
       stdCanonical.le T (lowerBoundValue stdCanonical d E Z Y) ∧
       stdCanonical.le n (lowerBoundValue stdCanonical d E Z Y) ∧
       stdCanonical.le b (lowerBoundValue stdCanonical d E Z Y) ∧
       stdCanonical.le q (lowerBoundValue stdCanonical d E Z Y)) ∧
      Eval stdCanonical (lowerNums stdCanonical q b n T l m) (lowerPhysical stdCanonical E Z Y)
        (lowerProjectedBody d) := by
  obtain ⟨f,w,cs,hv,hc,hf⟩:=hf
  let T:=(f.length+2)^d
  let c:=cs.getD T (initial .search (some C) T)
  let Y:stdCanonical.Str:=⟨pairEncode f w,pairEncode_canonical f w⟩
  let Z:stdCanonical.Str:=⟨standardPacked C f T cs,standardPacked_canonical C f T cs⟩
  have hl:c.output.length≤T:=(standardPacked_final E.val f C T cs hp hc).1
  have hq:C.q≤E.val.length+1 := by rw [←parsed_traceQ hp];exact traceQ_le _
  refine ⟨Y,Z,w.length,c.output.length,T,f.length,width C.q,C.q,standard_witness_bounds d C.q c.output.length E Z f w hq hl,?_⟩
  apply standard_matrix_canonical
  exact standard_legal_projected_failure d E.val f w C cs hp hv hc hf

theorem standard_invalid_witness (d : Nat) (E : stdCanonical.Str)
    (hp:parseMarked .search E.val=none) :
    ∃ Y Z : stdCanonical.Str,∃ m l T n b q : Nat,
      (stdCanonical.le m (lowerBoundValue stdCanonical d E Z Y) ∧
       stdCanonical.le l (lowerBoundValue stdCanonical d E Z Y) ∧
       stdCanonical.le T (lowerBoundValue stdCanonical d E Z Y) ∧
       stdCanonical.le n (lowerBoundValue stdCanonical d E Z Y) ∧
       stdCanonical.le b (lowerBoundValue stdCanonical d E Z Y) ∧
       stdCanonical.le q (lowerBoundValue stdCanonical d E Z Y)) ∧
      Eval stdCanonical (lowerNums stdCanonical q b n T l m) (lowerPhysical stdCanonical E Z Y)
        (virtFormula lowerView 0 (invalidLowerRecord d)) := by
  let f:Bits:=[]
  let w:Bits:=[]
  let T:=(f.length+2)^d
  let q:=traceQ E.val
  have hv : verify (mark f) (mark w)=true := by decide
  obtain ⟨W,hW⟩:=invalidNativeTrace_exists (F:=f) hp T
  let Z:stdCanonical.Str:=⟨W,invalidNativeTrace_canonical q f.length T E.val W (mark f) hW⟩
  let Y:stdCanonical.Str:=⟨pairEncode f w,pairEncode_canonical f w⟩
  obtain ⟨hs,hl⟩:=invalidNativeTrace_final hW
  have ho : ∀ i<([]:Bits).length,W.getD (finalOutBit q (width q) f.length T i) false=([]:Bits).getD i false := by simp
  have hm:=standard_matrix_with_trace invalidNativeTraceFormula d q (width q) E.val W f w [] hv hW (Nat.zero_le _) hl ho
    (fun h=>hs h.1)
  have hproj := standard_virtual_matrix (invalidLowerRecord d) (invalidLower_noeq d) q (width q) T E.val W f w [] ho hm
  refine ⟨Y,Z,w.length,0,T,f.length,width q,q,standard_witness_bounds d q 0 E Z f w (traceQ_le _) (Nat.zero_le _),?_⟩
  exact standard_matrix_canonical _ _ _ _ _ _ _ E Z Y hproj

theorem original_lower_standard_of_failure (d : Nat) (hf:NativeFixedFailure d)
    (ν : NEnv stdCanonical) (s : SEnv stdCanonical) :
    Holds stdCanonical ν s (OriginalLower d) := by
  apply (lowerClosure_sem _ _ _ ν s).mpr
  intro E
  cases hp:parseMarked .search E.val with
  | none=>
    obtain ⟨Y,Z,m,l,T,n,b,q,hb,hW⟩:=standard_invalid_witness d E hp
    exact ⟨Y,Z,m,l,T,n,b,q,hb,Or.inr hW⟩
  | some C=>
    obtain ⟨Y,Z,m,l,T,n,b,q,hb,hW⟩:=standard_legal_witness d E C hp (hf E.val C hp)
    exact ⟨Y,Z,m,l,T,n,b,q,hb,Or.inl hW⟩

theorem original_lower_false_has_solver (d : Nat) (ν : NEnv stdCanonical) (s : SEnv stdCanonical)
    (hf:¬Holds stdCanonical ν s (OriginalLower d)) : NativeFixedSolver d := by
  apply (nativeSolver_iff_not_failure d).mpr
  exact fun h=>hf (original_lower_standard_of_failure d h ν s)

#print axioms fixedSuccess_iff_no_failure
#print axioms nativeSolver_iff_not_failure
#print axioms standard_legal_witness
#print axioms standard_invalid_witness
#print axioms original_lower_standard_of_failure
#print axioms original_lower_false_has_solver
end
end PaperI.HardNative
