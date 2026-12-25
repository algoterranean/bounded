import PaperIHardNamedExtraction

/-! Every supplied failing hard path trace would create a named verifying
assignment of the genuine path CNF. The omission is the only lower-bound
premise; no failure predicate or consistency assumption is postulated. -/
namespace PaperI.HardNative
open PaperI.Native PaperI.NativeFormula
open ATG.PaperII ATG.PaperII.RawParser
open ATG.GuardedAdviceHull ATG.GuardedAdvicePrograms
open ATG.CoordinateResourcePrograms ATG.NonstandardStrings ATG.CanonicalStrings
open ATG.NonstandardArithmetic Filter
noncomputable section
set_option maxHeartbeats 1000000
set_option linter.constructorNameAsVariable false

def PathOmission (G : AdviceSeed) (L : Nat→Layout) : Prop :=
  ∀ P : AProgram,∀ᶠ i in (U : Filter Nat),verify (encodeCNF (pathCNF (L i))) (sr G P i)≠true

theorem actual_no_named_failure (G : AdviceSeed) (t : Nat→Nat) (P : Nat→Nat→Nat→Nat)
    (L : Nat→Layout) (hL : ∀ i,L i=hardLayout (t i) (P i))
    (hq : ∀ᶠ i in (U : Filter Nat),3≤t i)
    (hP : ∀ᶠ i in (U : Filter Nat),∀ j<heightK (t i),∀ v<widthN (t i),P i j v<widthN (t i))
    (om : PathOmission G L) (d : Nat) (hd : 2≤d)
    (q b n T h N k base W : AProgram)
    (F a : Nat→Bits)
    (hmeta : ∀ᶠ i in (U : Filter Nat),nr G q i=(L i).q ∧ nr G b i=width (L i).q ∧
      nr G n i=(F i).length ∧ nr G T i=((F i).length+2)^d ∧
      nr G h i=(L i).h ∧ nr G N i=(L i).N ∧ nr G k i=(L i).k ∧
      nr G base i=pathBase (L i)) :
    ¬(∀ᶠ i in (U : Filter Nat),verify (mark (F i)) (mark (a i))=true ∧
      checkPackedTrace .search (marked (L i)) (mark (F i)) (((F i).length+2)^d) (sr G W i)=true ∧
      failedAt (L i) (F i) (((F i).length+2)^d)) := by
  intro hbad
  have ho:=om (extractProg q b n T h N k base W)
  have hc:=hq.and (hP.and (hmeta.and (hbad.and ho)))
  have hfalse : ∀ᶠ i in (U : Filter Nat),False := hc.mono (by
    rintro i ⟨ht,hperm,hm,⟨ha,htr,hfail⟩,hno⟩
    have HF : Fits (L i) := hL i ▸ hardLayout_fits (t i) ht (P i) hperm
    have hn : (L i).h<(F i).length := by
      by_contra! hs
      apply hfail
      rw [hL i] at hs ⊢
      exact actual_hard_code_short (t i) ht (P i) hperm (F i) (a i) _ d hs ha hd
    have hk' : (L i).k≤(L i).h+1 := by rw [hL i];change heightK (t i)≤heightK (t i)+1;omega
    have hT' : (L i).h+2+(L i).k≤((F i).length+2)^d := by
      have hh:=long_clock_covers (L i) (F i).length d hn hd hk'
      omega
    have he : sr G (extractProg q b n T h N k base W) i=mark (pathAssignment (L i)) :=
      extractProg_eval G.m G.cap (G.host i) (G.input i) (G.advice i) q b n T h N k base W
        (L i) (F i) (sr G W i) _ hm.1 hm.2.1 hm.2.2.1 hm.2.2.2.1
        hm.2.2.2.2.1 hm.2.2.2.2.2.1 hm.2.2.2.2.2.2.1 hm.2.2.2.2.2.2.2 rfl HF htr hn hT'
    rw [he] at hno
    exact hno ((verify_iff _ _).mpr ⟨pathAssignment (L i),rfl,pathCNF (L i),rfl,pathAssignment_verifies _ HF⟩))
  exact hfalse.exists.choose_spec

#print axioms actual_no_named_failure
end
end PaperI.HardNative
