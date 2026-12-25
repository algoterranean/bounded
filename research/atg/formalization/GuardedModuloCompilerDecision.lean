import GuardedModuloCompilerCorrect
import PaperIActualDecisionSyntax

namespace ATG.GuardedModuloCompiler
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATG.NonstandardArithmetic ATG.NonstandardStrings ATG.CanonicalStrings Filter
open ATG.GuardedAdviceHull ATG.GuardedAdviceSeedModel ATG.GuardedAdviceModClosure ATG.GuardedAdviceAppointment
open ATG.GuardedAdviceTerminalPullback ATG.GuardedAdvicePrograms
open PaperI.NativeFormula PaperI.PrefixCNF PaperI.PrefixAcquire PaperI.PrefixRecord
open PaperI.PrefixInternal PaperI.PrefixTokens PaperI.PrefixPopulate PaperI.PrefixAssignment
open PaperI.PrefixBudget PaperI.PrefixStandard PaperI.PrefixVerifier PaperI.PrefixGeneric
open PaperI.TerminalAmbient PaperI.AppointmentFair PaperI.PrefixAssemble
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIIModSyntax ATGPaperIIIModTheory
open PaperI.ActualDecisionSyntax
noncomputable section
set_option maxHeartbeats 1000000

theorem mCompiler_valid (M : Model) (H : Satisfies M V0.Axiom) (q : Nat) (t : M.Num) (X : M.Str) :
    RawValidI M (mRaw M H q t X) := by
  let s : SEnv M:=fun _=>X
  let F:=basic_facts M H s
  let p:=modFormula q
  let d:=formulaDepth p
  let W:=modWidthI M q t
  let S:=modMajorantI M q t X
  let B:=mpow M S (fanDegree p)
  obtain ⟨hS,ht,hW,hX⟩:=modMajorant_boundsI F H s q t X
  have hw:=expandM_wellI F H s S W (fun _=>t) hS hW (fun _=>ht) (fun _=>hX) p
  obtain ⟨hz,hv,hb⟩:=mCompiler_data M H q t X
  exact emitted_raw_validI H s W B d _ _ _ hw hz hv (by
    intro j hj; exact hb j (hv.symm ▸ hj))

theorem genuine_UDec_countermodel (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq : p≠q)
    (C A B L : Nat) (hA : 1≤A) (hAB : A<B) (hBL : B<L) (H : Nat→Nat)
    (hH : ∀ t,1≤t→H (2^(t^L))≤2^(C*t^A)) :
    ∃ G : AdviceSeed, G.m=p ∧ Satisfies (hull G) V0.Axiom ∧
      (∀ n s, ¬Holds (hull G) n s UDecFormula) := by
  obtain ⟨x,ts,hx,_,_,hfail,hsel⟩:=genuine_seed_for p q hpq C A B L hA hAB hBL H hH (standardFamily (B:=B) (q:=q))
  let G:=seed p L H x ts
  have hq : 0<q := (Fact.out : Nat.Prime q).pos
  have hb : 1≤B := by omega
  refine ⟨G,rfl,actual_satisfies_V0 G,?_⟩
  intro n s
  exact UDec_refute_familyI (hull G) (actual_satisfies_V0 G) (prefixFamily G q) (namedNum G (tProg B L q))
    (fun j _=>mCompiler_valid _ (actual_satisfies_V0 G) q j (inputStr G))
    (actual_raw_terminal_nonexistence p L H hq x ts hb hBL hx hfail hsel) n s

#print axioms mCompiler_valid
#print axioms genuine_UDec_countermodel
end
end ATG.GuardedModuloCompiler
