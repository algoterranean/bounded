import FaultProofTransport3285
import NativeWindowPA2925
namespace ATG.PAResearch.L3293
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.L3277 ATG.PAResearch.L3285
open Arithmetic (feval)
set_option maxHeartbeats 3000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
def Good3293(e d F:A.α):Prop:=
  (NumericTerminal A P true e F d∧NumericSat A P F)∨
  (NumericTerminal A P false e F d∧¬NumericSat A P F)
def Wrong3293(e d F:A.α):Prop:=
  (NumericTerminal A P true e F d∧¬NumericSat A P F)∨
  (NumericTerminal A P false e F d∧NumericSat A P F)
def Sound3293(e:A.α):Prop:=
  ∀d F,F≠A.zero→¬Wrong3293 A P e d F
def Total3293(e:A.α):Prop:=
  ∀F,F≠A.zero→∃d,NumericTerminal A P true e F d∨NumericTerminal A P false e F d
def TimeoutUnbounded3293(e:A.α):Prop:=
  ∀d,leP A (oneA A) d→∃F,F≠A.zero∧PhysicalTimeout3277 A P e F d

include P in
theorem permanentWrong3293(e d F:A.α)(h:Wrong3293 A P e d F):
    ∀D,¬Good3293 A P e D F:=by
  intro D g
  rcases h with ⟨h,hs⟩|⟨h,hs⟩ <;> rcases g with ⟨g,gs⟩|⟨g,gs⟩
  · exact hs gs
  · exact Bool.noConfusion (verdictUnique3277 A P e F d D true false h g)
  · exact Bool.noConfusion (verdictUnique3277 A P e F d D false true h g)
  · exact gs hs

include P in
theorem permanentWrongEventually3293(e d F:A.α)(h:Wrong3293 A P e d F):
    ∀D,leP A d D→Wrong3293 A P e D F:=by
  intro D hd
  rcases h with ⟨h,hs⟩|⟨h,hs⟩
  · exact Or.inl ⟨nativeTerminalMono2925 A P true e F d D hd h,hs⟩
  · exact Or.inr ⟨nativeTerminalMono2925 A P false e F d D hd h,hs⟩

include P in
theorem soundGood3293(e d F:A.α)(h:Sound3293 A P e)(hF:F≠A.zero):
    Good3293 A P e d F↔
      (NumericTerminal A P true e F d∨NumericTerminal A P false e F d):=by
  classical
  constructor
  · rintro (⟨ht,_⟩|⟨ht,_⟩);exact Or.inl ht;exact Or.inr ht
  · rintro (ht|ht)
    · exact Or.inl ⟨ht, Classical.byContradiction (fun hbad=>h d F hF (Or.inl ⟨ht,hbad⟩))⟩
    · exact Or.inr ⟨ht,fun hsat=>h d F hF (Or.inr ⟨ht,hsat⟩)⟩

include P in
theorem goodImpliesSound3293(e D:A.α)(h:∀F,F≠A.zero→Good3293 A P e D F):
    Sound3293 A P e∧Total3293 A P e:=by
  refine ⟨fun d F hF hw=>permanentWrong3293 A P e d F hw D (h F hF),?_⟩
  intro F hF
  rcases h F hF with ⟨ht,_⟩|⟨ht,_⟩
  · exact ⟨D,Or.inl ht⟩
  · exact ⟨D,Or.inr ht⟩

include P in
theorem timeoutOnly3293(e d F:A.α)(hv:NumericValid A P e)(hs:Sound3293 A P e)(hF:F≠A.zero):
    ¬Good3293 A P e d F↔PhysicalTimeout3277 A P e F d:=by
  rw [soundGood3293 A P e d F hs hF,physicalTimeoutExact3277 A P e F d hv hF]
  tauto

-- All invalid codes excluded by validity guard. All incorrect/nonterminating
-- codes excluded by actual verdict uniqueness or elementary nontermination.
-- Hence the remaining proof-sensitive target is pure timeout lower bounds
-- for total globally sign-sound machines (internally quantified degrees).
include P in
theorem negativeTimeoutCharacter3293(ρ:A.Env):
    ¬feval A ρ PA_TDec↔
      ∀e,NumericValid A P e→Sound3293 A P e→Total3293 A P e→TimeoutUnbounded3293 A P e:=by
  classical
  have hD:feval A ρ PA_TDec↔
    ∃e d,leP A (oneA A) d∧NumericValid A P e∧∀F,F≠A.zero→Good3293 A P e d F:=by
    rw [actual_named_PA_nonzero A P]
    unfold Good3293
    simp only [←numeric_valid_exact A P,←numeric_terminal_exact A P,←numeric_sat_exact A P]
  rw [hD]
  constructor
  · intro hn e hv hs ht d hd
    by_contra hno
    apply hn
    refine ⟨e,d,hd,hv,?_⟩
    intro F hF
    by_contra hg
    exact hno ⟨F,hF,(timeoutOnly3293 A P e d F hv hs hF).mp hg⟩
  · rintro h ⟨e,d,hd,hv,hg⟩
    obtain ⟨hs,ht⟩:=goodImpliesSound3293 A P e d hg
    obtain ⟨F,hF,hTimeout⟩:=h e hv hs ht d hd
    exact ((timeoutOnly3293 A P e d F hv hs hF).mpr hTimeout) (hg F hF)

#print axioms permanentWrong3293
#print axioms permanentWrongEventually3293
#print axioms soundGood3293
#print axioms goodImpliesSound3293
#print axioms timeoutOnly3293
#print axioms negativeTimeoutCharacter3293
end ATG.PAResearch.L3293
