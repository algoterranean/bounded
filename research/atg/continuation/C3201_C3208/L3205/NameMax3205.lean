import PrefixGrammar3157
import PAtoV03205
import LiteralGlobalRun3133
namespace ATG.PAResearch.L3205
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957
open ATG.TwoSorted PaperI.PrefixTokens PaperI.PrefixReverse PaperI.PrefixVerifier ATGPaperIIIV0Arith
open Arithmetic (feval push)
set_option maxHeartbeats 6000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "M" => actual_PA_words A P

def HasName3205(F N a:A.α):Prop:=
  ∃start L i pol,ClauseGrammarI M L (RawWindowCode M (GlobalRawCode M F N) start L)∧
    RawLiteralI M (RawWindowCode M (GlobalRawCode M F N) start L) i a pol
def nameD3205:DFormula:=trueChecker3157 maxWitnessFormula (fun i=>if i=0 then .var 1 else .var 0) (fun _=>.var 2)
def nameEnv3205(a N F:A.α):A.Env:=Arithmetic.push a (Arithmetic.push N (fun _=>F))
include P in
theorem nameExact3205(a N F:A.α):feval E (nameEnv3205 A a N F) nameD3205↔HasName3205 A P F N a:=by
  unfold nameD3205
  rw [trueCheckerExact3157 A P]
  exact maxWitnessFormula_semI (basic_facts M (literalPAV03205 A P) (fun _=>F)) (literalPAV03205 A P) (fun _=>F) _

-- Literal maximum via PA least upper bound of actually occurring names.
def nameUpperD3205:DFormula:=.all (.imp (substF prefixSkip3125 nameD3205) (dle (.var 0) (.var 1)))
include P in
theorem nameUpperExact3205(k N F:A.α):feval E (nameEnv3205 A k N F) nameUpperD3205↔
    (∀i,HasName3205 A P F N i→leP A i k):=by
  unfold nameUpperD3205
  change (∀i,feval E (Arithmetic.push i (nameEnv3205 A k N F)) (substF _ _)→
    feval E (Arithmetic.push i (nameEnv3205 A k N F)) (dle _ _))↔_
  apply forall_congr';intro i
  rw [Arithmetic.substF_eval,Arithmetic.dle_eval E H]
  have he:Arithmetic.envT E (Arithmetic.push i (nameEnv3205 A k N F)) prefixSkip3125=nameEnv3205 A i N F:=by
    funext j;cases j<;>rfl
  rw [he,nameExact3205 A P]
  rfl
def noUpperD3205:DFormula:=.all (.imp (dlt (.var 0) (.var 1)) (.neg (substF prefixSkip3125 nameUpperD3205)))
include P in
theorem noUpperExact3205(k N F:A.α):feval E (nameEnv3205 A k N F) noUpperD3205↔
    (∀i,ltP A i k→¬∀j,HasName3205 A P F N j→leP A j i):=by
  unfold noUpperD3205
  change (∀i,feval E (Arithmetic.push i (nameEnv3205 A k N F)) (dlt _ _)→
    ¬feval E (Arithmetic.push i (nameEnv3205 A k N F)) (substF _ _))↔_
  apply forall_congr';intro i
  rw [Arithmetic.substF_eval,Arithmetic.dlt_eval E H]
  have he:Arithmetic.envT E (Arithmetic.push i (nameEnv3205 A k N F)) prefixSkip3125=nameEnv3205 A i N F:=by
    funext j;cases j<;>rfl
  rw [he,nameUpperExact3205 A P]
  rfl
include P in
theorem maxName3205(F N:A.α)(hn:∃j,HasName3205 A P F N j):
    ∃cap,HasName3205 A P F N cap∧∀j,HasName3205 A P F N j→leP A j cap:=by
  classical
  have hbd:∀j,HasName3205 A P F N j→leP A j (A.mul (num M 3) N):=by
    rintro j ⟨start,L,i,pol,_,hl⟩
    exact lt_le A _ _ (rawNameBound3133 A P F N start L i j pol hl)
  have hex:∃cap,(∀j,HasName3205 A P F N j→leP A j cap)∧∀i,ltP A i cap→¬∀j,HasName3205 A P F N j→leP A j i:=by
    by_contra hnone
    have hb:feval E (nameEnv3205 A A.zero N F) noUpperD3205:=(noUpperExact3205 A P _ _ _).mpr
      (fun i hi=>False.elim (not_lt_zero A C _ hi))
    have step(k:A.α)(hk:feval E (nameEnv3205 A k N F) noUpperD3205):
        feval E (nameEnv3205 A (A.succ k) N F) noUpperD3205:=by
      apply (noUpperExact3205 A P _ _ _).mpr
      intro i hi
      rcases (lt_succ_cases A C _ _).mp hi with hlt|he
      · exact (noUpperExact3205 A P _ _ _).mp hk i hlt
      · subst i;intro h;exact hnone ⟨k,h,(noUpperExact3205 A P _ _ _).mp hk⟩
    have hh:=expanded_induction A C noUpperD3205 (Arithmetic.push N (fun _=>F)) hb step (A.succ (A.mul (num M 3) N))
    exact (noUpperExact3205 A P _ _ _).mp hh _ (lt_self_succ A C _) hbd
  obtain ⟨cap,hcap,hmin⟩:=hex
  refine ⟨cap,?_,hcap⟩
  by_contra hnot
  rcases zero_or_succ A C cap with rfl|⟨k,rfl⟩
  · obtain ⟨j,hj⟩:=hn
    rcases (le_lt_or_eq A C _ _).mp (hcap j hj) with h|he
    · exact not_lt_zero A C _ h
    · exact hnot (he ▸ hj)
  · apply hmin k (lt_self_succ A C _)
    intro j hj
    have hh:ltP A j (A.succ k):=((le_lt_or_eq A C _ _).mp (hcap j hj)).resolve_right (fun he=>hnot (he ▸ hj))
    exact (lt_succ_le A C _ _).mp hh
#print axioms nameExact3205
#print axioms nameUpperExact3205
#print axioms noUpperExact3205
#print axioms maxName3205
end ATG.PAResearch.L3205
