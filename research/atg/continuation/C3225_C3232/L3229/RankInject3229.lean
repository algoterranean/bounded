import RankLex3229
namespace ATG.PAResearch.L3229
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549
open ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957
open ATG.TwoSorted
open Arithmetic (feval)
set_option maxHeartbeats 6000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
def lexSkip3229:TS
  | 0=>.var 0 | 1=>.var 1 | 2=>.var 3 | _=>.var 4
def increasingD3229:DFormula:=.imp (dle (.var 0) (.succ (.var 1)))
  (.all (.imp (dlt (.var 0) (.var 1)) (substF lexSkip3229 lexD3229)))
def increasingEnv3229(k q b R:A.α):A.Env
  | 0=>k | 1=>q | 2=>b | _=>R
include P in
theorem increasingExact3229(k q b R:A.α):
    feval E (increasingEnv3229 A k q b R) increasingD3229↔
      (leP A k (A.succ q)→∀i,ltP A i k→ rankLex3229 A P R b i k):=by
  unfold increasingD3229
  change (feval E _ (dle _ _)→∀i,feval E (Arithmetic.push i (increasingEnv3229 A k q b R))
    (dlt _ _)→feval E (Arithmetic.push i (increasingEnv3229 A k q b R))
    (substF lexSkip3229 lexD3229))↔_
  rw [Arithmetic.dle_eval E H]
  apply imp_congr Iff.rfl
  apply forall_congr';intro i
  rw [Arithmetic.dlt_eval E H,Arithmetic.substF_eval]
  have he:Arithmetic.envT E (Arithmetic.push i (increasingEnv3229 A k q b R)) lexSkip3229=
      lexEnv3229 A i k b R:=by funext j;rcases j with _|_|_|j<;>rfl
  rw [he]
  exact imp_congr Iff.rfl (lexExact3229 A P R b i k)
include P in
theorem rankIncreasing3229(R q b:A.α)(h:RankLocal3229 A P q b R)(i k:A.α)
    (hik:ltP A i k)(hk:leP A k (A.succ q)):rankLex3229 A P R b i k:=by
  let ρ:A.Env:=fun j=>if j=0 then q else if j=1 then b else R
  have env(k:A.α):Arithmetic.push k ρ=increasingEnv3229 A k q b R:=by
    funext j;rcases j with _|_|_|j<;>rfl
  have hb:feval E (Arithmetic.push A.zero ρ) increasingD3229:=by
    apply Eq.mpr (congrArg (fun e : A.Env=>feval E e increasingD3229) (env A.zero))
    exact (increasingExact3229 A P _ _ _ _).mpr (fun _ j hj=>False.elim (not_lt_zero A C j hj))
  have hs(k:A.α)(hprev:feval E (Arithmetic.push k ρ) increasingD3229):
      feval E (Arithmetic.push (A.succ k) ρ) increasingD3229:=by
    have hprev':=Eq.mp (congrArg (fun e : A.Env=>feval E e increasingD3229) (env k)) hprev
    apply Eq.mpr (congrArg (fun e : A.Env=>feval E e increasingD3229) (env (A.succ k)))
    apply (increasingExact3229 A P _ _ _ _).mpr
    intro hk j hj
    have hkl:ltP A k (A.succ q):=(succ_le_lt A C _ _).mp hk
    have hadj:=rankAdjacent3229 A P R q b k h hkl
    rcases (lt_succ_cases A C _ _).mp hj with hjk|he
    · exact rankLexTrans3229 A P R b j k (A.succ k)
        ((increasingExact3229 A P _ _ _ _).mp hprev' (lt_le A _ _ hkl) j hjk) hadj
    · subst j;exact hadj
  have hh:=expanded_induction A C increasingD3229 ρ hb hs k
  have hh':=Eq.mp (congrArg (fun e : A.Env=>feval E e increasingD3229) (env k)) hh
  exact (increasingExact3229 A P _ _ _ _).mp hh' hk i hik
include P in
theorem rankInject3229(R q b:A.α)(h:RankLocal3229 A P q b R)(i k:A.α)
    (hi:leP A i (A.succ q))(hk:leP A k (A.succ q))
    (he:∀j,ltP A j b→(rankBit3229 A P R b i j↔rankBit3229 A P R b k j)):i=k:=by
  by_contra hne
  rcases le_total A C i k with hik|hki
  · have hh:ltP A i k:=((strictPA3085 A P i k).mp ⟨hik,hne⟩)
    obtain ⟨p,hp,h0,h1,_⟩:=rankIncreasing3229 A P R q b h i k hh hk
    exact h0 ((he p hp).mpr h1)
  · have hh:ltP A k i:=((strictPA3085 A P k i).mp ⟨hki,Ne.symm hne⟩)
    obtain ⟨p,hp,h0,h1,_⟩:=rankIncreasing3229 A P R q b h k i hh hi
    exact h0 ((he p hp).mp h1)
#print axioms increasingExact3229
#print axioms rankIncreasing3229
#print axioms rankInject3229
end ATG.PAResearch.L3229
