import OuterPrefix3482
namespace ATG.PAResearch.L3490
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957
open Arithmetic (feval)
set_option maxHeartbeats 5000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
def priorNotD3490(f:DFormula):DFormula:=
 dallBelow (.var 0) (.neg (substF (fun i=>if i=0 then .var 0 else .var (i+1)) f))
theorem priorNotExact3490(f:DFormula)(ρ:A.Env)(k:A.α):
 feval E (Arithmetic.push k ρ) (priorNotD3490 f)↔
 ∀j,ltP A j k→¬feval E (Arithmetic.push j ρ) f:=by
 unfold priorNotD3490
 rw [Arithmetic.dallBelow_eval E H]
 have he(j:A.α):Arithmetic.envT E (Arithmetic.push j (Arithmetic.push k ρ))
       (fun i=>if i=0 then .var 0 else .var (i+1))=Arithmetic.push j ρ:=by
   funext i;cases i <;> rfl
 constructor
 · intro h j hj hb
   have hh:=h j hj
   change ¬feval E _ (substF _ f) at hh
   rw [Arithmetic.substF_eval,he] at hh
   exact hh hb
 · intro h j hj
   change ¬feval E _ (substF _ f)
   rw [Arithmetic.substF_eval,he]
   exact h j hj

include P in
theorem leastFormula3490(f:DFormula)(ρ:A.Env)(K:A.α)(h:feval E (Arithmetic.push K ρ) f):
 ∃k,leP A k K∧feval E (Arithmetic.push k ρ) f∧∀j,ltP A j k→¬feval E (Arithmetic.push j ρ) f:=by
 classical
 by_contra hn
 have hNo:¬∃k,feval E (Arithmetic.push k ρ) f∧∀j,ltP A j k→¬feval E (Arithmetic.push j ρ) f:=by
   rintro ⟨k,hk,hpre⟩
   have hle:leP A k K:=not_lt_le A C _ _ (fun hlt=>hpre K hlt h)
   exact hn ⟨k,hle,hk,hpre⟩
 have hb:feval E (Arithmetic.push A.zero ρ) (priorNotD3490 f):=
   (priorNotExact3490 A P f ρ _).mpr (fun j hj=>False.elim (not_lt_zero A C j hj))
 have hs(k:A.α)(hk:feval E (Arithmetic.push k ρ) (priorNotD3490 f)):
   feval E (Arithmetic.push (A.succ k) ρ) (priorNotD3490 f):=by
   apply (priorNotExact3490 A P f ρ _).mpr
   intro j hj
   rcases (lt_succ_cases A C _ _).mp hj with hl|he
   · exact (priorNotExact3490 A P f ρ _).mp hk j hl
   · subst j;exact fun hh=>hNo ⟨k,hh,(priorNotExact3490 A P f ρ k).mp hk⟩
 exact (priorNotExact3490 A P f ρ _).mp
   (expanded_induction A C (priorNotD3490 f) ρ hb hs (A.succ K)) K (lt_self_succ A C _) h
#print axioms priorNotExact3490
#print axioms leastFormula3490
end ATG.PAResearch.L3490
