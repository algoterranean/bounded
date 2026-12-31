import RawSatBridge3205
namespace ATG.PAResearch.Z3323
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533
open ATG.PAResearch.L2549 ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L3205
open Arithmetic (feval push)
set_option maxHeartbeats 4000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "Q" => expanded_half A C
local notation "M" => actual_PA_words A P

-- Actual raw checker and literal arithmetic invariant. Free positions k,F,p.
def valMap3323 : TS
  | 0=>.succ .zero
  | 1=>.var 2
  | _=>.var 0

def agreeD3323 : DFormula :=
  dallBelow (.var 1) (dand
    (.imp (bitD (.var 1) (.var 0)) (bitD (.var 4) (.var 0)))
    (.imp (bitD (.var 4) (.var 0)) (bitD (.var 1) (.var 0))))

def prefixD3323 : DFormula :=
  .ex (dand (substF valMap3323 rawCheckD) agreeD3323)

def prefixEnv3323(k F p:A.α):A.Env := push k (push F (fun _=>p))
def PrefixSat3323(F p k:A.α):Prop :=
  ∃w,Check A P rawCheckD (rawEnv A F w)∧
    ∀i,ltP A i k→((M).bit i w↔(M).bit i p)

include P in
theorem prefixD_exact3323(F p k:A.α):
    feval E (prefixEnv3323 A k F p) prefixD3323↔PrefixSat3323 A P F p k:=by
  unfold prefixD3323 PrefixSat3323 agreeD3323
  change (∃w,feval E (push w (prefixEnv3323 A k F p)) (dand _ _))↔_
  simp only [Arithmetic.dand_eval,Arithmetic.substF_eval,Arithmetic.dallBelow_eval E H]
  have he(w:A.α):Arithmetic.envT E (push w (prefixEnv3323 A k F p)) valMap3323=
    push (oneA A) (rawEnv A F w):=by
    funext i;rcases i with _|_|i <;> rfl
  simp only [he]
  constructor
  · rintro ⟨w,hw,hb⟩
    refine ⟨w,hw,?_⟩
    intro i hi
    have hh:=hb i hi
    change ((feval E _ (bitD _ _)→feval E _ (bitD _ _))∧
      (feval E _ (bitD _ _)→feval E _ (bitD _ _))) at hh
    simp only [bitD_internal E H Q] at hh
    exact ⟨hh.1,hh.2⟩
  · rintro ⟨w,hw,hb⟩
    refine ⟨w,hw,?_⟩
    intro i hi
    change ((feval E _ (bitD _ _)→feval E _ (bitD _ _))∧
      (feval E _ (bitD _ _)→feval E _ (bitD _ _)))
    simp only [bitD_internal E H Q]
    exact ⟨(hb i hi).mp,(hb i hi).mpr⟩

-- Zero child is a literal semantic query; actual raw encoder realization remains
-- a separate grammar/compiler step. Candidate p stores the final bit choices.
def ZeroChild3323(F p k:A.α):Prop :=
  ∃w,Check A P rawCheckD (rawEnv A F w)∧
    (∀i,ltP A i k→((M).bit i w↔(M).bit i p))∧¬(M).bit k w

include P in
theorem greedy_step3323(F p k:A.α)
    (hc:((M).bit k p↔¬ZeroChild3323 A P F p k))
    (hp:PrefixSat3323 A P F p k):PrefixSat3323 A P F p (A.succ k):=by
  classical
  by_cases hz:ZeroChild3323 A P F p k
  · obtain ⟨w,hw,hbits,hz'⟩:=hz
    have hp':¬(M).bit k p:=fun hh=>(hc.mp hh) ⟨w,hw,hbits,hz'⟩
    refine ⟨w,hw,?_⟩
    intro i hi
    rcases (lt_succ_cases A C i k).mp hi with hh|heq
    · exact hbits i hh
    · subst i; exact ⟨fun h=>False.elim (hz' h),fun h=>False.elim (hp' h)⟩
  · obtain ⟨w,hw,hbits⟩:=hp
    have hw':(M).bit k w:=by by_contra h;exact hz ⟨w,hw,hbits,h⟩
    refine ⟨w,hw,?_⟩
    intro i hi
    rcases (lt_succ_cases A C i k).mp hi with hh|heq
    · exact hbits i hh
    · subst i; exact ⟨fun _=>hc.mpr hz,fun _=>hw'⟩

def envMap3323 : TS
  | 0=>.var 0
  | 1=>.var 1
  | _=>.var 2

def invariant3323 : DFormula :=
  .imp (dle (.var 0) (.var 3)) (substF envMap3323 prefixD3323)

include P in
theorem invariant_exact3323(F p k j:A.α):
    feval E (push j (push F (push p (fun _=>k)))) invariant3323 ↔
      (leP A j k→PrefixSat3323 A P F p j):=by
  unfold invariant3323
  change (feval E _ (dle _ _)→feval E _ (substF _ _))↔_
  rw [Arithmetic.dle_eval E H,Arithmetic.substF_eval]
  have hm:Arithmetic.envT E (push j (push F (push p (fun _=>k)))) envMap3323=
      prefixEnv3323 A j F p:=by
    funext i;rcases i with _|_|i <;> rfl
  rw [hm,prefixD_exact3323 A P]
  rfl

include P in
theorem greedy_prefix_induction3323(F p k:A.α)
    (hSat:NumericSat A P F)
    (hchoice:∀i,ltP A i k→((M).bit i p↔¬ZeroChild3323 A P F p i)):
    PrefixSat3323 A P F p k:=by
  let ρ:A.Env:=push F (push p (fun _=>k))
  have hb:feval E (push A.zero ρ) invariant3323:=
    (invariant_exact3323 A P F p k _).mpr (fun _=>by
      obtain ⟨w,hw⟩:=hSat
      exact ⟨w,hw,fun i hi=>False.elim (not_lt_zero A C i hi)⟩)
  have hs(j:A.α)(hh:feval E (push j ρ) invariant3323):
      feval E (push (A.succ j) ρ) invariant3323:=by
    apply (invariant_exact3323 A P F p k _).mpr
    intro hj
    have hlt:ltP A j k:=(succ_le_lt A C _ _).mp hj
    exact greedy_step3323 A P F p j (hchoice j hlt)
      ((invariant_exact3323 A P F p k j).mp hh (lt_le A _ _ hlt))
  exact (invariant_exact3323 A P F p k k).mp
    (expanded_induction A C invariant3323 ρ hb hs k) (le_refl A C _)

include P in
theorem greedy_marked_endpoint3323(F p k:A.α)
    (hlen:(M).length p=A.succ k)
    (hwidth:∀w,Check A P rawCheckD (rawEnv A F w)→(M).length w=A.succ k)
    (hSat:NumericSat A P F)
    (hchoice:∀i,ltP A i k→((M).bit i p↔¬ZeroChild3323 A P F p i)):
    Check A P rawCheckD (rawEnv A F p):=by
  obtain ⟨w,hw,hbits⟩:=greedy_prefix_induction3323 A P F p k hSat hchoice
  have hwlen:=hwidth w hw
  have he:w=p:=by
    apply actual_payload_unique A P w p (A.succ k)
      (length_le_div_zero A P _ _ (by rw [hwlen];exact le_refl A C _))
      (length_le_div_zero A P _ _ (by rw [hlen];exact le_refl A C _))
    intro i hi
    rcases (lt_succ_cases A C i k).mp hi with hh|heq
    · exact hbits i hh
    · subst i; exact ⟨fun _=>actual_last_bit A P p k hlen,
             fun _=>actual_last_bit A P w k hwlen⟩
  rwa [he] at hw

#print axioms prefixD_exact3323
#print axioms greedy_step3323
#print axioms invariant_exact3323
#print axioms greedy_prefix_induction3323
#print axioms greedy_marked_endpoint3323
end ATG.PAResearch.Z3323
