import NativeCertificateBound2845
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2621
open ATG.PAResearch.L2589
open Arithmetic (feval push)
set_option maxHeartbeats 2000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P

def minPrefix2845 (f:DFormula):DFormula:=
  dallBelow (.var 0) (.neg (substF prefixMap2829 f))
def minD2845 (f:DFormula):DFormula:=dand f (minPrefix2845 f)

def minBounded2845 {f:DFormula}(hf:Bounded f):Bounded (minD2845 f):=
  .and hf (.all _ (.neg (.subst _ hf)))

include P in
theorem minPrefixModel2845 (f:DFormula)(x:A.α)(ρ:A.Env):
    feval A (push x ρ) (minPrefix2845 f)↔∀j,ltP A j x→¬feval A (push j ρ) f:=by
  unfold minPrefix2845
  rw [pure_dall A P]
  have he(j:A.α):Arithmetic.envT A (push j (push x ρ)) prefixMap2829=push j ρ:=by
    funext i;cases i <;> rfl
  constructor
  · intro h j hj hf
    have hn:=h j hj
    change ¬feval A _ (substF prefixMap2829 f) at hn
    rw [Arithmetic.substF_eval,he] at hn
    exact hn hf
  · intro h j hj
    change ¬feval A _ (substF prefixMap2829 f)
    rw [Arithmetic.substF_eval,he]
    exact h j hj

include P in
theorem minModel2845 (f:DFormula)(x:A.α)(ρ:A.Env):
    feval A (push x ρ) (minD2845 f)↔feval A (push x ρ) f∧∀j,ltP A j x→¬feval A (push j ρ) f:=by
  unfold minD2845
  rw [Arithmetic.dand_eval,minPrefixModel2845 A P]

include P in
theorem minExistsUnique2845 (f:DFormula)(ρ:A.Env)(h:∃x,feval A (push x ρ) f):
    ∃!x,feval A (push x ρ) (minD2845 f):=by
  classical
  have hmin:∃x,feval A (push x ρ) (minD2845 f):=by
    by_contra hn
    have hb:feval A (push A.zero ρ) (minPrefix2845 f):=
      (minPrefixModel2845 A P _ _ _).mpr (fun j hj=>False.elim (not_lt_zero A C _ hj))
    have hs(x:A.α)(hx:feval A (push x ρ) (minPrefix2845 f)):
        feval A (push (A.succ x) ρ) (minPrefix2845 f):=by
      apply (minPrefixModel2845 A P _ _ _).mpr
      intro j hj
      rcases (lt_succ_cases A C _ _).mp hj with hj'|he
      · exact (minPrefixModel2845 A P _ _ _).mp hx j hj'
      · subst j
        intro hc
        exact hn ⟨x,(minModel2845 A P _ _ _).mpr ⟨hc,(minPrefixModel2845 A P _ _ _).mp hx⟩⟩
    obtain ⟨z,hz⟩:=h
    exact (minPrefixModel2845 A P _ _ _).mp (P.2 (minPrefix2845 f) ρ hb hs (A.succ z))
      z (lt_self_succ A C _) hz
  obtain ⟨x,hx⟩:=hmin
  refine ⟨x,hx,?_⟩
  intro y hy
  obtain ⟨hx0,hx1⟩:=(minModel2845 A P _ _ _).mp hx
  obtain ⟨hy0,hy1⟩:=(minModel2845 A P _ _ _).mp hy
  exact le_antisymm A C _ _ (not_lt_le A C _ _ (fun h=>hy1 x h hx0))
    (not_lt_le A C _ _ (fun h=>hx1 y h hy0))

def collectLeastD2845:DFormula:=minD2845 (substF collectionMap2845 (coverD2845 eitherMatrix2845))
def collectLeastBounded2845:Bounded collectLeastD2845:=
  minBounded2845 (.subst _ (coverBounded2845 eitherBounded2845))

include P in
theorem nativeCollectLeastTotal2845 (N e d:A.α):
    ∃!B,feval A (push B (collectionEnv2845 A N e d)) collectLeastD2845:=by
  have ht:=collectionTotal2845 A P eitherMatrix2845 e d (bothSignTotal2845 A P e d) N
  have h:feval A (collectionEnv2845 A N e d) (collectionD2845 eitherMatrix2845):=
    (collectionD_model2845 A P _ _ _ _).mpr ht
  exact minExistsUnique2845 A P _ _ h

#print axioms minBounded2845
#print axioms minPrefixModel2845
#print axioms minModel2845
#print axioms minExistsUnique2845
#print axioms collectLeastBounded2845
#print axioms nativeCollectLeastTotal2845
end ATG.PAResearch.L2781
