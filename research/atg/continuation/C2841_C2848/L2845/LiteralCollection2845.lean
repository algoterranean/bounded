import GuardProof2837
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2621
open ATG.PAResearch.L2589
open Arithmetic (feval push)
set_option maxHeartbeats 2000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P

-- Core f uses [w,z,d,e]; finite collection environment [N,B,d,e].
def collectMap2845:TS
  | 0=>.var 0
  | 1=>.var 1
  | 2=>.var 4
  | 3=>.var 5
  | _=>.zero

def coverD2845 (f:DFormula):DFormula:=
  dallBelow (.var 0) (dexBelow (.var 2) (substF collectMap2845 f))

def coverBounded2845 {f:DFormula}(hf:Bounded f):Bounded (coverD2845 f):=
  .all _ (.ex _ (.subst _ hf))

def coverEnv2845 (A:Arithmetic.{0})(N B e d:A.α):A.Env:=
  push N (push B (push d (push e (fun _=>A.zero))))

include P in
theorem coverD_model2845 (f:DFormula)(N B e d:A.α):
    feval A (coverEnv2845 A N B e d) (coverD2845 f)↔
    ∀z,ltP A z N→∃w,ltP A w B∧feval A (matrixEnv2829 A e d z w) f:=by
  unfold coverD2845
  rw [pure_dall A P]
  have he(z w:A.α):Arithmetic.envT A (push w (push z (coverEnv2845 A N B e d))) collectMap2845=
      matrixEnv2829 A e d z w:=by
    funext i;rcases i with _|_|_|_|i <;> rfl
  constructor
  · intro h z hz
    have hh:=h z hz
    rw [pure_dex A P] at hh
    obtain ⟨w,hw,hf⟩:=hh
    rw [Arithmetic.substF_eval,he] at hf
    exact ⟨w,hw,hf⟩
  · intro h z hz
    rw [pure_dex A P]
    obtain ⟨w,hw,hf⟩:=h z hz
    exact ⟨w,hw,(Arithmetic.substF_eval _ _ _ _).mpr (by rw [he];exact hf)⟩

def collectionMap2845:TS
  | 0=>.var 1
  | 1=>.var 0
  | 2=>.var 2
  | 3=>.var 3
  | _=>.zero
def collectionD2845 (f:DFormula):DFormula:=.ex (substF collectionMap2845 (coverD2845 f))
def collectionEnv2845 (A:Arithmetic.{0})(N e d:A.α):A.Env:=
  push N (push d (push e (fun _=>A.zero)))

include P in
theorem collectionD_model2845 (f:DFormula)(N e d:A.α):
    feval A (collectionEnv2845 A N e d) (collectionD2845 f)↔
      ∃B,∀z,ltP A z N→∃w,ltP A w B∧feval A (matrixEnv2829 A e d z w) f:=by
  change (∃B,feval A (push B (collectionEnv2845 A N e d)) (substF collectionMap2845 (coverD2845 f)))↔_
  have he(B:A.α):Arithmetic.envT A (push B (collectionEnv2845 A N e d)) collectionMap2845=
      coverEnv2845 A N B e d:=by
    funext i;rcases i with _|_|_|_|i <;> rfl
  simp only [Arithmetic.substF_eval,he,coverD_model2845 A P]

-- Literal PA induction proves finite bounded collection of witnesses
-- for every fixed matrix with a total existential witness relation.
include P in
theorem collectionTotal2845 (f:DFormula)(e d:A.α)
    (h:∀z,∃w,feval A (matrixEnv2829 A e d z w) f):
    ∀N,∃B,∀z,ltP A z N→∃w,ltP A w B∧feval A (matrixEnv2829 A e d z w) f:=by
  have hb:feval A (collectionEnv2845 A A.zero e d) (collectionD2845 f):=
    (collectionD_model2845 A P _ _ _ _).mpr ⟨A.zero,fun z hz=>False.elim (not_lt_zero A C _ hz)⟩
  have hs(N:A.α)(hn:feval A (collectionEnv2845 A N e d) (collectionD2845 f)):
      feval A (collectionEnv2845 A (A.succ N) e d) (collectionD2845 f):=by
    obtain ⟨B,hB⟩:=(collectionD_model2845 A P _ _ _ _).mp hn
    obtain ⟨w,hw⟩:=h N
    let B':=A.succ (A.add B w)
    have hB':leP A B B':=le_trans A C _ _ _ (add_ge_left A _ _) (lt_le A _ _ (lt_self_succ A C _))
    have hw':ltP A w B':=(lt_succ_le A C _ _).mpr (add_ge_right A C _ _)
    apply (collectionD_model2845 A P _ _ _ _).mpr
    refine ⟨B',?_⟩
    intro z hz
    rcases (lt_succ_cases A C _ _).mp hz with hz'|he
    · obtain ⟨v,hv,hf⟩:=hB z hz'
      exact ⟨v,lt_le_trans A C _ _ _ hv hB',hf⟩
    · subst z
      exact ⟨w,hw',hw⟩
  intro N
  exact (collectionD_model2845 A P _ _ _ _).mp (P.2 (collectionD2845 f) (push d (push e (fun _=>A.zero))) hb hs N)

#print axioms coverBounded2845
#print axioms coverD_model2845
#print axioms collectionD_model2845
#print axioms collectionTotal2845
end ATG.PAResearch.L2781
