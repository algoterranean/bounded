import PurePi12613
namespace ATG.PAResearch.L2613
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2589 ATG.PAResearch.L2597
open Arithmetic (feval push)
set_option maxHeartbeats 1000000

def TruePaidUniversalModel (M:Arithmetic):Prop :=
  ∀k f,Nonempty (Paid f)→feval StandardNat (fun _=>(0:Nat)) (allK k f)→
    feval M (fun _=>M.zero) (allK k f)

def defaultMap : TS := fun i=>if i=0 then .var 0 else .var 1
def paidCoverageSentenceBody (f:DFormula):DFormula :=
  substF defaultMap (.imp f windowD)

def paidCoverageBody {f:DFormula} (p:Paid f):Paid (paidCoverageSentenceBody f) :=
  .subst _ (.imp p paidWindow)

theorem coverage_body_eval (A:Arithmetic) (P:ModelsPA A) (f:DFormula) (K B:A.α):
    feval A (assign A (fun _=>A.zero) [K,B]) (paidCoverageSentenceBody f)↔
      (feval A (windowEnv A B K) f→Covers A P K B) := by
  unfold paidCoverageSentenceBody
  rw [Arithmetic.substF_eval]
  have he:Arithmetic.envT A (assign A (fun _=>A.zero) [K,B]) defaultMap=windowEnv A B K:=by
    funext i;cases i <;> rfl
  rw [he]
  change (feval A (windowEnv A B K) f→feval A (windowEnv A B K) windowD)↔_
  rw [←feval_expanded A (core_of_literal_PA A P) (windowEnv A B K) windowD,window_eval A P]

theorem coverage_sentence_eval (A:Arithmetic) (P:ModelsPA A) (f:DFormula):
    feval A (fun _=>A.zero) (allK 2 (paidCoverageSentenceBody f))↔
      ∀K B,feval A (windowEnv A B K) f→Covers A P K B := by
  rw [allK_eval]
  constructor
  · intro h K B
    exact (coverage_body_eval A P f K B).mp (h [K,B] rfl)
  · intro h l hl
    rcases l with _|⟨K,l⟩
    · simp at hl
    rcases l with _|⟨B,l⟩
    · simp at hl
    have h0:l=[]:=by simp at hl;exact hl
    subst l
    exact (coverage_body_eval A P f K B).mpr (h K B)

-- Precise strength of the repaired hypothesis: not yet a characterization for
-- bare PA, but exact for the true-universal finite-test extension.
theorem paid_escape_exact :
    PaidEscape↔∃M:Arithmetic.{0},ModelsPA M∧TruePaidUniversalModel M∧∃ρ:M.Env,feval M ρ PA_TDec := by
  constructor
  · exact all_paid_universals_positive
  · rintro ⟨M,PM,hU,ρ,hD⟩ f ⟨pf⟩ ht
    classical
    by_contra hs
    have hstd:∀K B,feval StandardNat (windowEnv StandardNat B K) f→
        Covers StandardNat StandardNat_PA K B:=by
      intro K B hf
      by_contra hc
      obtain ⟨e,d,he,hd,hp,h⟩:=(standard_not_covers_iff K B).mp hc
      exact hs ⟨K,B,e,d,hf,he,hd,hp,h⟩
    have hsent:feval StandardNat (fun _=>(0:Nat)) (allK 2 (paidCoverageSentenceBody f)):=
      (coverage_sentence_eval StandardNat StandardNat_PA f).mpr hstd
    have hM:=hU 2 (paidCoverageSentenceBody f) ⟨paidCoverageBody pf⟩ hsent
    have hcM:∀K B,feval M (windowEnv M B K) f→Covers M PM K B:=
      (coverage_sentence_eval M PM f).mp hM
    have hneg:¬feval M ρ PA_TDec:=(negative_iff_uniform_windows M PM ρ).mpr (fun K=>by
      obtain ⟨B,hB,_⟩:=ht M PM K
      exact ⟨B,hcM K B hB⟩)
    exact hneg hD

#print axioms coverage_body_eval
#print axioms coverage_sentence_eval
#print axioms paid_escape_exact
end ATG.PAResearch.L2613
