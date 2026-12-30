import Pi1Exact2621
namespace ATG.PAResearch.L2629
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2589 ATG.PAResearch.L2597 ATG.PAResearch.L2613 ATG.PAResearch.L2621
open Arithmetic (feval push)
set_option maxHeartbeats 1500000

-- Semantic expression of a PA-provably total Sigma1 counterexample
-- majorant, with correctness only in standard arithmetic.
def SigmaMajorant : Prop :=
  ∃ f:DFormula, Nonempty (ATG.PAResearch.L2621.Sigma f) ∧ ModelTotal f ∧
    ∀K B:Nat,feval StandardNat (windowEnv StandardNat B K) f→Covers StandardNat StandardNat_PA K B

def closedPair (A:Arithmetic) (B K:A.α):A.Env := push B (push K (fun _=>A.zero))
def windowTail : TS
  | 0=>.var 0
  | _=>.var 1

theorem windowTail_eval (A:Arithmetic) (B K:A.α):
    Arithmetic.envT A (closedPair A B K) windowTail=windowEnv A B K:=by
  funext i;cases i <;> rfl

def badMajorant {f:DFormula} (s:ATG.PAResearch.L2621.Sigma f):
    ATG.PAResearch.L2621.Sigma (dand (substF windowTail f) (.neg (substF windowTail windowD))) :=
  sigma_and (sigma_subst windowTail s) (sigma_subst windowTail delta_window.no)

theorem badMajorant_eval (M:Arithmetic.{0}) (PM:ModelsPA M) {f:DFormula}
    (s:ATG.PAResearch.L2621.Sigma f) (B K:M.α):
    (∃w,feval M (push w (closedPair M B K)) (badMajorant s).matrix) ↔
      feval M (windowEnv M B K) f ∧ ¬Covers M PM K B := by
  rw [←(badMajorant s).exact M PM]
  simp only [Arithmetic.dand_eval, Arithmetic.substF_eval,windowTail_eval]
  rw [←feval_expanded M (core_of_literal_PA M PM) (windowEnv M B K) windowD,window_eval M PM]

-- A true Pi1 model transfers standard covering correctness of ANY
-- literal Sigma1 graph, no syntactic Paid restriction.
theorem sigma_majorant_transfer {f:DFormula} (s:ATG.PAResearch.L2621.Sigma f)
    (hstd:∀K B:Nat,feval StandardNat (windowEnv StandardNat B K) f→Covers StandardNat StandardNat_PA K B)
    (M:Arithmetic.{0}) (PM:ModelsPA M) (hπ:TruePi1Model M) (K B:M.α)
    (hg:feval M (windowEnv M B K) f):Covers M PM K B:=by
  classical
  let mat:=(badMajorant s).matrix
  have hb:PureBounded (.neg mat):=.neg (toPureBounded (normalizeBounded (badMajorant s).bounded))
  have hn:feval StandardNat (fun _=>(0:Nat)) (allK 3 (.neg mat)):=by
    change ∀k b w:Nat, ¬feval StandardNat (push w (closedPair StandardNat b k)) mat
    intro k b w hw
    obtain ⟨hf,hnot⟩:=(badMajorant_eval StandardNat StandardNat_PA s b k).mp ⟨w,hw⟩
    exact hnot (hstd k b hf)
  have htransfer:=hπ 3 (.neg mat) ⟨hb⟩ hn
  change ∀k b w:M.α, ¬feval M (push w (closedPair M b k)) mat at htransfer
  by_contra hc
  obtain ⟨w,hw⟩:=(badMajorant_eval M PM s B K).mpr ⟨hg,hc⟩
  exact htransfer K B w hw

theorem sigma_majorant_excludes_truePi1_positive (h:SigmaMajorant) :
    ¬ (∃M:Arithmetic.{0},ModelsPA M∧TruePi1Model M∧∃ρ:M.Env,feval M ρ PA_TDec) :=by
  rintro ⟨M,PM,hπ,ρ,hD⟩
  obtain ⟨f,⟨s⟩,ht,hstd⟩:=h
  have hcov:∀K,∃B,Covers M PM K B:=by
    intro K
    obtain ⟨B,hg,_⟩:=ht M PM K
    exact ⟨B,sigma_majorant_transfer s hstd M PM hπ K B hg⟩
  exact ((negative_iff_uniform_windows M PM ρ).mpr hcov) hD

theorem sigma_majorant_of_no_escape (h:¬PaidEscape):SigmaMajorant:=by
  classical
  by_contra hn
  apply h
  intro f ⟨p⟩ ht
  by_contra he
  apply hn
  refine ⟨f,⟨(delta_paid p).yes⟩,ht,?_⟩
  intro K B hg
  by_contra hc
  obtain ⟨e,d,hed,hdd,hpos,hbad⟩:= (standard_not_covers_iff K B).mp hc
  exact he ⟨K,B,e,d,hg,hed,hdd,hpos,hbad⟩

theorem purePi1_positive_iff_no_sigma_majorant :
    (∃M:Arithmetic.{0},ModelsPA M∧TruePi1Model M∧∃ρ:M.Env,feval M ρ PA_TDec) ↔ ¬ SigmaMajorant :=by
  constructor
  · intro hp hm;exact sigma_majorant_excludes_truePi1_positive hm hp
  · intro hn
    apply paid_escape_truePi1_exact.mp
    by_contra h
    exact hn (sigma_majorant_of_no_escape h)

#print axioms badMajorant_eval
#print axioms sigma_majorant_transfer
#print axioms sigma_majorant_excludes_truePi1_positive
#print axioms sigma_majorant_of_no_escape
#print axioms purePi1_positive_iff_no_sigma_majorant
end ATG.PAResearch.L2629
