import GuardCompact2661
import Separator2661
namespace ATG.PAResearch.L2661
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2589 ATG.PAResearch.L2597 ATG.PAResearch.L2613 ATG.PAResearch.L2621
open Arithmetic (feval push)
set_option maxHeartbeats 1500000

-- Totality of the two-argument graph, using the actual window convention:
-- output0, input1, all unused slots input1.
def totalGraphD (f:DFormula):DFormula :=
  .all (.ex (substF (fun i=>if i=0 then .var 0 else .var 1) f))

theorem totalGraphD_eval (A:Arithmetic.{0}) (f:DFormula):
    feval A (fun _=>A.zero) (totalGraphD f)↔
      ∀K:A.α,∃B:A.α,feval A (windowEnv A B K) f:=by
  change (∀K:A.α,∃B:A.α,
    feval A (push B (push K (fun _=>A.zero))) (substF _ f))↔_
  have he (B K:A.α):
    Arithmetic.envT A (push B (push K (fun _=>A.zero)))
      (fun i=>if i=0 then .var 0 else .var 1)=windowEnv A B K:=by
    funext i;cases i <;> rfl
  simp only [Arithmetic.substF_eval,he]

-- A search stage C checks for an output B<C with a literal bounded
-- Sigma1 certificate witness w<C. Keeping an explicit stage bound on
-- the witness is essential: arbitrary Sigma1 truth is not a finite test.
def boundedStageMap : TS
  | 0=>.var 0
  | 1=>.var 1
  | _=>.var 3

def boundedStage {f:DFormula} (s:ATG.PAResearch.L2621.Sigma f):DFormula :=
  dexBelow (.var 0) (dexBelow (.var 1) (substF boundedStageMap s.matrix))

noncomputable def boundedStagePaid {f:DFormula} (s:ATG.PAResearch.L2621.Sigma f):
    Paid (boundedStage s) :=
  .ex _ (.ex _ (.subst _ (purePaid (toPureBounded (normalizeBounded s.bounded)))))

theorem boundedStage_eval {f:DFormula} (s:ATG.PAResearch.L2621.Sigma f)
    (A:Arithmetic.{0}) (P:ModelsPA A) (C K:A.α):
    feval A (windowEnv A C K) (boundedStage s)↔
    ∃B w:A.α,ltP A B C∧ltP A w C∧feval A (push w (windowEnv A B K)) s.matrix:=by
  unfold boundedStage
  rw [pure_dex A P]
  have he (B w:A.α):
      Arithmetic.envT A (push w (push B (windowEnv A C K))) boundedStageMap=
        push w (windowEnv A B K):=by
    funext i;rcases i with _|_|i <;> rfl
  constructor
  · rintro ⟨B,hB,h⟩
    obtain ⟨w,hw,hm⟩:=(pure_dex A P _ _ _).mp h
    rw [Arithmetic.substF_eval,he] at hm
    exact ⟨B,w,hB,hw,hm⟩
  · rintro ⟨B,w,hB,hw,hm⟩
    refine ⟨B,hB,(pure_dex A P _ _ _).mpr ⟨w,hw,?_⟩⟩
    rw [Arithmetic.substF_eval,he]
    exact hm

def dovetailD {f:DFormula} (s:ATG.PAResearch.L2621.Sigma f) (g:DFormula):DFormula :=
  minD (dor (boundedStage s) (guardD g))

noncomputable def dovetailPaid {f:DFormula} (s:ATG.PAResearch.L2621.Sigma f) (g:TrueGuard):
    Paid (dovetailD s g.val):=
  paidMin (.or (boundedStagePaid s) (paidGuard (Classical.choice g.property.1)))

theorem dovetail_total {f:DFormula} (s:ATG.PAResearch.L2621.Sigma f) (g:TrueGuard)
    (hguard:∀M:Arithmetic.{0},ModelsPA M→NoViolation M g.val→
      ∀K:M.α,∃B:M.α,feval M (windowEnv M B K) f):ModelTotal (dovetailD s g.val):=by
  classical
  intro M PM K
  apply min_total M PM
  by_cases hbad:∃x,Violates M g.val x
  · obtain ⟨x,hx⟩:=hbad
    refine ⟨M.succ x,(Arithmetic.dor_eval _ _ _ _).mpr (Or.inr ?_)⟩
    exact (guard_eval M PM _ _ _).mpr ⟨x,lt_self_succ M (core_of_literal_PA M PM) _,hx⟩
  · obtain ⟨B,hB⟩:=hguard M PM (fun x hx=>hbad ⟨x,hx⟩) K
    obtain ⟨w,hw⟩:=(s.exact M PM _).mp hB
    let C:=M.succ (M.add B w)
    have hb:ltP M B C:=(lt_succ_le M (core_of_literal_PA M PM) _ _).mpr (add_ge_left M B w)
    have hW:ltP M w C:=(lt_succ_le M (core_of_literal_PA M PM) _ _).mpr
      (add_ge_right M (core_of_literal_PA M PM) B w)
    exact ⟨C,(Arithmetic.dor_eval _ _ _ _).mpr (Or.inl
      ((boundedStage_eval s M PM C K).mpr ⟨B,w,hb,hW,hw⟩))⟩

-- Standard guard truth eliminates the fallback. The PA-total graph
-- returns a numerical stage strictly above an actual standard output.
theorem dovetail_standard_bound {f:DFormula} (s:ATG.PAResearch.L2621.Sigma f) (g:TrueGuard)
    (K C:Nat) (h:feval StandardNat (windowEnv StandardNat C K) (dovetailD s g.val)):
    ∃B:Nat,B<C∧feval StandardNat (windowEnv StandardNat B K) f:=by
  have hm:=((min_eval StandardNat StandardNat_PA _ _ _).mp h).1
  have hv:= (feval_expanded StandardNat (core_of_literal_PA StandardNat StandardNat_PA) _ _).mp hm
  rcases (Arithmetic.dor_eval _ _ _ _).mp hv with hs|hb
  · obtain ⟨B,w,hB,_,hw⟩:=(boundedStage_eval s StandardNat StandardNat_PA C K).mp hs
    exact ⟨B,(std_lt B C).mp hB,(s.exact StandardNat StandardNat_PA _).mpr ⟨w,hw⟩⟩
  · obtain ⟨x,_,hx⟩:=(guard_eval StandardNat StandardNat_PA _ _ _).mp hb
    exact False.elim (g.property.2 x hx)

-- Semantic Kreisel-style conservation of witness bounds. An arbitrary
-- literal Sigma1 graph total in PA+true Pi1 has a PA-total literal Sigma1
-- standard witness majorant. It does not require the original graph's
-- correctness to be provable in PA, nor unique output.
theorem truePi1_total_has_PA_bound {f:DFormula} (s:ATG.PAResearch.L2621.Sigma f)
    (h:∀M:Arithmetic.{0},ModelsPA M→TruePi1Model M→
      ∀K:M.α,∃B:M.α,feval M (windowEnv M B K) f):
    ∃q:DFormula,Nonempty (ATG.PAResearch.L2621.Sigma q)∧ModelTotal q∧
      ∀K C:Nat,feval StandardNat (windowEnv StandardNat C K) q→
        ∃B:Nat,B<C∧feval StandardNat (windowEnv StandardNat B K) f:=by
  obtain ⟨g,hg⟩:=sufficient_single_guard (totalGraphD f)
    (fun M PM hπ=>(totalGraphD_eval M f).mpr (h M PM hπ))
  have hguard:∀M:Arithmetic.{0},ModelsPA M→NoViolation M g.val→
    ∀K:M.α,∃B:M.α,feval M (windowEnv M B K) f:=
    fun M PM hv=>(totalGraphD_eval M f).mp (hg M PM hv)
  exact ⟨dovetailD s g.val,⟨(delta_paid (dovetailPaid s g)).yes⟩,dovetail_total s g hguard,
    fun K C hc=>dovetail_standard_bound s g K C hc⟩

-- If every PA-total Sigma1 bound is exceeded by *every* valid standard
-- output at some input, this graph totality is unprovable even in the
-- true-Pi1 extension. For a uniquely represented standard function,
-- this is exactly a witness-growth separator of the classical kind.
def OutrunsPAWitnessBounds (f:DFormula):Prop :=
  ∀q:DFormula,Nonempty (ATG.PAResearch.L2621.Sigma q)→ModelTotal q→
    ∃K C:Nat,feval StandardNat (windowEnv StandardNat C K) q∧
      ∀B:Nat,feval StandardNat (windowEnv StandardNat B K) f→¬B<C

theorem growth_separator_has_strong_countermodel {f:DFormula}
    (s:ATG.PAResearch.L2621.Sigma f) (hg:OutrunsPAWitnessBounds f):
    RefutedInTruePi1PA (totalGraphD f):=by
  classical
  by_contra hn
  have ht:∀M:Arithmetic.{0},ModelsPA M→TruePi1Model M→
      ∀K:M.α,∃B:M.α,feval M (windowEnv M B K) f:=by
    intro M PM hπ
    apply (totalGraphD_eval M f).mp
    by_contra hf
    exact hn ⟨M,PM,hπ,hf⟩
  obtain ⟨q,hq,hqt,hbound⟩:=truePi1_total_has_PA_bound s ht
  obtain ⟨K,C,hC,hall⟩:=hg q hq hqt
  obtain ⟨B,hB,hf⟩:=hbound K C hC
  exact hall B hf hB

theorem dense_coverage_blocks_growth_separator {f:DFormula}
    (s:ATG.PAResearch.L2621.Sigma f) (hg:OutrunsPAWitnessBounds f)
    (a b:Nat)
    (hc:∀K:Nat,Covers StandardNat StandardNat_PA K ((2:Nat)^(2^(a*K+b)+1))):
    ¬NegativeDominates (totalGraphD f) :=
  dense_actual_coverage_blocks_strong_separator a b hc
    (growth_separator_has_strong_countermodel s hg)

#print axioms totalGraphD_eval
#print axioms boundedStage_eval
#print axioms dovetail_total
#print axioms dovetail_standard_bound
#print axioms truePi1_total_has_PA_bound
#print axioms growth_separator_has_strong_countermodel
#print axioms dense_coverage_blocks_growth_separator
end ATG.PAResearch.L2661
