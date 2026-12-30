import LeastDelta2621
import EscapeExact2613
namespace ATG.PAResearch.L2621
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2589 ATG.PAResearch.L2597 ATG.PAResearch.L2613
open Arithmetic (feval push)
set_option maxHeartbeats 1500000

-- Every paid finite-test matrix is genuinely Delta1 over pure arithmetic
-- in arbitrary PA models, using the actual native Bad dual certificate.
def delta_paid {f:DFormula} (h:Paid f):Delta f :=
  match h with
  | .eq a b=>delta_bounded (.eq a b)
  | .lt a b=>delta_bounded (.lt a b)
  | .le a b=>delta_bounded (.le a b)
  | .bad=>delta_failure
  | .neg p=>delta_neg (delta_paid p)
  | .imp p q=>delta_imp (delta_paid p) (delta_paid q)
  | .and p q=>delta_and (delta_paid p) (delta_paid q)
  | .or p q=>delta_or (delta_paid p) (delta_paid q)
  | .subst s p=>delta_subst s (delta_paid p)
  | .all t p=>delta_dall t (delta_paid p)
  | .ex t p=>delta_dex t (delta_paid p)

def toPureBounded {f:DFormula} (p:LiteralBounded f):PureBounded f :=
  match p with
  | .eq a b=>.eq a b
  | .lt a b=>.lt a b
  | .le a b=>.le a b
  | .neg p=>.neg (toPureBounded p)
  | .imp p q=>.imp (toPureBounded p) (toPureBounded q)
  | .and p q=>.and (toPureBounded p) (toPureBounded q)
  | .or p q=>.or (toPureBounded p) (toPureBounded q)
  | .all t p=>.all t (toPureBounded p)
  | .ex t p=>.ex t (toPureBounded p)

theorem allK_inner (k:Nat) (f:DFormula):allK k (.all f)=allK (k+1) f:=by
  induction k with
  | zero=>rfl
  | succ k ih=>simp only [allK,ih]

-- Replaces a paid universal closure by a pure Pi1 formula, adding the
-- universal certificate variable for the computation of a counterexample.
theorem universal_paid_to_pi1 (A:Arithmetic.{0}) (P:ModelsPA A) (k:Nat)
    {f:DFormula} (p:Paid f) (ρ:A.Env):
    feval A ρ (allK k f)↔feval A ρ (allK (k+1) (.neg (delta_paid p).no.matrix)) := by
  have hb (η:A.Env):feval A η f↔feval A η (.all (.neg (delta_paid p).no.matrix)) := by
    have h:=((delta_paid p).no.exact A P η)
    change (¬feval A η f)↔(∃w,feval A (push w η) (delta_paid p).no.matrix) at h
    change feval A η f↔∀w,¬feval A (push w η) (delta_paid p).no.matrix
    classical
    constructor
    · intro hp w hw;exact (h.mpr ⟨w,hw⟩) hp
    · intro hw;by_contra hn
      obtain ⟨w,he⟩:=h.mp hn
      exact hw w he
  rw [←allK_inner,allK_eval,allK_eval]
  exact forall_congr' (fun l=>imp_congr Iff.rfl (hb (assign A ρ l)))

theorem purePi1_iff_paidUniversal (M:Arithmetic.{0}) (PM:ModelsPA M):
    TruePi1Model M↔TruePaidUniversalModel M:=by
  constructor
  · intro h k f ⟨pf⟩ hs
    let mat:=(delta_paid pf).no.matrix
    have pm:PureBounded (.neg mat):=.neg (toPureBounded (normalizeBounded (delta_paid pf).no.bounded))
    have hstd:feval StandardNat (fun _=>(0:Nat)) (allK (k+1) (.neg mat)):=
      (universal_paid_to_pi1 StandardNat StandardNat_PA k pf _).mp hs
    exact (universal_paid_to_pi1 M PM k pf _).mpr (h (k+1) (.neg mat) ⟨pm⟩ hstd)
  · intro h k f ⟨pf⟩ hs
    exact h k f ⟨purePaid pf⟩ hs

-- The exact strength of repaired escape is now the pure true-Pi1 extension,
-- not an additional uncharacterized language with an oracle truth predicate.
theorem paid_escape_truePi1_exact :
    PaidEscape↔∃M:Arithmetic.{0},ModelsPA M∧TruePi1Model M∧∃ρ:M.Env,feval M ρ PA_TDec := by
  constructor
  · exact actual_truePi1_positive
  · rintro ⟨M,PM,hπ,ρ,hD⟩
    exact paid_escape_exact.mpr ⟨M,PM,(purePi1_iff_paidUniversal M PM).mp hπ,ρ,hD⟩

#print axioms delta_paid
#print axioms toPureBounded
#print axioms universal_paid_to_pi1
#print axioms purePi1_iff_paidUniversal
#print axioms paid_escape_truePi1_exact
end ATG.PAResearch.L2621
