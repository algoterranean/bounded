import BoundedWitness2837
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2621
open ATG.PAResearch.L2589 ATG.PAResearch.L2693 ATG.PAResearch.L2701
open Arithmetic (feval push)
set_option maxHeartbeats 2000000

-- Free positions in the literal guard matrix: [w,b,n,d,e].
-- n is the genuine paired input, b a graph output and w its Σ1 witness.
def guardGraphMap2837:TS
  | 0=>.var 0
  | 1=>.var 2
  | 2=>.var 1
  | _=>.zero
def guardBoundMap2837:TS
  | 0=>.var 1
  | 1=>.var 4
  | 2=>.var 3
  | _=>.zero

def majorantMatrix2837 {g:Nat→Nat}(G:StandardGraph g)(f:DFormula):DFormula:=
  .imp (dand (pairAt (.var 4) (.var 3) (.var 2))
    (substF guardGraphMap2837 G.sigma.matrix))
    (substF guardBoundMap2837 (successBelow2837 f))

def majorantGuard2837 {g:Nat→Nat}(G:StandardGraph g)(f:DFormula):DFormula:=
  .all (.all (.all (.all (.all (majorantMatrix2837 G f)))))

def majorantBounded2837 {g:Nat→Nat}(G:StandardGraph g){f:DFormula}(hf:Bounded f):
    Bounded (majorantMatrix2837 G f):=
  .imp (.and (pairAtBound2837 _ _ _) (.subst _ G.sigma.bounded))
    (.subst _ (successBelowBound2837 hf))

variable (A:Arithmetic.{0})(P:ModelsPA A)
include P in
theorem majorantGuardModel2837 {g:Nat→Nat}(G:StandardGraph g)(f:DFormula)(ρ:A.Env):
    feval A ρ (majorantGuard2837 G f)↔
    ∀e d n b,n=pairVal A e d→
      feval A (push n (push b (fun _=>A.zero))) G.form→
      ∃k,leP A k b ∧ modelCoded2829 A f k e d:=by
  change (∀e d n b w,feval A (push w (push b (push n (push d (push e ρ))))) (majorantMatrix2837 G f))↔_
  have he(e d n b w:A.α):Arithmetic.envT A (push w (push b (push n (push d (push e ρ))))) guardGraphMap2837=
    push w (push n (push b (fun _=>A.zero))):=by
    funext i;rcases i with _|_|_|i <;> rfl
  have hb(e d n b w:A.α):Arithmetic.envT A (push w (push b (push n (push d (push e ρ))))) guardBoundMap2837=
    searchEnv2829 A b e d:=by
    funext i;rcases i with _|_|_|i <;> rfl
  have hs(e d n b w:A.α):
      feval A (push w (push b (push n (push d (push e ρ))))) (majorantMatrix2837 G f)↔
      ((n=pairVal A e d ∧ feval A (push w (push n (push b (fun _=>A.zero)))) G.sigma.matrix)→
        ∃k,leP A k b∧modelCoded2829 A f k e d):=by
    change (feval A _ (dand _ _)→feval A _ (substF _ _))↔_
    simp only [Arithmetic.dand_eval,pairAt_model_value,Arithmetic.substF_eval,he,hb,successBelowModel2837 A P]
    rfl
  constructor
  · intro h e d n b hn hg
    obtain ⟨w,hw⟩:=(G.sigma.exact A P _).mp hg
    exact (hs e d n b w).mp (h e d n b w) ⟨hn,hw⟩
  · intro h e d n b w
    apply (hs e d n b w).mpr
    rintro ⟨hn,hw⟩
    exact h e d n b hn ((G.sigma.exact A P _).mpr ⟨w,hw⟩)

include P in
theorem majorantGuardImpliesNegative2837 {g:Nat→Nat}(G:StandardGraph g)(hG:ModelTotal G)
    (ρ:A.Env)(hg:feval A ρ (majorantGuard2837 G pureSigma2Matrix2813)):
    ¬feval A ρ PA_TDec:=by
  obtain ⟨g',h'⟩:=hG A P
  have hh:∀e d,∃z w,counterexampleRel2821 A e d z w:=by
    intro e d
    obtain ⟨k,_,hk⟩:=(majorantGuardModel2837 A P G _ ρ).mp hg e d (pairVal A e d)
      (g' (pairVal A e d)) rfl ((h' _).mpr rfl)
    obtain ⟨z,w,_,hw⟩:=hk
    exact ⟨z,w,hw⟩
  exact (not_congr (originalEnv2837 A P (fun _=>A.zero) ρ)).mp
    ((counterexampleTotalExact2821 A P).mp hh)

theorem std_le2837 (a b:Nat):leP StandardNat a b↔a≤b:=by
  change (∃d:Nat,a+d=b)↔a≤b
  constructor
  · rintro ⟨d,rfl⟩;omega
  · intro h;exact ⟨b-a,by omega⟩

theorem majorantGuardStandard2837 {g:Nat→Nat}(G:StandardGraph g)(ρ:Nat→Nat):
    feval StandardNat ρ (majorantGuard2837 G pureSigma2Matrix2813)↔
    ∀e d:Nat,∃k≤g (Nat.pair e d),codedWitness2829 k (e,d):=by
  rw [majorantGuardModel2837 StandardNat StandardNat_PA G]
  constructor
  · intro h e d
    have hpair:Nat.pair e d=pairVal StandardNat e d:=(standardPairExact2829 e d).symm
    obtain ⟨k,hk,hw⟩:=h e d (Nat.pair e d) (g (Nat.pair e d)) hpair ((G.exact _).mpr rfl)
    exact ⟨k,(std_le2837 _ _).mp hk,(modelCodedStandard2829 k e d).mp hw⟩
  · intro h e d n b hn hg
    have he:n=Nat.pair e d:=hn.trans (standardPairExact2829 e d)
    have hb:b=g n:=(G.exact _).mp hg
    subst n;subst b
    obtain ⟨k,hk,hw⟩:=h e d
    rw [←standardPairExact2829 e d] at hk
    exact ⟨k,(std_le2837 _ _).mpr hk,(modelCodedStandard2829 k e d).mpr hw⟩

#print axioms majorantBounded2837
#print axioms majorantGuardModel2837
#print axioms majorantGuardImpliesNegative2837
#print axioms majorantGuardStandard2837
end ATG.PAResearch.L2781
