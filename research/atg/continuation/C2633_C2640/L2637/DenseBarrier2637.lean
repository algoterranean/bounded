import TailMajorant2629
namespace ATG.PAResearch.L2637
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2541 ATG.PAResearch.L2549 ATG.PAResearch.L2581 ATG.PAResearch.L2589 ATG.PAResearch.L2613 ATG.PAResearch.L2621 ATG.PAResearch.L2629
open Arithmetic (feval push teval)
set_option maxHeartbeats 1500000

-- Elementary double-exponential numerical input cutoff:
-- B=2^(2^(a*K+b)+1), with actual arbitrary-PA power graphs.
def denseBoundD (a b:Nat):DFormula :=
  .ex (dand (powAt (numT 2) (.add (.mul (numT a) (.var 2)) (numT b)) (.var 0))
            (powAt (numT 2) (.succ (.var 0)) (.var 1)))

def denseBound_sigma (a b:Nat):ATG.PAResearch.L2621.Sigma (denseBoundD a b):=
  sigma_ex (sigma_and (sigma_powAt _ _ _) (sigma_powAt _ _ _))

theorem denseBound_eval (A:Arithmetic.{0}) (P:ModelsPA A) (a b:Nat) (B K:A.α):
    feval A (windowEnv A B K) (denseBoundD a b) ↔
      ∃n,PowGraph A P (teval A (fun _=>A.zero) (numT 2))
          (A.add (A.mul (teval A (fun _=>A.zero) (numT a)) K)
                        (teval A (fun _=>A.zero) (numT b))) n ∧
         PowGraph A P (teval A (fun _=>A.zero) (numT 2)) (A.succ n) B:=by
  unfold denseBoundD
  change (∃n,feval A (push n (windowEnv A B K)) (dand _ _))↔_
  apply exists_congr
  intro n
  rw [Arithmetic.dand_eval,powAt_eval A P,powAt_eval A P]
  change (PowGraph A P (teval A (push n (windowEnv A B K)) (numT 2))
      (A.add (A.mul (teval A (push n (windowEnv A B K)) (numT a)) K)
                      (teval A (push n (windowEnv A B K)) (numT b))) n ∧
     PowGraph A P (teval A (push n (windowEnv A B K)) (numT 2)) (A.succ n) B) ↔ _
  rw [numT_constant A (push n (windowEnv A B K)) (fun _=>A.zero) 2,
      numT_constant A (push n (windowEnv A B K)) (fun _=>A.zero) a,
      numT_constant A (push n (windowEnv A B K)) (fun _=>A.zero) b]

theorem denseBound_total (a b:Nat):ModelTotal (denseBoundD a b):=by
  intro A P K
  let two:=teval A (fun _=>A.zero) (numT 2)
  let exp:=A.add (A.mul (teval A (fun _=>A.zero) (numT a)) K) (teval A (fun _=>A.zero) (numT b))
  obtain ⟨n,hn,hnU⟩:=pow_graph_total_unique A P two exp
  obtain ⟨B,hB,hBU⟩:=pow_graph_total_unique A P two (A.succ n)
  refine ⟨B,(denseBound_eval A P a b B K).mpr ⟨n,hn,hB⟩,?_⟩
  intro B' h
  obtain ⟨n',hn',hB'⟩:=(denseBound_eval A P a b B' K).mp h
  have he:n'=n:=hnU n' hn'
  subst n'
  exact hBU B' hB'

-- Standard closed-graph arithmetic exponentiation is ordinary natural power.
theorem power_standard (b k y:Nat):PowGraph StandardNat StandardNat_PA b k y↔y=b^k := by
  induction k generalizing y with
  | zero=>
    constructor
    · intro h;exact power_zero_graph StandardNat StandardNat_PA _ _ h
    · intro h
      obtain ⟨u,hu,_⟩:=pow_graph_total_unique StandardNat StandardNat_PA b (0:Nat)
      have hu':u=(1:Nat):=power_zero_graph StandardNat StandardNat_PA _ _ hu
      rw [hu'] at hu
      rw [h];exact hu
  | succ k ih=>
    constructor
    · intro h
      obtain ⟨u,hu,hy⟩:=power_next_graph StandardNat StandardNat_PA b k y h
      rw [hy,(ih u).mp hu]
      change b*b^k=b^(k+1)
      rw [Nat.pow_succ,Nat.mul_comm]
    · intro h
      obtain ⟨u,hu,_⟩:=pow_graph_total_unique StandardNat StandardNat_PA b (k+1)
      obtain ⟨v,hv,heu⟩:=power_next_graph StandardNat StandardNat_PA b k u hu
      rw [(ih v).mp hv] at heu
      have he:u=y:=by
        change u=b*b^k at heu
        rw [heu,h,Nat.pow_succ,Nat.mul_comm]
      exact he▸hu

theorem denseBound_standard (a b B K:Nat):
    feval StandardNat (windowEnv StandardNat B K) (denseBoundD a b) ↔ B=2^(2^(a*K+b)+1) := by
  rw [denseBound_eval StandardNat StandardNat_PA]
  simp only [numT_standard,power_standard]
  change (∃n:Nat,n=2^(a*K+b)∧B=2^(n+1))↔_
  constructor
  · rintro ⟨n,rfl,h⟩;exact h
  · intro h;exact ⟨_,rfl,h⟩

-- Standard coverage at the explicit elementary bound suffices; no
-- internal PA proof of external circuit hardness is assumed.
theorem dense_bound_excludes_truePi1 (a b:Nat)
    (h:∀K:Nat,Covers StandardNat StandardNat_PA K (2^(2^(a*K+b)+1))):
    ¬(∃M:Arithmetic.{0},ModelsPA M∧TruePi1Model M∧∃ρ:M.Env,feval M ρ PA_TDec):=
  sigma_majorant_excludes_truePi1_positive
    ⟨denseBoundD a b,⟨denseBound_sigma a b⟩,denseBound_total a b,fun K B hg=>by
      rw [(denseBound_standard a b B K).mp hg];exact h K⟩

#print axioms denseBound_sigma
#print axioms denseBound_eval
#print axioms denseBound_total
#print axioms power_standard
#print axioms denseBound_standard
#print axioms dense_bound_excludes_truePi1
end ATG.PAResearch.L2637
