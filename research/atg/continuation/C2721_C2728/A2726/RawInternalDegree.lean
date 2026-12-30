import ExteriorCap
namespace ATG.PaperII.ThresholdPad2726

theorem add_le_raw_power (B a:Nat)(h:2≤B):
    B+a≤B^(a+1) := by
  induction a with
  | zero=>simp
  | succ n ih=>
    rw [Nat.pow_succ]
    have hm:=Nat.mul_le_mul_left (B^(n+1)) h
    have hp:0<B^(n+1):=Nat.pow_pos (by omega)
    omega

/-- Fixed exterior parameter-paid cap transfers to the raw-relative
internally quantified unary exponent. The exponent is itself FP in
length of p, no huge output word is constructed. -/
theorem paid_to_internal (B a k z:Nat)(hB:2≤B)(hz:z≤(B+a)^k):
    z≤B^((a+1)*k) := by
  rw [Nat.pow_mul]
  exact Nat.le_trans hz (Nat.pow_le_pow_left (add_le_raw_power B a hB) k)

theorem padded_checker_fixed (EF:Word→Word→Bool)(r:PCMEnum.Routine)
    (hr:∀ p F q, PCMClocked.decisionValue r (input p F q)=EF (rawPad p F) q)
    (k:Nat):
    ∃ K,∀ p,(∀ g:CNF,p.length≤(encodeCNF g).length→Unsat (encodeCNF g)→
      ∃ q,EF (encodeCNF g) q=true ∧ q.length≤((encodeCNF g).length+2)^k) →
      ∀ f,Unsat (encodeCNF f) →
      ∃ c,accepts r p (encodeCNF f) c=true ∧
        c.length≤(p.length+(encodeCNF f).length+2)^K := by
  obtain ⟨K,hK⟩:=fixed_exterior_record r k
  refine ⟨K,?_⟩
  intro p h f hf
  obtain ⟨q,ha,hq,_⟩:=padded_checker_complete EF r hr p k h f hf
  exact ⟨record r p (encodeCNF f) q,ha,hK _ _ _ hq⟩

#print axioms add_le_raw_power
#print axioms paid_to_internal
#print axioms padded_checker_fixed
end ATG.PaperII.ThresholdPad2726
