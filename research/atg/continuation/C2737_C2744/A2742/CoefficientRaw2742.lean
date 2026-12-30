import ExteriorCap
namespace ATG.PaperII.CoefficientRaw2742
open PCMEnum PCMClocked PCMSizeSynthesis ConePack ThresholdPad2726

/-- The physical verifier always receives the empty placeholder, not the
nonstandard threshold. F and q are the only variable packet fields. -/
def rawAccepts (r:Routine)(F c:Word):Bool := accepts r [] F c

def coefficient (p:Word)(K:Nat):Nat := (p.length+1)^K

theorem pay_to_coefficient (a n K:Nat):
    (a+n+2)^K ≤ (a+1)^K*(n+2)^K := by
  rw [←Nat.mul_pow]
  apply Nat.pow_le_pow_left
  calc
    a+n+2 ≤ a*(n+2)+n+2 := by
      have h: a≤a*(n+2):=by
        calc a=a*1 := by simp
             _≤a*(n+2):=Nat.mul_le_mul_left _ (by omega)
      omega
    _=(a+1)*(n+2) := by rw [Nat.add_mul];simp;omega

/-- Complete ordinary unpadded EF proof generator, with the threshold
occurring only in the size theorem, implies a fixed raw physical
record bound. The proof transform is an explicit external hypothesis,
not inferred from mere standard equivalence in an arbitrary model. -/
theorem raw_record_bound (r:Routine)(k:Nat):
    ∃ K, ∀ (p F q:Word), q.length≤(p.length+F.length+2)^k →
      (record r [] F q).length≤coefficient p K*(F.length+2)^K := by
  let qb:=fun B:Nat=>B^k
  let I:=fun B:Nat=>2*(B+qb B)+7
  let R:=fun B:Nat=>2*(qb B+certBudget r.code.length (I B) r.degree)+5
  have hq:PB qb:=pb_pow pb_id k
  have hI:PB I:=pb_add (pb_mul (pb_const 2) (pb_add pb_id hq)) (pb_const 7)
  have hR:PB R:=pb_add (pb_mul (pb_const 2) (pb_add hq (pb_certBudget _ _ I hI))) (pb_const 5)
  obtain ⟨K,hK⟩:=hR
  refine ⟨K,?_⟩
  intro p F q h
  let B:=p.length+F.length+2
  have hB:2≤B:=by simp [B]
  have hIp:(input [] F q).length≤I B:=by
    rw [input_length]; simp [I,qb,B] at *; omega
  have hrec:=record_budget r [] F q r.code.length (I B) r.degree (Nat.le_refl _) hIp (Nat.le_refl _)
  have hRrec:(record r [] F q).length≤R B:=by
    unfold R qb
    change q.length≤B^k at h
    omega
  exact Nat.le_trans hRrec (Nat.le_trans (hK B hB) (pay_to_coefficient _ _ _))

theorem raw_accept_sound (r:Routine)(EF:Word→Word→Bool)
    (same:∀ F q,decisionValue r (input [] F q)=EF F q)
    (sound:∀ F q,EF F q=true→Unsat F)
    (F c:Word)(h:rawAccepts r F c=true):Unsat F:=by
  obtain ⟨q,hq⟩:=accepts_sound _ _ _ _ h
  exact sound F q (by simpa [same] using hq)

theorem raw_coefficient_complete (r:Routine)(EF:Word→Word→Bool)(k:Nat)
    (same:∀ F q,decisionValue r (input [] F q)=EF F q):
    ∃ K,∀ p:Word,
      (∀ F, (RawParser.parse F).isSome=true → Unsat F →
        ∃ q, EF F q=true ∧ q.length≤(p.length+F.length+2)^k) →
      ∀ F,(RawParser.parse F).isSome=true→Unsat F →
        ∃ c,c.length≤coefficient p K*(F.length+2)^K ∧ rawAccepts r F c=true := by
  obtain ⟨K,hK⟩:=raw_record_bound r k
  refine ⟨K,?_⟩
  intro p hp F hf hu
  obtain ⟨q,hq,hqcap⟩:=hp F hf hu
  refine ⟨record r [] F q,hK p F q hqcap,?_⟩
  rw [rawAccepts,record_complete,same,hq]

/-- If the represented anchor is bounded by a standard numerical
size then the coefficient is bounded by a standard numeral. -/
theorem bounded_anchor_coefficient (p:Word)(N K:Nat)(h:p.length≤N):
    coefficient p K≤(N+1)^K := by
  exact Nat.pow_le_pow_left (by omega) _

#print axioms pay_to_coefficient
#print axioms raw_record_bound
#print axioms raw_accept_sound
#print axioms raw_coefficient_complete
#print axioms bounded_anchor_coefficient
end ATG.PaperII.CoefficientRaw2742
