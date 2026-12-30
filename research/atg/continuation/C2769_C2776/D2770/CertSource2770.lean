import Std
namespace D2770

-- Length-stratified Levin search: enumerate every l-bit program
-- and simulate for 2^(K-l) steps at stage K (finite even for
-- programs that do not halt). Per-stratum aggregate step count.
theorem stratum_budget (K l:Nat)(h:l≤K):
    2^l*2^(K-l)=2^K:=by
  rw [←Nat.pow_add,show l+(K-l)=K by omega]

theorem own_stage_paid (l j t:Nat)(ht:t≤2^j):
    l≤l+j ∧ t≤2^((l+j)-l) :=by
  refine ⟨by omega,?_⟩
  simpa [show l+j-l=j by omega] using ht

def certified (Sat:Prop) (sign:Bool):Prop :=
  if sign then Sat else ¬Sat

def failureMatrix (Good:Prop)(sign:Bool)(Val:Nat→Prop)(w z:Nat):Prop :=
  ¬Good ∨ (sign=false ∧ Val w) ∨ (sign=true ∧ ¬Val z)

-- A supplied genuine correct timely terminal destroys EVERY proposed
-- alleged wrong-sign witness; actual satisfying witness is the
-- teacher's z for a YES record. NO requires no negative surrogate.
theorem timely_correct_refutes (Good:Prop) (sign:Bool) (Val:Nat→Prop)
    (hgood:Good) (hs:certified (∃ z,Val z) sign) :
    ∀ w,∃ z,¬failureMatrix Good sign Val w z:=by
  intro w
  cases sign with
  | false=>
    refine ⟨0,?_⟩
    simp only [certified] at hs
    unfold failureMatrix
    simp only [Bool.false_eq_true, false_and, or_false,true_and]
    intro h
    rcases h with h|h
    · exact h hgood
    · exact hs ⟨w,h⟩
  | true=>
    simp only [certified,if_true] at hs
    obtain ⟨z,hz⟩:=hs
    refine ⟨z,?_⟩
    intro h
    unfold failureMatrix at h
    rcases h with h|h|h
    · exact h hgood
    · exact Bool.noConfusion h.1
    · exact h.2 hz

-- A winning failure proposal against a correct certifying decider
-- must evade the genuine timely terminal, irrespective of sign.
theorem winning_requires_untimely (Good:Prop)(sign:Bool)(Val:Nat→Prop)
    (hs:certified (∃ z,Val z) sign)
    (win:∃ w,∀ z,failureMatrix Good sign Val w z):¬Good:=by
  intro hgood
  obtain ⟨w,hw⟩:=win
  obtain ⟨z,hz⟩:=timely_correct_refutes Good sign Val hgood hs w
  exact hz (hw z)

-- A correct witness/proof-producing routine that fits the actual
-- search schedule gives a timely terminal by the paid machine bound.
theorem winning_excludes_paid_program (τ B j t:Nat)
    (hbound: t≤2^j → τ≤B)
    (win:¬ τ≤B) : ¬t≤2^j :=by
  intro h;exact win (hbound h)

#print axioms stratum_budget
#print axioms own_stage_paid
#print axioms timely_correct_refutes
#print axioms winning_requires_untimely
#print axioms winning_excludes_paid_program
end D2770
