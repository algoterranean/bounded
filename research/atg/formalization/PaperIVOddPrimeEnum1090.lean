import PaperIVUnaryPrime1090
namespace ATG.PaperIVOddPrimeEnum1090
open ATG.PaperIVUnaryPrime1090 ATG.PaperIVPrimeSupply1079 ATG.PaperIVCRTSearch1089

structure EnumRun where
  values : List (List Unit)
  ticks : Nat

/-- Candidate n is represented by n unary cells; the tail recursion
enumerates candidates in increasing order. The extra quadratic charge
covers copying all previous unary buffers, separator/edge control,
and output append at each stage. -/
def enum : List Unit → EnumRun
  | [] => ⟨[],1⟩
  | a::ds =>
    let p := a::ds
    let prev := enum ds
    let c := primeCheck p
    let good := c.ok && !(p == [(),()])
    ⟨if good then prev.values++[p] else prev.values,
      prev.ticks+c.ticks+4*(p.length+1)^2+4⟩

def enumBudget (B : Nat) := B*trialBudget B+1+4*(B+1)^2+4

theorem enum_exact (bound : List Unit) (B : Nat) (hB : bound.length≤B) :
    (enum bound).values.map List.length =
      (List.range (bound.length+1)).filter (fun p => decide (p.Prime ∧ p≠2)) ∧
      (enum bound).ticks≤bound.length*enumBudget B+1 := by
  induction bound with
  | nil => simp [enum,List.range_succ,Nat.not_prime_zero]
  | cons a ds ih =>
    have hd : ds.length≤B := by simp at hB; omega
    obtain ⟨hlist,ht⟩ := ih hd
    obtain ⟨hc,htc⟩ := primeCheck_exact (a::ds) B hB
    have hne : (!((a::ds)==[(),()]))=true ↔ (a::ds).length≠2 := by
      rw [Bool.not_eq_true',beq_eq_false_iff_ne]
      constructor
      · intro h he; apply h
        exact unitList_length_inj (a::ds) [(),()] (by simpa using he)
      · intro h he; apply h; rw [he]; rfl
    have hgood : ((primeCheck (a::ds)).ok && !(a::ds == [(),()]))=true ↔
        (a::ds).length.Prime ∧ (a::ds).length≠2 := by rw [Bool.and_eq_true,hc,hne]
    refine ⟨?_,?_⟩
    · change (List.map List.length
        (if (primeCheck (a::ds)).ok && !((a::ds)==[(),()]) then (enum ds).values++[a::ds] else (enum ds).values))=_
      rw [List.length_cons,List.range_succ,List.filter_append]
      by_cases h : ((primeCheck (a::ds)).ok && !((a::ds)==[(),()]))=true
      · have hh := hgood.1 h
        change (ds.length+1).Prime ∧ ds.length+1≠2 at hh
        rw [if_pos h,List.map_append,hlist]
        simp [hh]
      · have hh : ¬ ((ds.length+1).Prime ∧ ds.length+1≠2) := fun h' => h (hgood.2 h')
        rw [if_neg h,hlist]
        have hnot : Nat.Prime (ds.length+1) → ds.length=1 := by
          intro hp; by_contra hneq; exact hh ⟨hp,by omega⟩
        simpa using hnot

    · change (enum ds).ticks+(primeCheck (a::ds)).ticks+
        4*((a::ds).length+1)^2+4 ≤ _
      have hpow := Nat.pow_le_pow_left (show ds.length+1+1≤B+1 by simp at hB; omega) 2
      rw [List.length_cons,Nat.add_mul,one_mul]
      unfold enumBudget at *
      omega

theorem actual_odd_prime_list (n : Nat) :
    let B:=primeBound n
    let R:=enum (List.replicate B ())
    R.values.map List.length=oddPrimeList n ∧ R.ticks≤B*enumBudget B+1 := by
  let B := primeBound n
  obtain ⟨he,ht⟩ := enum_exact (List.replicate B ()) B (by simp)
  simpa [oddPrimeList,B] using And.intro he ht

#print axioms enum_exact
#print axioms actual_odd_prime_list
end ATG.PaperIVOddPrimeEnum1090
