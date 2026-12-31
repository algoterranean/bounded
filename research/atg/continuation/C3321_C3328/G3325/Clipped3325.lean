import Std
namespace G3325

def cp (b t:Nat):Nat→Nat
  | 0=>min t 1
  | d+1=>min t (cp b t d*b)

theorem cpExact (b t d:Nat)(hb:1≤b):cp b t d=min t (b^d):=by
  induction d with
  | zero=>rfl
  | succ d ih=>
    rw [cp,ih,Nat.pow_succ]
    by_cases h:t≤b^d
    · rw [Nat.min_eq_left h]
      have ht:t≤t*b:=Nat.le_mul_of_pos_right t (by omega)
      rw [Nat.min_eq_left ht,Nat.min_eq_left (Nat.le_trans h
        (Nat.le_mul_of_pos_right (b^d) (by omega)))]
    · rw [Nat.min_eq_right (by omega : b^d≤t)]

theorem cpTest(b t d:Nat)(hb:1≤b):cp b t d=t↔t≤b^d:=by
  rw [cpExact b t d hb]
  constructor
  · intro h
    exact h ▸ Nat.min_le_right t (b^d)
  · exact Nat.min_eq_left

theorem cpStable (b t d e:Nat)(hb:1≤b)(hd:d≤e)(h:cp b t d=t):
    cp b t e=t:=by
  apply (cpTest b t e hb).mpr
  exact Nat.le_trans ((cpTest b t d hb).mp h) (Nat.pow_le_pow_right (by omega) hd)

theorem cpBudget (b t d:Nat)(hb:2≤b)(ht:t≠0):
    cp b t (min d (t.log2+1))=cp b t d:=by
  have hcap:t≤b^(t.log2+1):=Nat.le_trans
    (Nat.le_of_lt ((Nat.log2_lt ht).mp (by omega)))
    (Nat.pow_le_pow_left hb _)
  by_cases h:d≤t.log2+1
  · rw [Nat.min_eq_left h]
  · have h1:t.log2+1≤d:=by omega
    rw [Nat.min_eq_right h1]
    have hs:cp b t (t.log2+1)=t:=(cpTest b t _ (by omega)).mpr hcap
    rw [hs,cpStable b t (t.log2+1) d (by omega) h1 hs]

#print axioms cpExact
#print axioms cpTest
#print axioms cpStable
#print axioms cpBudget
end G3325
