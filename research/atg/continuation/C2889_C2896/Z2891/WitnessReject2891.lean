import Std
namespace Z2891.WitnessReject

-- Exact finite arithmetic of the verifier's normalized modular residues.
theorem range_step (p B c a b:Nat) (hp:2*B<p)
    (hc:c=(a+b)%p) (h:c>2*B): a>B ∨ b>B := by
  by_cases ha:a>B
  · exact Or.inl ha
  · right
    by_cases hb:b>B
    · exact hb
    · have hh:a+b<p:=by omega
      rw [Nat.mod_eq_of_lt hh] at hc
      omega

theorem zero_step (p B a b:Nat) (hp:2*B<p)
    (hc:0=(a+b)%p) (h:a≤B) (h':b≤B): a=0 ∧ b=0 := by
  have hh:a+b<p:=by omega
  rw [Nat.mod_eq_of_lt hh] at hc
  omega

-- Query a purported prover's claim c and two next claims at each Boolean
-- prefix. For actual SC these are extracted by evaluating its submitted
-- polynomial messages at 0 and 1. A bad prefix either fails the modular
-- recurrence or has a false terminal claim.
def Bad (p:Nat)(claim:List Bool→Nat)(value:List Bool→Bool)
    (n:Nat)(s:List Bool):Prop :=
  (s.length=n ∧ claim s ≠ (if value s then 1 else 0)) ∨
  (s.length<n ∧ claim s ≠ (claim (s++[false])+claim (s++[true]))%p)

def rangePath (p:Nat)(claim:List Bool→Nat)(s:List Bool):Nat→List Bool
 | 0 => s
 | r+1 =>
    if claim s ≠ (claim (s++[false])+claim (s++[true]))%p then s
    else rangePath p claim (s++[decide (claim (s++[false])≤2^r)]) r

theorem range_path_bad (p:Nat)(claim:List Bool→Nat)(value:List Bool→Bool)
    (n r:Nat)(s:List Bool)
    (hs:s.length+r=n)(hp:2^r<p)(hc:claim s>2^r):
    Bad p claim value n (rangePath p claim s r) := by
  induction r generalizing s with
  | zero =>
    simp [rangePath,Bad] at *
    left
    refine ⟨hs,?_⟩
    by_cases hv:value s=true <;> simp [hv] <;> omega
  | succ r ih =>
    have hp':2*2^r<p:=by rw [Nat.pow_succ, Nat.mul_comm] at hp; exact hp
    have hp'':2^r<p:=by omega
    have hc':claim s>2*2^r:=by rw [Nat.pow_succ, Nat.mul_comm] at hc; exact hc
    by_cases h:claim s ≠ (claim (s++[false])+claim (s++[true]))%p
    · simp only [rangePath,if_pos h]
      exact Or.inr ⟨by omega,h⟩
    · simp only [rangePath,if_neg h]
      have hchild:=range_step p (2^r) (claim s) (claim (s++[false])) (claim (s++[true])) hp' (Classical.not_not.mp h) hc'
      by_cases hl:claim (s++[false])≤2^r
      · simp only [decide_eq_true_eq.mpr hl]
        apply ih (s++[true]) (by simp;omega) hp''
        omega
      · have he:decide (claim (s++[false])≤2^r)=false:=decide_eq_false_iff_not.mpr hl
        rw [he]
        apply ih (s++[false]) (by simp;omega) hp''
        omega

-- Walk the actual satisfying witness while the current claim remains
-- zero. If any child has excess range, delegate to rangePath.
def zeroPath (p:Nat)(claim:List Bool→Nat)(s:List Bool):List Bool→List Bool
 | [] => s
 | bit::rest =>
   if claim s ≠ (claim (s++[false])+claim (s++[true]))%p then s
   else if claim (s++[false])>2^rest.length then
     rangePath p claim (s++[false]) rest.length
   else if claim (s++[true])>2^rest.length then
     rangePath p claim (s++[true]) rest.length
   else zeroPath p claim (s++[bit]) rest

theorem zero_path_bad (p:Nat)(claim:List Bool→Nat)(value:List Bool→Bool)
    (n:Nat)(s w:List Bool)
    (hs:s.length+w.length=n)(hp:2^w.length<p)(hc:claim s=0)
    (hw:value (s++w)=true):
    Bad p claim value n (zeroPath p claim s w) := by
  induction w generalizing s with
  | nil =>
    simp [zeroPath,Bad] at *
    exact Or.inl ⟨hs,by simp [hc,hw]⟩
  | cons bit rest ih =>
    have hp':2*2^rest.length<p:=by
      simp only [List.length_cons,Nat.pow_succ,Nat.mul_comm] at hp
      exact hp
    have hp'':2^rest.length<p:=by omega
    have hlen:s.length+1+rest.length=n:=by simp at hs;omega
    by_cases h:claim s ≠ (claim (s++[false])+claim (s++[true]))%p
    · simp only [zeroPath,if_pos h]
      exact Or.inr ⟨by omega,h⟩
    · by_cases hl:claim (s++[false])>2^rest.length
      · simp only [zeroPath,if_neg h,if_pos hl]
        exact range_path_bad p claim value n rest.length (s++[false]) (by simp;omega) hp'' hl
      · by_cases hr:claim (s++[true])>2^rest.length
        · simp only [zeroPath,if_neg h,if_neg hl,if_pos hr]
          exact range_path_bad p claim value n rest.length (s++[true]) (by simp;omega) hp'' hr
        · simp only [zeroPath,if_neg h,if_neg hl,if_neg hr]
          have hz:0=(claim (s++[false])+claim (s++[true]))%p:=by rw [←hc];exact Classical.not_not.mp h
          have hz':=zero_step p (2^rest.length) _ _ hp' hz (by omega) (by omega)
          apply ih (s++[bit]) (by simp;omega) hp''
          · cases bit
            · exact hz'.1
            · exact hz'.2
          · simpa [List.append_assoc] using hw

theorem witness_reject (p:Nat)(claim:List Bool→Nat)(value:List Bool→Bool)
    (w:List Bool)(hp:2^w.length<p)(hc:claim []=0)(hw:value w=true):
    Bad p claim value w.length (zeroPath p claim [] w) :=
  zero_path_bad p claim value w.length [] w (by simp) hp hc (by simpa using hw)

#print axioms range_step
#print axioms zero_step
#print axioms range_path_bad
#print axioms zero_path_bad
#print axioms witness_reject
end Z2891.WitnessReject
