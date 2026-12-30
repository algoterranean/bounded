import LogDepth2835
import Mathlib.Data.Nat.Log
namespace Z2835
open ATG.PaperII

theorem exact_count_of_names (f:CNF)(xs:List Nat)(hn:xs.Nodup)
    (he:∀i,i∈xs↔∃c∈f,∃l∈c,l.zeroBasedName=i):
    varCount f=xs.length:=by
  unfold varCount
  have hh : (names f).Perm xs:=List.perm_ext_iff_of_nodup (names_nodup _) hn |>.mpr
    (fun i=>(names_iff _ i).trans (he i).symm)
  exact hh.length_eq

theorem exact_logCap (f:CNF)(k:Nat)(hl:2^k≤varCount f)(hu:varCount f<2^(k+1)):
    logCap f=k:=by
  have hp:0<2^k:=Nat.pow_pos (by decide)
  have hV:1≤varCount f:=by omega
  rw [logCap,max_eq_right hV,Nat.log2_eq_log_two]
  exact Nat.log_eq_of_pow_le_of_lt_pow hl hu

theorem exact_minusCap (f:CNF)(k:Nat)(hl:2^k≤varCount f)(hu:varCount f<2^(k+1)):
    minusCap f=k-1:=by simp [minusCap,exact_logCap _ _ hl hu]

theorem cap_count_bounds (m b C:Nat)(hC:2^b≤C)(hCb:C<2^(b+1))
    (hk:m+b<2^m):
    2^(m+b)≤C*2^m+(m+b) ∧ C*2^m+(m+b)<2^(m+b+1):=by
  have hl:2^b*2^m≤C*2^m:=Nat.mul_le_mul_right _ hC
  have hu:(C+1)*2^m≤2^(b+1)*2^m:=Nat.mul_le_mul_right _ (by omega)
  rw [Nat.pow_add 2 m b,Nat.mul_comm (2^m) (2^b)]
  constructor
  · omega
  · rw [Nat.add_assoc m b 1,Nat.pow_add 2 m (b+1),Nat.mul_comm (2^m) (2^(b+1))]
    rw [Nat.add_mul,Nat.one_mul] at hu
    omega

theorem actual_log_count (f:CNF)(m b C:Nat)(hC:2^b≤C)(hCb:C<2^(b+1))
    (hk:m+b<2^m)(hcount:varCount f=C*2^m+(m+b)):
    logCap f=m+b ∧ minusCap f=m+b-1:=by
  obtain ⟨hl,hu⟩:=cap_count_bounds m b C hC hCb hk
  rw [←hcount] at hl hu
  exact ⟨exact_logCap f _ hl hu,exact_minusCap f _ hl hu⟩

-- Integer-scaled pruning arithmetic. Prefix removal bound hr from expansion
-- and accumulated cuts; first crossing at most half of remaining graph.
theorem pruning_no_cross (n e h r s:Nat)(hh:0<h)(hn:10*e<h*n)
    (hr:h*r≤2*e)(hs:2*s≤n-r)(hrn:r≤n)
    (hcross:n<2*(r+s))
    (hexp:2*h*(n-(r+s))≤2*e+h*(r+s)):False:=by
  have hsum:r+s≤n:=by omega
  have hlin:2*(r+s)≤n+r:=by omega
  have hmul:=Nat.mul_le_mul_left h hlin
  have hmul2: h*(r+s)≤h*n:=Nat.mul_le_mul_left _ hsum
  have hmul':2*(h*(r+s))≤h*n+h*r:=by
    calc
      2*(h*(r+s))=h*(2*(r+s)):=by ring
      _≤h*(n+r):=hmul
      _=h*n+h*r:=by ring
  have hexp':2*(h*(n-(r+s)))≤2*e+h*(r+s):=by simpa [Nat.mul_assoc] using hexp
  have hdiff:h*(n-(r+s))+h*(r+s)=h*n:=by
    rw [←Nat.mul_add,Nat.sub_add_cancel hsum]
  omega

#print axioms exact_count_of_names
#print axioms exact_logCap
#print axioms exact_minusCap
#print axioms cap_count_bounds
#print axioms actual_log_count
#print axioms pruning_no_cross
end Z2835
