import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
namespace Z2875
open scoped BigOperators

-- Conditioned on a Boolean input x, all remaining nonselector wires
-- are Boolean. The base circuit clause product is its exact 0/1 value.
-- Contradictory unit clauses on fresh t multiply by t(1−t), so entire
-- next-round sum is the number of accepting extensions times that factor.
theorem prefix_count {R:Type*}[CommRing R]{ι:Type*}(s:Finset ι)(accept:ι→Bool)(t:R):
    (∑ i∈s, t*(1-t)*(if accept i then (1:R) else 0)) =
      ((s.filter (fun i=>accept i=true)).card:R)*t*(1-t):=by
  classical
  rw [←Finset.mul_sum]
  have h:(∑ i∈s,(if accept i then (1:R) else 0))=
      ((s.filter (fun i=>accept i=true)).card:R):=by
    rw [←Finset.sum_filter]
    simp
  rw [h]
  ring

theorem extract_at_two {R:Type*}[Field R](h2:(2:R)≠0)(k:R):
    (k*2*(1-2))/(-2)=k:=by
  have hn:(-2:R)≠0:=neg_ne_zero.mpr h2
  apply (div_eq_iff hn).2
  ring

theorem count_mod_exact (k p:Nat)(h:k<p):k%p=k:=Nat.mod_eq_of_lt h

#print axioms prefix_count
#print axioms extract_at_two
#print axioms count_mod_exact
end Z2875
