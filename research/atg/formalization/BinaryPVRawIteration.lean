import BinaryPVSortedRep
import BinaryPVSelect

/-! Raw-clock iteration. Unlike magnitude-index iteration, the formed
step receives the actual binary notation predecessor, so its bit length
is the old unary number index. -/
namespace ATG.BinaryPVRawIteration
open ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVIteration ATG.BinaryPVCut
noncomputable section
set_option maxHeartbeats 1000000

theorem raw_iter_exact {n:Nat}(g:Code n)(h:Code (n+2))(b:Code (n+1))(x:Args n)
    (f:Nat→Nat)(h0:f 0=evalCode g x)
    (hs:∀ u:Nat,evalCode h (stepArgs (f u.size) u x)=f (u.size+1))
    (hb:∀ c:Nat,f c.size≤evalCode b (push c x))(c:Nat):
    evalCode (.notation g h h b) (push c x)=f c.size:=by
  induction c using Nat.strong_induction_on with
  | h c ih=>
    by_cases hc:c=0
    · subst c
      change recValue _ _ _ _ (tail (push 0 x)) 0=f (Nat.size 0)
      rw [push_tail,Nat.size_zero,recValue_zero]
      · exact h0.symm
      · have hh:=hb 0;rw [Nat.size_zero,h0] at hh;exact hh
    · have hsize:c.size=(c/2).size+1:=by simpa [msp] using size_half c hc
      have hh:=ih (c/2) (by omega)
      change recValue _ _ _ _ (tail (push c x)) c=f c.size
      rw [push_tail,recValue,dif_neg hc]
      have he:recValue (evalCode g) (evalCode h) (evalCode h) (evalCode b) x (c/2)=f (c/2).size:=by
        simpa only [evalCode,push_zero,push_tail] using hh
      simp only [he,ite_self]
      change capValue (evalCode h (stepArgs (f (c/2).size) (c/2) x)) (evalCode b (push c x))=_
      rw [hs,←hsize]
      exact capValue_eq (hb c)

#print axioms raw_iter_exact
end
end ATG.BinaryPVRawIteration
