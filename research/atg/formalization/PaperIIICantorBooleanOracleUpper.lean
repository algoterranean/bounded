import PaperIIICantorBooleanOraclePrefix

namespace ATG.GuardedResourcePrograms
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.GuardedDualPrograms ATGPaperIIIActualMixedCut
open scoped Computability
noncomputable section
set_option maxHeartbeats 500000
set_option linter.unusedSimpArgs false

theorem boolFoldPrefix_rel (S:Set Nat) :
    Rel {setOracle S} (fun x=>boolFoldPrefix S x.unpair.1 x.unpair.2) := by
  let O : OracleFamily := {setOracle S}
  have hcode : Primrec (fun x:Nat=>Nat.pair x.unpair.1 x.unpair.2.unpair.1) :=
    Primrec₂.natPair.comp (Primrec.fst.comp Primrec.unpair)
      (Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair)))
  have h₁ : Rel O (fun x:Nat=>boolPrefixBit S (Nat.pair x.unpair.1 x.unpair.2.unpair.1).unpair.1
      (Nat.pair x.unpair.1 x.unpair.2.unpair.1).unpair.2) :=
    rel_comp (O:=O) (f:=fun x:Nat=>boolPrefixBit S x.unpair.1 x.unpair.2)
      (g:=fun x:Nat=>Nat.pair x.unpair.1 x.unpair.2.unpair.1) (boolPrefix_rel S) (rel_prim O hcode)
  have h₁' : Rel O (fun x:Nat=>boolPrefixBit S x.unpair.1 x.unpair.2.unpair.1) := by
    simpa only [Nat.unpair_pair] using h₁
  have h₂ : Rel O (fun x:Nat=>x.unpair.2.unpair.2) :=
    rel_prim O (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair)))
  have hstep : Rel O (fun x:Nat=>x.unpair.2.unpair.2 * boolPrefixBit S x.unpair.1 x.unpair.2.unpair.1) :=
    rel_binary (F:=Nat.mul) h₂ h₁' Primrec.nat_mul
  have hinit : Rel O (fun _:Nat=>1) := rel_prim O (Primrec.const 1)
  have h:=rel_prec (O:=O) (f:=fun _:Nat=>1)
    (H:=fun x:Nat=>x.unpair.2.unpair.2 * boolPrefixBit S x.unpair.1 x.unpair.2.unpair.1) hinit hstep
  have hEq : (fun (x:Nat)=> x.unpair.2.rec 1 (fun i a=>(Nat.pair x.unpair.1 (Nat.pair i a)).unpair.2.unpair.2 *
      boolPrefixBit S (Nat.pair x.unpair.1 (Nat.pair i a)).unpair.1
       (Nat.pair x.unpair.1 (Nat.pair i a)).unpair.2.unpair.1)) =
      (fun x=>boolFoldPrefix S x.unpair.1 x.unpair.2) := by
    funext x
    simp only [Nat.unpair_pair,boolFoldPrefix]
  change Rel O _
  rw [←hEq]
  exact h

/-- Actual single-oracle Turing upper. No halting query, choice of proof,
or semantic proof search is used: the finite grid evaluator and the
explicit denominator-bound prefix are both primitive recursive. -/
theorem nativeBoolean_turing_upper (p q:Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q)
    (S:Set Nat) : nativeBooleanOracle p q S ≤ᵀ setOracle S := by
  let O : OracleFamily := {setOracle S}
  have hPair : Rel O (fun z:Nat=>Nat.pair z (booleanDenBound z)) :=
    rel_pair (rel_prim O Primrec.id) (rel_prim O booleanDenBound_prim)
  have hFold : Rel O (fun z:Nat=>boolFoldPrefix S z (booleanDenBound z)) := by
    have h:=rel_comp (O:=O) (f:=fun x:Nat=>boolFoldPrefix S x.unpair.1 x.unpair.2)
      (g:=fun z:Nat=>Nat.pair z (booleanDenBound z)) (boolFoldPrefix_rel S) hPair
    simpa [Function.comp_def,Nat.unpair_pair] using h
  have hLo : Rel O (pointDecisionBit limitBox) :=
    rel_prim O (pointDecisionBit_prim.comp (Primrec.const limitBox) Primrec.id)
  have hHi : Rel O (pointDecisionBit otherBox) :=
    rel_prim O (pointDecisionBit_prim.comp (Primrec.const otherBox) Primrec.id)
  have hFull' : Rel O (fun z:Nat=>pointDecisionBit limitBox z *
      (pointDecisionBit otherBox z * boolFoldPrefix S z (booleanDenBound z))) :=
    rel_binary (F:=Nat.mul) hLo (rel_binary (F:=Nat.mul) hHi hFold Primrec.nat_mul) Primrec.nat_mul
  have he:(fun z=>pointDecisionBit limitBox z * (pointDecisionBit otherBox z * boolFoldPrefix S z (booleanDenBound z))) =
    (fun z=>bit (z∈nativeBooleanTheorems p q S)) := funext (nativeBoolean_exact_bit p q hpq S)
  change Rel O (fun z=>bit (z∈nativeBooleanTheorems p q S))
  rw [←he]
  exact hFull'

#print axioms boolFoldPrefix_rel
#print axioms nativeBoolean_turing_upper
end
end ATG.GuardedResourcePrograms
