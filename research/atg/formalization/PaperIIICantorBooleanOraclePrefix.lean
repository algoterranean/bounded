import PaperIIICantorBooleanOracleSemantic

namespace ATG.GuardedResourcePrograms
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.GuardedDualPrograms ATGPaperIIIActualMixedCut
open scoped Computability
noncomputable section
set_option maxHeartbeats 500000
set_option linter.unusedSimpArgs false

theorem boolRel_selection (S:Set Nat) : Rel {setOracle S} (fun n=>bit (n∈S)) := by
  apply rel_oracle
  change setOracle S∈({setOracle S}:OracleFamily)
  simp

theorem boolPrefix_rel (S:Set Nat) :
    Rel {setOracle S} (fun x=>boolPrefixBit S x.unpair.1 x.unpair.2) := by
  let O : OracleFamily := {setOracle S}
  have hconst : Rel O (fun _ : Nat=>1) := rel_prim O (Primrec.const 1)
  have hsnd : Primrec (fun x:Nat=>x.unpair.2) := Primrec.snd.comp Primrec.unpair
  have hfst : Primrec (fun x:Nat=>x.unpair.1) := Primrec.fst.comp Primrec.unpair
  have hsel : Rel O (fun x:Nat=>bit (x.unpair.2∈S)) :=
    rel_comp (boolRel_selection S) (rel_prim O hsnd)
  have hpoint : Primrec (fun x:Nat=>pointDecisionBit (indexBox x.unpair.2) x.unpair.1) :=
    pointDecisionBit_prim.comp (indexBox_prim.comp hsnd) hfst
  have hp : Rel O (fun x:Nat=>pointDecisionBit (indexBox x.unpair.2) x.unpair.1) :=
    rel_prim O hpoint
  have hsub : Rel O (fun x:Nat=>1-pointDecisionBit (indexBox x.unpair.2) x.unpair.1) :=
    rel_binary hconst hp Primrec.nat_sub
  have hmul : Rel O (fun x:Nat=>bit (x.unpair.2∈S)*(1-pointDecisionBit (indexBox x.unpair.2) x.unpair.1)) :=
    rel_binary hsel hsub Primrec.nat_mul
  change Rel O (fun x:Nat=>1-bit (x.unpair.2∈S)*(1-pointDecisionBit (indexBox x.unpair.2) x.unpair.1))
  exact rel_binary (F:=Nat.sub) hconst hmul Primrec.nat_sub

#print axioms boolRel_selection
#print axioms boolPrefix_rel
end
end ATG.GuardedResourcePrograms
