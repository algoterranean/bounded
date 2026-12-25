import PaperIIICantorBooleanDecision
import PaperIIICantorRelativeRec
import PaperIIICantorOracleUpper

namespace ATG.GuardedResourcePrograms
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.GuardedDualPrograms ATGPaperIIIActualMixedCut
open scoped Computability
noncomputable section
set_option maxHeartbeats 500000
set_option linter.unusedSimpArgs false

/-- Native propositional query set with an explicit total Gödel coding
for the finite Boolean syntax. Exact coding surjects onto every expression. -/
def nativeBooleanTheorems (p q:Nat) (S:Set Nat) : Set Nat :=
  {n | cantorFiberTheory p q S ((decodeBoolean n).formula p q)}

def nativeBooleanOracle (p q:Nat) (S:Set Nat) : Nat→.Nat :=
  setOracle (nativeBooleanTheorems p q S)

def booleanDenBound (n:Nat) : Nat :=
  ((booleanData limitBox n).1.map Prod.snd).sum

theorem fractionSum_prim : Primrec (fun L:List FractionCode=>(L.map Prod.snd).sum) := by
  have hs : Primrec₂ (fun (_ : List FractionCode) (x : FractionCode×Nat)=>x.1.2+x.2) :=
    (Primrec.nat_add.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd))
  have h : Primrec (fun L:List FractionCode=>L.foldr (fun x acc=>x.2+acc) 0) :=
    Primrec.list_foldr (Primrec.id : Primrec (id : List FractionCode→List FractionCode)) (Primrec.const (0:Nat)) hs
  apply h.of_eq
  intro L
  induction L with
  | nil=>rfl
  | cons a L ih=>simp_all

theorem booleanDenBound_prim : Primrec booleanDenBound :=
  fractionSum_prim.comp (Primrec.fst.comp (booleanData_prim.comp (Primrec.const limitBox) Primrec.id))

theorem booleanDenBound_exact (n:Nat) : booleanDenBound n=probeDenBound (decodeBoolean n).support := by
  simp [booleanDenBound,booleanData,probeDenBound,List.map_map,fracOf,Function.comp_def]

def pointDecisionBit (r:BoxCode) (n:Nat) : Nat :=
  if booleanGridTest r n then 1 else 0

theorem pointDecisionBit_prim : Primrec₂ pointDecisionBit := by
  have h : Primrec (fun b:Bool=>if b then (1:Nat) else 0) :=
    Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const true)) (Primrec.const 1) (Primrec.const 0)
  exact h.comp booleanGridTest_prim

theorem pointDecisionBit_exact (p q:Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q)
    (r:BoxCode) (hr:validBox r) (n:Nat) :
    pointDecisionBit r n=bit (mixedPointTheory p q (rationalPoint r) ((decodeBoolean n).formula p q)) := by
  classical
  by_cases h:booleanGridTest r n=true
  · have he:=(booleanGridTest_exact p q hpq r hr n).mp h
    simp [pointDecisionBit,h,bit,he]
  · have he:¬mixedPointTheory p q (rationalPoint r) ((decodeBoolean n).formula p q) :=
      fun he=>h ((booleanGridTest_exact p q hpq r hr n).mpr he)
    simp [pointDecisionBit,h,bit,he]

#print axioms fractionSum_prim
#print axioms booleanDenBound_prim
#print axioms booleanDenBound_exact
#print axioms pointDecisionBit_prim
#print axioms pointDecisionBit_exact
end
end ATG.GuardedResourcePrograms
