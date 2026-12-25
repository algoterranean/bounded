import GuardedNumericProofRowsExact
import GuardedProofEnumerationBridge

set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
namespace ATG.GuardedResourcePrograms
open ATG.TwoSorted ATG.TwoSorted.FullFormula
noncomputable section

abbrev RowsAccum := Bool×List CodeJudgment

theorem containsJ_prim : Primrec₂ (fun (xs : List CodeJudgment) (a : CodeJudgment)=>xs.contains a) := by
  have h := (Primrec.eq : PrimrecRel (fun (a b : CodeJudgment)=>a=b)).exists_mem_list
  exact h.decide.of_eq (fun x=>by simp [List.contains_eq_mem])

def neededRows (xs ys : List CodeJudgment) : Bool := xs.all (fun x=>ys.contains x)
theorem neededRows_prim : Primrec₂ neededRows := by
  have h : PrimrecRel (fun (x:CodeJudgment) (ys:List CodeJudgment)=>ys.contains x=true) :=
    Primrec.eq.comp (containsJ_prim.comp Primrec.snd Primrec.fst) (Primrec.const true)
  exact h.forall_mem_list.decide.of_eq (fun x=>by
    intro y
    apply Bool.eq_iff_iff.mpr
    simp [neededRows,List.all_eq_true])

theorem boolAnd_prim : Primrec₂ (fun a b : Bool=>a&&b) := by
  have h : PrimrecPred (fun x : Bool×Bool=>x.1=true ∧ x.2=true) :=
    (Primrec.eq.comp Primrec.fst (Primrec.const true)).and (Primrec.eq.comp Primrec.snd (Primrec.const true))
  exact h.decide.of_eq (fun x=>by cases x with | mk a b=>cases a <;> cases b <;> rfl)

def numericFoldStep (A : List Nat) (r : List Nat × RowsAccum) : RowsAccum :=
  let u:=rowNumeric A r.1
  (u.1 && neededRows u.2.1 r.2.2 && r.2.1,u.2.2::r.2.2)
theorem numericFoldStep_prim : Primrec₂ numericFoldStep := by
  let U:=List Nat×(List Nat×RowsAccum)
  have hA : Primrec (fun x:U=>x.1) := Primrec.fst
  have hR : Primrec (fun x:U=>x.2.1) := Primrec.fst.comp Primrec.snd
  have hP : Primrec (fun x:U=>x.2.2) := Primrec.snd.comp Primrec.snd
  have hU := rowNumeric_prim.comp hA hR
  have hc:=Primrec.fst.comp hU
  have hp:=Primrec.fst.comp (Primrec.snd.comp hU)
  have hn:=Primrec.snd.comp (Primrec.snd.comp hU)
  have hs:=Primrec.snd.comp hP
  have ht:=Primrec.fst.comp hP
  exact (boolAnd_prim.comp (boolAnd_prim.comp hc (neededRows_prim.comp hp hs)) ht).pair
    (Primrec.list_cons.comp hn hs)

def numericFold (A : List Nat) (rs : List (List Nat)) : RowsAccum :=
  rs.foldr (fun r acc=>numericFoldStep A (r,acc)) (true,[])
theorem numericFold_prim : Primrec₂ numericFold :=
  Primrec.list_foldr Primrec.snd (Primrec.const (true,[]))
    ((numericFoldStep_prim.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂)

theorem numericFold_exact (A : List Nat) (rs : List (List Nat)) :
    numericFold A rs=(rowsCheck A (rs.map decodeRule),
      (rs.map decodeRule).map (judgmentCode ∘ ProofRule.conclusion)) := by
  induction rs with
  | nil=>rfl
  | cons r rs ih=>
    simp only [numericFold,List.foldr_cons] at ih ⊢
    rw [ih]
    simp [numericFoldStep,rowNumeric_exact,neededRows,rowsCheck]

def numericProofCheck (x : List Nat × List (List Nat) × Nat) : Bool :=
  let c:=numericFold x.1 x.2.1
  c.1 && c.2.contains (contextCode [],x.2.2)

theorem numericProofCheck_prim : Primrec numericProofCheck := by
  let U:=List Nat×List (List Nat)×Nat
  have h1 : Primrec (fun x:U=>x.1) := Primrec.fst
  have h2 : Primrec (fun x:U=>x.2.1) := Primrec.fst.comp Primrec.snd
  have h3 : Primrec (fun x:U=>x.2.2) := Primrec.snd.comp Primrec.snd
  have hF:=numericFold_prim.comp h1 h2
  exact boolAnd_prim.comp (Primrec.fst.comp hF)
    (containsJ_prim.comp (Primrec.snd.comp hF) ((Primrec.const (contextCode [])).pair h3))

theorem numericProofCheck_exact (x : List Nat × List (List Nat) × Nat) :
    numericProofCheck x=codedProofCheck x.1 x.2.1 x.2.2 := by
  simp [numericProofCheck,numericFold_exact,codedProofCheck]

/-- Full explicit effective proof enumeration for the exact original custom
two-sorted calculus. All numeric row rules, both binder substitutions,
bounded expansion, exact closed scope, finite axiom stages and actual
partial recursive code output have been verified. -/
theorem actual_syntactic_enum :
    ∀ T : Theory,GodelEnumerable T→GodelEnumerable (syntacticClosed T) :=
  actual_enum_of_numeric_checker (numericProofCheck_prim.of_eq numericProofCheck_exact)

#print axioms neededRows_prim
#print axioms numericFold_prim
#print axioms numericFold_exact
#print axioms actual_syntactic_enum
end
end ATG.GuardedResourcePrograms
