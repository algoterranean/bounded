import GuardedPrimeOnlyPresentation

namespace ATG.GuardedResourcePrograms
open ATG.TwoSorted ATG.TwoSorted.FullFormula
noncomputable section

abbrev SyntaxData := Nat × Nat

theorem payload_lt {n : Nat} (h : 0<n.unpair.1) : n.unpair.2<n := by
  have hh:=Nat.unpair_add_le n
  omega
theorem child1_lt {n : Nat} (h : 0<n.unpair.1) : n.unpair.2.unpair.1<n :=
  (Nat.unpair_left_le _).trans_lt (payload_lt h)
theorem child2_lt {n : Nat} (h : 0<n.unpair.1) : n.unpair.2.unpair.2<n :=
  (Nat.unpair_right_le _).trans_lt (payload_lt h)

/-- Total syntactic decoder. Unused tags have a genuine zero-term fallback;
    each actual Gödel term round-trips. -/
def decodeTerm (n : Nat) : NTerm :=
  if h0 : n.unpair.1=0 then .var n.unpair.2
  else if h1 : n.unpair.1=1 then .zero
  else if h2 : n.unpair.1=2 then .one
  else if h3 : n.unpair.1=3 then .add (decodeTerm n.unpair.2.unpair.1) (decodeTerm n.unpair.2.unpair.2)
  else if h4 : n.unpair.1=4 then .mul (decodeTerm n.unpair.2.unpair.1) (decodeTerm n.unpair.2.unpair.2)
  else if h5 : n.unpair.1=5 then .length n.unpair.2
  else .zero
termination_by n
decreasing_by all_goals first | apply child1_lt; omega | apply child2_lt; omega

theorem decodeTerm_godel (t : NTerm) : decodeTerm (godelTerm t)=t := by
  induction t <;>
    rw [decodeTerm] <;> simp_all [godelTerm,tag0,tag1,tag2,Nat.unpair_pair]

def termData (r : Nat×Nat) (n : Nat) : SyntaxData :=
  let t:=renameTerm (fun i=>i+r.1) (fun i=>i+r.2) (decodeTerm n)
  (godelTerm t,termScopeBound t)

def dataVar (j k : Nat) : SyntaxData := (tag1 j k,k+1)
def dataConst (j : Nat) : SyntaxData := (tag0 j,0)
def dataJoin (j : Nat) (a b : SyntaxData) : SyntaxData :=
  (tag2 j a.1 b.1,max a.2 b.2)

theorem dataVar_prim (j : Nat) : Primrec (dataVar j) :=
  (tag1_prim j).pair Primrec.succ
theorem dataJoin_prim (j : Nat) : Primrec₂ (dataJoin j) := by
  exact ((tag2_prim j).comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)).pair
    (Primrec.nat_max.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))

def termFallback : SyntaxData := dataConst 1

def termStep (r : Nat×Nat) (l : List SyntaxData) : SyntaxData :=
  let c:=l.length.unpair
  let a:=l.getD c.2.unpair.1 termFallback
  let b:=l.getD c.2.unpair.2 termFallback
  if c.1=0 then dataVar 0 (c.2+r.1)
  else if c.1=1 then dataConst 1
  else if c.1=2 then dataConst 2
  else if c.1=3 then dataJoin 3 a b
  else if c.1=4 then dataJoin 4 a b
  else if c.1=5 then dataVar 5 (c.2+r.2)
  else termFallback

theorem termStep_prim : Primrec₂ termStep := by
  let U := (Nat×Nat)×List SyntaxData
  have hl : Primrec (fun z : U=>z.2) := Primrec.snd
  have hc : Primrec (fun z : U=>z.2.length.unpair) := Primrec.unpair.comp (Primrec.list_length.comp hl)
  have ht := Primrec.fst.comp hc
  have hp := Primrec.snd.comp hc
  have hch := Primrec.unpair.comp hp
  have ha := (Primrec.list_getD termFallback).comp hl (Primrec.fst.comp hch)
  have hb := (Primrec.list_getD termFallback).comp hl (Primrec.snd.comp hch)
  have hn := Primrec.fst.comp (Primrec.fst : Primrec (@Prod.fst (Nat×Nat) (List SyntaxData)))
  have hs := Primrec.snd.comp (Primrec.fst : Primrec (@Prod.fst (Nat×Nat) (List SyntaxData)))
  exact Primrec.ite (Primrec.eq.comp ht (Primrec.const 0)) ((dataVar_prim 0).comp (Primrec.nat_add.comp hp hn))
    (Primrec.ite (Primrec.eq.comp ht (Primrec.const 1)) (Primrec.const _)
      (Primrec.ite (Primrec.eq.comp ht (Primrec.const 2)) (Primrec.const _)
        (Primrec.ite (Primrec.eq.comp ht (Primrec.const 3)) ((dataJoin_prim 3).comp ha hb)
          (Primrec.ite (Primrec.eq.comp ht (Primrec.const 4)) ((dataJoin_prim 4).comp ha hb)
            (Primrec.ite (Primrec.eq.comp ht (Primrec.const 5)) ((dataVar_prim 5).comp (Primrec.nat_add.comp hp hs))
              (Primrec.const termFallback))))))

theorem rangeMap_getD {α : Type} (f : Nat→α) (n j : Nat) (d : α) (h : j<n) :
    ((List.range n).map f).getD j d=f j := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h]
  rfl

theorem termStep_exact (r : Nat×Nat) (n : Nat) :
    termStep r ((List.range n).map (termData r)) = termData r n := by
  simp only [termStep,List.length_map,List.length_range]
  rw [termData, decodeTerm]
  split
  · simp_all [dataVar,renameTerm,godelTerm,termScopeBound]
  · split
    · simp_all [dataConst,renameTerm,godelTerm,termScopeBound]
    · split
      · simp_all [dataConst,renameTerm,godelTerm,termScopeBound]
      · split
        · rename_i h
          rw [rangeMap_getD _ _ _ _ (child1_lt (by omega)),rangeMap_getD _ _ _ _ (child2_lt (by omega))]
          simp [dataJoin,termData,renameTerm,godelTerm,termScopeBound]
        · split
          · rename_i h
            rw [rangeMap_getD _ _ _ _ (child1_lt (by omega)),rangeMap_getD _ _ _ _ (child2_lt (by omega))]
            simp [dataJoin,termData,renameTerm,godelTerm,termScopeBound]
          · split <;> simp_all [dataVar,dataConst,termFallback,renameTerm,godelTerm,termScopeBound]

theorem termData_prim : Primrec₂ termData := by
  apply Primrec.nat_strong_rec termData (g:=fun r l=>some (termStep r l))
  · exact Primrec.option_some.comp termStep_prim
  · intro r n
    simp [termStep_exact]

#print axioms decodeTerm_godel
#print axioms termStep_exact
#print axioms termData_prim
end
end ATG.GuardedResourcePrograms
