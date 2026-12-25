import GuardedFullEnumeration
import GuardedExpandCode

set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace ATG.GuardedResourcePrograms
open ATG.TwoSorted ATG.TwoSorted.FullFormula
noncomputable section

abbrev IndexCodes := List Nat × Nat
abbrev SubCodes := IndexCodes × IndexCodes
def tailIndex (e : IndexCodes) (i : Nat) := i-e.1.length+e.2
def numCode (e : SubCodes) (i : Nat) : Nat := (e.1.1[i]?).getD (godelTerm (.var (tailIndex e.1 i)))
def strCode (e : SubCodes) (i : Nat) : Nat := (e.2.1[i]?).getD (tailIndex e.2 i)
def numSub (e : SubCodes) : NSub := fun i=>decodeTerm (numCode e i)
def strSub (e : SubCodes) : SSub := strCode e

theorem tailIndex_prim : Primrec₂ tailIndex :=
  Primrec.nat_add.comp (Primrec.nat_sub.comp Primrec.snd (Primrec.list_length.comp (Primrec.fst.comp Primrec.fst))) (Primrec.snd.comp Primrec.fst)
theorem numCode_prim : Primrec₂ numCode :=
  Primrec.option_getD.comp ((Primrec.list_getElem?).comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd)
    ((tag1_prim 0).comp (tailIndex_prim.comp (Primrec.fst.comp Primrec.fst) Primrec.snd))
theorem strCode_prim : Primrec₂ strCode :=
  Primrec.option_getD.comp (Primrec.list_getElem?.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd)
    (tailIndex_prim.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)

def termShiftCode (r : Nat×Nat) (n : Nat) := (termData r n).1
theorem termShiftCode_prim : Primrec₂ termShiftCode :=
  Primrec.fst.comp termData_prim
theorem termShiftCode_decode (r : Nat×Nat) (n : Nat) :
    decodeTerm (termShiftCode r n)=renameTerm (fun i=>i+r.1) (fun i=>i+r.2) (decodeTerm n) :=
  decodeTerm_godel _

def codeLiftN (e : SubCodes) : SubCodes :=
  ((godelTerm (.var 0)::e.1.1.map (termShiftCode (1,0)),e.1.2+1),e.2)
def codeLiftS (e : SubCodes) : SubCodes :=
  ((e.1.1.map (termShiftCode (0,1)),e.1.2),(0::e.2.1.map Nat.succ,e.2.2+1))

theorem codeLiftN_prim : Primrec codeLiftN := by
  exact (((Primrec.list_cons.comp (Primrec.const (godelTerm (.var 0))) (Primrec.list_map (Primrec.fst.comp Primrec.fst)
    ((termShiftCode_prim.comp (Primrec.const (1,0)) Primrec.snd).to₂))).pair
    (Primrec.succ.comp (Primrec.snd.comp Primrec.fst))).pair Primrec.snd)
theorem codeLiftS_prim : Primrec codeLiftS := by
  exact ((Primrec.list_map (Primrec.fst.comp Primrec.fst) ((termShiftCode_prim.comp (Primrec.const (0,1)) Primrec.snd).to₂)).pair
    (Primrec.snd.comp Primrec.fst)).pair
    ((Primrec.list_cons.comp (Primrec.const 0) (Primrec.list_map (Primrec.fst.comp Primrec.snd) (Primrec.succ.comp Primrec.snd).to₂)).pair
      (Primrec.succ.comp (Primrec.snd.comp Primrec.snd)))

theorem codeLiftN_num (e : SubCodes) : numSub (codeLiftN e)=liftNN (numSub e) := by
  funext i
  cases i with
  | zero=>simp [numSub,numCode,codeLiftN,liftNN,decodeTerm_godel]
  | succ i=>
    simp only [numSub,numCode,codeLiftN,liftNN,List.getElem?_cons_succ,List.getElem?_map]
    cases h:e.1.1[i]? <;> simp [h,termShiftCode_decode,decodeTerm_godel,renameTerm,tailIndex]
    all_goals first | rfl | omega

theorem codeLiftN_str (e : SubCodes) : strSub (codeLiftN e)=strSub e := rfl

theorem codeLiftS_num (e : SubCodes) : numSub (codeLiftS e)=liftSN (numSub e) := by
  funext i
  simp only [numSub,numCode,codeLiftS,liftSN,List.getElem?_map]
  cases h:e.1.1[i]? <;> simp [h,termShiftCode_decode,decodeTerm_godel,renameTerm,tailIndex] <;> rfl

theorem codeLiftS_str (e : SubCodes) : strSub (codeLiftS e)=liftSS (strSub e) := by
  funext i
  cases i with
  | zero=>rfl
  | succ i=>
    simp only [strSub,strCode,codeLiftS,liftSS,List.getElem?_cons_succ,List.getElem?_map]
    cases h:e.2.1[i]? <;> simp [h,tailIndex]
    all_goals first | rfl | omega

/-- Finite substitution lists: outside their finite support, number and
string indices have an explicitly supplied affine tail offset. Canonicalize actual number term codes prior
to output. -/
def substTermCode (e : SubCodes) (n : Nat) :=
  godelTerm (subTerm (numSub e) (strSub e) (decodeTerm n))

def substTermStep (e : SubCodes) (l : List Nat) : Nat :=
  let c:=l.length.unpair
  let a:=l.getD c.2.unpair.1 (godelTerm .zero)
  let b:=l.getD c.2.unpair.2 (godelTerm .zero)
  if c.1=0 then termShiftCode (0,0) (numCode e c.2)
  else if c.1=1 then godelTerm .zero
  else if c.1=2 then godelTerm .one
  else if c.1=3 then tag2 3 a b
  else if c.1=4 then tag2 4 a b
  else if c.1=5 then tag1 5 (strCode e c.2)
  else godelTerm .zero

theorem renameTerm_identity (t : NTerm) : renameTerm (fun i=>i+0) (fun i=>i+0) t=t := by
  induction t <;> simp_all [renameTerm]

theorem substTermStep_prim : Primrec₂ substTermStep := by
  let U:=SubCodes×List Nat
  have hl : Primrec (fun x:U=>x.2) := Primrec.snd
  have he : Primrec (fun x:U=>x.1) := Primrec.fst
  have h:=Primrec.unpair.comp (Primrec.list_length.comp hl)
  have ht:=Primrec.fst.comp h
  have hp:=Primrec.snd.comp h
  have hch:=Primrec.unpair.comp hp
  have ha:=(Primrec.list_getD (godelTerm .zero)).comp hl (Primrec.fst.comp hch)
  have hb:=(Primrec.list_getD (godelTerm .zero)).comp hl (Primrec.snd.comp hch)
  exact Primrec.ite (Primrec.eq.comp ht (Primrec.const 0))
    (termShiftCode_prim.comp (Primrec.const (0,0)) (numCode_prim.comp he hp))
    (Primrec.ite (Primrec.eq.comp ht (Primrec.const 1)) (Primrec.const _)
    (Primrec.ite (Primrec.eq.comp ht (Primrec.const 2)) (Primrec.const _)
    (Primrec.ite (Primrec.eq.comp ht (Primrec.const 3)) ((tag2_prim 3).comp ha hb)
    (Primrec.ite (Primrec.eq.comp ht (Primrec.const 4)) ((tag2_prim 4).comp ha hb)
    (Primrec.ite (Primrec.eq.comp ht (Primrec.const 5)) ((tag1_prim 5).comp (strCode_prim.comp he hp))
      (Primrec.const (godelTerm .zero)))))))

theorem substTermStep_exact (e : SubCodes) (n : Nat) :
    substTermStep e ((List.range n).map (substTermCode e))=substTermCode e n := by
  simp only [substTermStep,List.length_map,List.length_range]
  rw [substTermCode,decodeTerm]
  by_cases h0:n.unpair.1=0
  · simp only [h0,if_pos,dif_pos,termShiftCode,termData,subTerm,numSub]
    rw [renameTerm_identity]
  · simp only [h0,if_neg,dif_neg]
    by_cases h1:n.unpair.1=1
    · simp [h1,subTerm]
    · simp only [h1,if_neg,dif_neg]
      by_cases h2:n.unpair.1=2
      · simp [h2,subTerm]
      · simp only [h2,if_neg,dif_neg]
        by_cases h3:n.unpair.1=3
        · simp only [h3,if_pos,dif_pos]
          rw [rangeMap_getD _ _ _ _ (child1_lt (by omega)),rangeMap_getD _ _ _ _ (child2_lt (by omega))]
          rfl
        · simp only [h3,if_neg,dif_neg]
          by_cases h4:n.unpair.1=4
          · simp only [h4,if_pos,dif_pos]
            rw [rangeMap_getD _ _ _ _ (child1_lt (by omega)),rangeMap_getD _ _ _ _ (child2_lt (by omega))]
            rfl
          · simp only [h4,if_neg,dif_neg]
            by_cases h5:n.unpair.1=5 <;> simp [h5,subTerm,strSub,godelTerm]

theorem substTermCode_prim : Primrec₂ substTermCode := by
  apply Primrec.nat_strong_rec substTermCode (g:=fun e l=>some (substTermStep e l))
  · exact Primrec.option_some.comp substTermStep_prim
  · intro e n
    simp [substTermStep_exact]

#print axioms numCode_prim
#print axioms strCode_prim
#print axioms codeLiftN_num
#print axioms codeLiftS_str
#print axioms substTermCode_prim
end
end ATG.GuardedResourcePrograms
