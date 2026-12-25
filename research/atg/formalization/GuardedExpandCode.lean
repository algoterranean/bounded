import GuardedFullEnumeration

set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace ATG.GuardedResourcePrograms
open ATG.TwoSorted ATG.TwoSorted.FullFormula
noncomputable section

def expandCode (n : Nat) : Nat := godelFull (expand (decodeBound n))
def expandFallback : Nat := godelFull .truth

def expandStep (l : List Nat) : Nat :=
  let c:=l.length.unpair
  let a:=l.getD c.2.unpair.1 expandFallback
  let b:=l.getD c.2.unpair.2 expandFallback
  let ch:=l.getD c.2 expandFallback
  let u:=tag1 0 (tag2 4 (godelTerm (.var 0)) (termData (1,0) c.2.unpair.1).1)
  if c.1=0 then godelFull .falsum
  else if c.1=1 then godelFull .truth
  else if c.1<6 then tag1 0 (boundData 0 l.length).1
  else if c.1=6 then tag1 6 ch
  else if c.1=7 then tag2 3 a b
  else if c.1=8 then tag2 4 a b
  else if c.1=9 then tag2 5 a b
  else if c.1=10 then tag1 7 (tag2 5 u b)
  else if c.1=11 then tag1 8 (tag2 3 u b)
  else expandFallback

theorem expandStep_prim : Primrec expandStep := by
  have hl : Primrec (fun l : List Nat=>l.length) := Primrec.list_length
  have hc := Primrec.unpair.comp hl
  have ht:=Primrec.fst.comp hc
  have hp:=Primrec.snd.comp hc
  have hch:=Primrec.unpair.comp hp
  have h1:=Primrec.fst.comp hch
  have ha:=(Primrec.list_getD expandFallback).comp Primrec.id h1
  have hb:=(Primrec.list_getD expandFallback).comp Primrec.id (Primrec.snd.comp hch)
  have hm:=(Primrec.list_getD expandFallback).comp Primrec.id hp
  have hU := (tag1_prim 0).comp ((tag2_prim 4).comp (Primrec.const (godelTerm (.var 0)))
    (Primrec.fst.comp (termData_prim.comp (Primrec.const (1,0)) h1)))
  have hAtom := (tag1_prim 0).comp (Primrec.fst.comp (boundData_prim.comp (Primrec.const 0) hl))
  exact Primrec.ite (Primrec.eq.comp ht (Primrec.const 0)) (Primrec.const _)
    (Primrec.ite (Primrec.eq.comp ht (Primrec.const 1)) (Primrec.const _)
    (Primrec.ite (Primrec.nat_lt.comp ht (Primrec.const 6)) hAtom
    (Primrec.ite (Primrec.eq.comp ht (Primrec.const 6)) ((tag1_prim 6).comp hm)
    (Primrec.ite (Primrec.eq.comp ht (Primrec.const 7)) ((tag2_prim 3).comp ha hb)
    (Primrec.ite (Primrec.eq.comp ht (Primrec.const 8)) ((tag2_prim 4).comp ha hb)
    (Primrec.ite (Primrec.eq.comp ht (Primrec.const 9)) ((tag2_prim 5).comp ha hb)
    (Primrec.ite (Primrec.eq.comp ht (Primrec.const 10)) ((tag1_prim 7).comp ((tag2_prim 5).comp hU hb))
    (Primrec.ite (Primrec.eq.comp ht (Primrec.const 11)) ((tag1_prim 8).comp ((tag2_prim 3).comp hU hb))
      (Primrec.const expandFallback)))))))))

theorem expandStep_exact (n : Nat) : expandStep ((List.range n).map expandCode)=expandCode n := by
  simp only [expandStep,List.length_map,List.length_range]
  rw [expandCode,decodeBound]
  by_cases h0 : n.unpair.1=0
  · simp only [h0,if_pos,dif_pos]
    rfl
  · simp only [h0,if_neg,dif_neg]
    by_cases h1 : n.unpair.1=1
    · simp only [h1,if_pos,dif_pos]
      rfl
    · simp only [h1,if_neg,dif_neg]
      by_cases h2 : n.unpair.1=2
      · have hlt : n.unpair.1<6 := by omega
        simp only [hlt,h2,if_pos,dif_pos]
        simp [boundData,decodeBound,h2,shiftedBound_zero,expand,godelFull]
      · simp only [h2,if_neg,dif_neg]
        by_cases h3 : n.unpair.1=3
        · have hlt : n.unpair.1<6 := by omega
          simp only [hlt,h3,if_pos,dif_pos]
          simp [boundData,decodeBound,h3,shiftedBound_zero,expand,godelFull]
        · simp only [h3,if_neg,dif_neg]
          by_cases h4 : n.unpair.1=4
          · have hlt : n.unpair.1<6 := by omega
            simp only [hlt,h4,if_pos,dif_pos]
            simp [boundData,decodeBound,h4,shiftedBound_zero,expand,godelFull]
          · simp only [h4,if_neg,dif_neg]
            by_cases h5 : n.unpair.1=5
            · have hlt : n.unpair.1<6 := by omega
              simp only [hlt,h5,if_pos,dif_pos]
              simp [boundData,decodeBound,h5,shiftedBound_zero,expand,godelFull]
            · simp only [h5,if_neg,dif_neg]
              have hnlt : ¬ n.unpair.1<6 := by omega
              simp only [hnlt,if_neg]
              by_cases h6 : n.unpair.1=6
              · simp only [h6,if_pos,dif_pos]
                rw [rangeMap_getD _ _ _ _ (payload_lt (by omega))]
                rfl
              · simp only [h6,if_neg,dif_neg]
                by_cases h7 : n.unpair.1=7
                · simp only [h7,if_pos,dif_pos]
                  rw [rangeMap_getD _ _ _ _ (child1_lt (by omega)),rangeMap_getD _ _ _ _ (child2_lt (by omega))]
                  rfl
                · simp only [h7,if_neg,dif_neg]
                  by_cases h8 : n.unpair.1=8
                  · simp only [h8,if_pos,dif_pos]
                    rw [rangeMap_getD _ _ _ _ (child1_lt (by omega)),rangeMap_getD _ _ _ _ (child2_lt (by omega))]
                    rfl
                  · simp only [h8,if_neg,dif_neg]
                    by_cases h9 : n.unpair.1=9
                    · simp only [h9,if_pos,dif_pos]
                      rw [rangeMap_getD _ _ _ _ (child1_lt (by omega)),rangeMap_getD _ _ _ _ (child2_lt (by omega))]
                      rfl
                    · simp only [h9,if_neg,dif_neg]
                      by_cases h10 : n.unpair.1=10
                      · simp only [h10,if_pos,dif_pos]
                        rw [rangeMap_getD _ _ _ _ (child2_lt (by omega))]
                        simp [expandCode,termData,expand,godelFull,godelBound,tag1,tag2,id] <;> rfl
                      · simp only [h10,if_neg,dif_neg]
                        by_cases h11 : n.unpair.1=11
                        · simp only [h11,if_pos,dif_pos]
                          rw [rangeMap_getD _ _ _ _ (child2_lt (by omega))]
                          simp [expandCode,termData,expand,godelFull,godelBound,tag1,tag2,id] <;> rfl
                        · simp only [h11,if_neg,dif_neg]
                          rfl

theorem expandCode_prim : Primrec expandCode := by
  let f : Unit→Nat→Nat := fun _ n=>expandCode n
  have h : Primrec₂ f := by
    apply Primrec.nat_strong_rec f (g:=fun _ l=>some (expandStep l))
    · exact Primrec.option_some.comp (expandStep_prim.comp Primrec.snd)
    · intro u n
      simp [f,expandStep_exact]
  exact h.comp (Primrec.const ()) Primrec.id

theorem expandCode_exact (p : Formula) : expandCode (godelBound p)=godelFull (expand p) := by
  simp [expandCode,decodeBound_godel]

#print axioms expandCode_prim
#print axioms expandCode_exact
end
end ATG.GuardedResourcePrograms
