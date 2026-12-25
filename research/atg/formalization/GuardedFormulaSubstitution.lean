import GuardedSubstitutionEnvironment

set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace ATG.GuardedResourcePrograms
open ATG.TwoSorted ATG.TwoSorted.FullFormula
noncomputable section

abbrev SubInput := SubCodes×Nat

def subPayload (x : SubInput) : Nat := x.2.unpair.2
def subTag (x : SubInput) : Nat := x.2.unpair.1
def subChild1 (x : SubInput) : Nat := (subPayload x).unpair.1
def subChild2 (x : SubInput) : Nat := (subPayload x).unpair.2

theorem subPayload_prim : Primrec subPayload := Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)
theorem subTag_prim : Primrec subTag := Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)
theorem subChild1_prim : Primrec subChild1 := Primrec.fst.comp (Primrec.unpair.comp subPayload_prim)
theorem subChild2_prim : Primrec subChild2 := Primrec.snd.comp (Primrec.unpair.comp subPayload_prim)

/-- Numeric substitution computes actual decoded formula codes.  Bound
children may have a freshly lifted environment: recursion descends the
literal syntax code, not the size of that environment. -/
def substBoundCode (x : SubInput) : Nat :=
  godelBound (subBound (numSub x.1) (strSub x.1) (decodeBound x.2))

def boundSubChildren (x : SubInput) : List SubInput :=
  if subTag x=6 then [(x.1,subPayload x)]
  else if 7≤subTag x ∧ subTag x≤9 then [(x.1,subChild1 x),(x.1,subChild2 x)]
  else if subTag x=10 ∨ subTag x=11 then [(codeLiftN x.1,subChild2 x)]
  else []

theorem boundSubChildren_prim : Primrec boundSubChildren := by
  have hT:=subTag_prim
  have hA:=Primrec.fst.pair subChild1_prim
  have hB:=Primrec.fst.pair subChild2_prim
  have hU:=Primrec.fst.pair subPayload_prim
  have hL:=(codeLiftN_prim.comp Primrec.fst).pair subChild2_prim
  have h0 : Primrec (fun _ : SubInput=>([] : List SubInput)):=Primrec.const []
  exact Primrec.ite (Primrec.eq.comp hT (Primrec.const 6)) (Primrec.list_cons.comp hU h0)
    (Primrec.ite ((Primrec.nat_le.comp (Primrec.const 7) hT).and (Primrec.nat_le.comp hT (Primrec.const 9)))
       (Primrec.list_cons.comp hA (Primrec.list_cons.comp hB h0))
       (Primrec.ite ((Primrec.eq.comp hT (Primrec.const 10)).or (Primrec.eq.comp hT (Primrec.const 11)))
          (Primrec.list_cons.comp hL h0) h0))

theorem boundSubChildren_lt (x y : SubInput) (hy : y∈boundSubChildren x) : y.2<x.2 := by
  unfold boundSubChildren at hy
  split at hy
  · rename_i h
    simp only [List.mem_singleton] at hy
    subst y
    exact payload_lt (by dsimp [subTag] at h;omega)
  · split at hy
    · rename_i h
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
      rcases hy with rfl|rfl
      · exact child1_lt (by dsimp [subTag] at h;omega)
      · exact child2_lt (by dsimp [subTag] at h;omega)
    · split at hy
      · rename_i h
        simp only [List.mem_singleton] at hy
        subst y
        exact child2_lt (by dsimp [subTag] at h;omega)
      · simp at hy

def boundSubStep (z : SubInput×List Nat) : Option Nat :=
  let x:=z.1
  let k:=subTag x
  let a:=z.2.getD 0 0
  let b:=z.2.getD 1 0
  let u:=substTermCode x.1 (subChild1 x)
  let v:=substTermCode x.1 (subChild2 x)
  let i:=strCode x.1 (subChild1 x)
  let j:=strCode x.1 (subChild2 x)
  some (if k=0 then tag0 0
  else if k=1 then tag0 1
  else if k=2 then tag2 2 u v
  else if k=3 then tag2 3 i j
  else if k=4 then tag2 4 u v
  else if k=5 then tag2 5 u j
  else if k=6 then tag1 6 a
  else if k=7 then tag2 7 a b
  else if k=8 then tag2 8 a b
  else if k=9 then tag2 9 a b
  else if k=10 then tag2 10 u a
  else if k=11 then tag2 11 u a
  else tag0 1)

theorem boundSubStep_prim : Primrec boundSubStep := by
  let U:=SubInput×List Nat
  have hX : Primrec (fun z : U=>z.1) := Primrec.fst
  have hL : Primrec (fun z : U=>z.2) := Primrec.snd
  have hE:=Primrec.fst.comp hX
  have hk:=subTag_prim.comp hX
  have h1:=subChild1_prim.comp hX
  have h2:=subChild2_prim.comp hX
  have ha:=(Primrec.list_getD 0).comp hL (Primrec.const 0)
  have hb:=(Primrec.list_getD 0).comp hL (Primrec.const 1)
  have hu:=substTermCode_prim.comp hE h1
  have hv:=substTermCode_prim.comp hE h2
  have hi:=strCode_prim.comp hE h1
  have hj:=strCode_prim.comp hE h2
  apply Primrec.option_some.comp
  exact (Primrec.ite (Primrec.eq.comp hk (Primrec.const 0)) (Primrec.const (tag0 0)) (Primrec.ite (Primrec.eq.comp hk (Primrec.const 1)) (Primrec.const (tag0 1)) (Primrec.ite (Primrec.eq.comp hk (Primrec.const 2)) ((tag2_prim 2).comp hu hv) (Primrec.ite (Primrec.eq.comp hk (Primrec.const 3)) ((tag2_prim 3).comp hi hj) (Primrec.ite (Primrec.eq.comp hk (Primrec.const 4)) ((tag2_prim 4).comp hu hv) (Primrec.ite (Primrec.eq.comp hk (Primrec.const 5)) ((tag2_prim 5).comp hu hj) (Primrec.ite (Primrec.eq.comp hk (Primrec.const 6)) ((tag1_prim 6).comp ha) (Primrec.ite (Primrec.eq.comp hk (Primrec.const 7)) ((tag2_prim 7).comp ha hb) (Primrec.ite (Primrec.eq.comp hk (Primrec.const 8)) ((tag2_prim 8).comp ha hb) (Primrec.ite (Primrec.eq.comp hk (Primrec.const 9)) ((tag2_prim 9).comp ha hb) (Primrec.ite (Primrec.eq.comp hk (Primrec.const 10)) ((tag2_prim 10).comp hu ha) (Primrec.ite (Primrec.eq.comp hk (Primrec.const 11)) ((tag2_prim 11).comp hu ha) (Primrec.const (tag0 1))))))))))))))

theorem boundSubStep_exact (x : SubInput) :
    boundSubStep (x,(boundSubChildren x).map substBoundCode)=some (substBoundCode x) := by
  rw [substBoundCode,decodeBound]
  unfold boundSubStep boundSubChildren
  by_cases h0:x.2.unpair.1=0
  · simp [subTag,subPayload,subChild1,subChild2,h0,substBoundCode,substTermCode,subBound,godelBound,strSub,codeLiftN_num,codeLiftN_str]
  · simp only [subTag,h0,if_neg,dif_neg]
    by_cases h1:x.2.unpair.1=1
    · simp [subTag,subPayload,subChild1,subChild2,h1,substBoundCode,substTermCode,subBound,godelBound,strSub,codeLiftN_num,codeLiftN_str]
    · simp only [subTag,h1,if_neg,dif_neg]
      by_cases h2:x.2.unpair.1=2
      · simp [subTag,subPayload,subChild1,subChild2,h2,substBoundCode,substTermCode,subBound,godelBound,strSub,codeLiftN_num,codeLiftN_str]
      · simp only [subTag,h2,if_neg,dif_neg]
        by_cases h3:x.2.unpair.1=3
        · simp [subTag,subPayload,subChild1,subChild2,h3,substBoundCode,substTermCode,subBound,godelBound,strSub,codeLiftN_num,codeLiftN_str]
        · simp only [subTag,h3,if_neg,dif_neg]
          by_cases h4:x.2.unpair.1=4
          · simp [subTag,subPayload,subChild1,subChild2,h4,substBoundCode,substTermCode,subBound,godelBound,strSub,codeLiftN_num,codeLiftN_str]
          · simp only [subTag,h4,if_neg,dif_neg]
            by_cases h5:x.2.unpair.1=5
            · simp [subTag,subPayload,subChild1,subChild2,h5,substBoundCode,substTermCode,subBound,godelBound,strSub,codeLiftN_num,codeLiftN_str]
            · simp only [subTag,h5,if_neg,dif_neg]
              by_cases h6:x.2.unpair.1=6
              · simp [subTag,subPayload,subChild1,subChild2,h6,substBoundCode,substTermCode,subBound,godelBound,strSub,codeLiftN_num,codeLiftN_str]
              · simp only [subTag,h6,if_neg,dif_neg]
                by_cases h7:x.2.unpair.1=7
                · simp [subTag,subPayload,subChild1,subChild2,h7,substBoundCode,substTermCode,subBound,godelBound,strSub,codeLiftN_num,codeLiftN_str]
                · simp only [subTag,h7,if_neg,dif_neg]
                  by_cases h8:x.2.unpair.1=8
                  · simp [subTag,subPayload,subChild1,subChild2,h8,substBoundCode,substTermCode,subBound,godelBound,strSub,codeLiftN_num,codeLiftN_str]
                  · simp only [subTag,h8,if_neg,dif_neg]
                    by_cases h9:x.2.unpair.1=9
                    · simp [subTag,subPayload,subChild1,subChild2,h9,substBoundCode,substTermCode,subBound,godelBound,strSub,codeLiftN_num,codeLiftN_str]
                    · simp only [subTag,h9,if_neg,dif_neg]
                      by_cases h10:x.2.unpair.1=10
                      · simp [subTag,subPayload,subChild1,subChild2,h10,substBoundCode,substTermCode,subBound,godelBound,strSub,codeLiftN_num,codeLiftN_str] <;> rfl
                      · simp only [subTag,h10,if_neg,dif_neg]
                        by_cases h11:x.2.unpair.1=11
                        · simp [subTag,subPayload,subChild1,subChild2,h11,substBoundCode,substTermCode,subBound,godelBound,strSub,codeLiftN_num,codeLiftN_str] <;> rfl
                        · simp only [subTag,h11,if_neg,dif_neg]
                          have hn : ¬ (7≤x.2.unpair.1 ∧ x.2.unpair.1≤9) := by omega
                          simp [hn,subTag,subBound,godelBound]

theorem substBoundCode_prim : Primrec substBoundCode := by
  let f : Unit→SubInput→Nat := fun _ x=>substBoundCode x
  have h : Primrec₂ f := by
    apply Primrec.nat_omega_rec f (m:=fun _ x=>x.2) (l:=fun _ x=>boundSubChildren x)
      (g:=fun _ x=>boundSubStep x)
    · exact (Primrec.snd.comp Primrec.snd).to₂
    · exact (boundSubChildren_prim.comp Primrec.snd).to₂
    · exact (boundSubStep_prim.comp Primrec.snd).to₂
    · intro u x y hy;exact boundSubChildren_lt x y hy
    · intro u x;exact boundSubStep_exact x
  exact h.comp (Primrec.const ()) Primrec.id

def substFullCode (x : SubInput) : Nat :=
  godelFull (subst (numSub x.1) (strSub x.1) (decodeFull x.2))

def fullSubChildren (x : SubInput) : List SubInput :=
  if 3≤subTag x ∧ subTag x≤5 then [(x.1,subChild1 x),(x.1,subChild2 x)]
  else if subTag x=6 then [(x.1,subPayload x)]
  else if subTag x=7 ∨ subTag x=8 then [(codeLiftN x.1,subPayload x)]
  else if subTag x=9 ∨ subTag x=10 then [(codeLiftS x.1,subPayload x)]
  else []

theorem fullSubChildren_prim : Primrec fullSubChildren := by
  have hT:=subTag_prim
  have hA:=Primrec.fst.pair subChild1_prim
  have hB:=Primrec.fst.pair subChild2_prim
  have hU:=Primrec.fst.pair subPayload_prim
  have hN:=(codeLiftN_prim.comp Primrec.fst).pair subPayload_prim
  have hS:=(codeLiftS_prim.comp Primrec.fst).pair subPayload_prim
  have h0 : Primrec (fun _ : SubInput=>([] : List SubInput)):=Primrec.const []
  exact Primrec.ite ((Primrec.nat_le.comp (Primrec.const 3) hT).and (Primrec.nat_le.comp hT (Primrec.const 5)))
    (Primrec.list_cons.comp hA (Primrec.list_cons.comp hB h0))
    (Primrec.ite (Primrec.eq.comp hT (Primrec.const 6)) (Primrec.list_cons.comp hU h0)
    (Primrec.ite ((Primrec.eq.comp hT (Primrec.const 7)).or (Primrec.eq.comp hT (Primrec.const 8)))
      (Primrec.list_cons.comp hN h0)
    (Primrec.ite ((Primrec.eq.comp hT (Primrec.const 9)).or (Primrec.eq.comp hT (Primrec.const 10)))
      (Primrec.list_cons.comp hS h0) h0)))

theorem fullSubChildren_lt (x y : SubInput) (hy : y∈fullSubChildren x) : y.2<x.2 := by
  unfold fullSubChildren at hy
  split at hy
  · rename_i h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl
    · exact child1_lt (by dsimp [subTag] at h;omega)
    · exact child2_lt (by dsimp [subTag] at h;omega)
  · split at hy
    · rename_i h
      simp only [List.mem_singleton] at hy
      subst y; exact payload_lt (by dsimp [subTag] at h;omega)
    · split at hy
      · rename_i h
        simp only [List.mem_singleton] at hy
        subst y;exact payload_lt (by dsimp [subTag] at h;omega)
      · split at hy
        · rename_i h
          simp only [List.mem_singleton] at hy
          subst y;exact payload_lt (by dsimp [subTag] at h;omega)
        · simp at hy

def fullSubStep (z : SubInput×List Nat) : Option Nat :=
  let x:=z.1
  let k:=subTag x
  let a:=z.2.getD 0 0
  let b:=z.2.getD 1 0
  some (if k=0 then tag1 0 (substBoundCode (x.1,subPayload x))
  else if k=1 then tag0 1
  else if k=2 then tag0 2
  else if k=3 then tag2 3 a b
  else if k=4 then tag2 4 a b
  else if k=5 then tag2 5 a b
  else if k=6 then tag1 6 a
  else if k=7 then tag1 7 a
  else if k=8 then tag1 8 a
  else if k=9 then tag1 9 a
  else if k=10 then tag1 10 a
  else tag0 2)

theorem fullSubStep_prim : Primrec fullSubStep := by
  let U:=SubInput×List Nat
  have hX : Primrec (fun z : U=>z.1) := Primrec.fst
  have hL : Primrec (fun z : U=>z.2) := Primrec.snd
  have hE:=Primrec.fst.comp hX
  have hk:=subTag_prim.comp hX
  have hp:=subPayload_prim.comp hX
  have ha:=(Primrec.list_getD 0).comp hL (Primrec.const 0)
  have hb:=(Primrec.list_getD 0).comp hL (Primrec.const 1)
  have hu:=substBoundCode_prim.comp (hE.pair hp)
  apply Primrec.option_some.comp
  exact (Primrec.ite (Primrec.eq.comp hk (Primrec.const 0)) ((tag1_prim 0).comp hu) (Primrec.ite (Primrec.eq.comp hk (Primrec.const 1)) (Primrec.const (tag0 1)) (Primrec.ite (Primrec.eq.comp hk (Primrec.const 2)) (Primrec.const (tag0 2)) (Primrec.ite (Primrec.eq.comp hk (Primrec.const 3)) ((tag2_prim 3).comp ha hb) (Primrec.ite (Primrec.eq.comp hk (Primrec.const 4)) ((tag2_prim 4).comp ha hb) (Primrec.ite (Primrec.eq.comp hk (Primrec.const 5)) ((tag2_prim 5).comp ha hb) (Primrec.ite (Primrec.eq.comp hk (Primrec.const 6)) ((tag1_prim 6).comp ha) (Primrec.ite (Primrec.eq.comp hk (Primrec.const 7)) ((tag1_prim 7).comp ha) (Primrec.ite (Primrec.eq.comp hk (Primrec.const 8)) ((tag1_prim 8).comp ha) (Primrec.ite (Primrec.eq.comp hk (Primrec.const 9)) ((tag1_prim 9).comp ha) (Primrec.ite (Primrec.eq.comp hk (Primrec.const 10)) ((tag1_prim 10).comp ha) (Primrec.const (tag0 2)))))))))))))

theorem fullSubStep_exact (x : SubInput) :
    fullSubStep (x,(fullSubChildren x).map substFullCode)=some (substFullCode x) := by
  rw [substFullCode,decodeFull]
  unfold fullSubStep fullSubChildren
  by_cases h0:x.2.unpair.1=0
  · simp [subTag,subPayload,subChild1,subChild2,h0,substFullCode,substBoundCode,subst,godelFull,codeLiftN_num,codeLiftN_str,codeLiftS_num,codeLiftS_str]
  · simp only [subTag,h0,if_neg,dif_neg]
    by_cases h1:x.2.unpair.1=1
    · simp [subTag,subPayload,subChild1,subChild2,h1,substFullCode,substBoundCode,subst,godelFull,codeLiftN_num,codeLiftN_str,codeLiftS_num,codeLiftS_str]
    · simp only [subTag,h1,if_neg,dif_neg]
      by_cases h2:x.2.unpair.1=2
      · simp [subTag,subPayload,subChild1,subChild2,h2,substFullCode,substBoundCode,subst,godelFull,codeLiftN_num,codeLiftN_str,codeLiftS_num,codeLiftS_str]
      · simp only [subTag,h2,if_neg,dif_neg]
        by_cases h3:x.2.unpair.1=3
        · simp [subTag,subPayload,subChild1,subChild2,h3,substFullCode,substBoundCode,subst,godelFull,codeLiftN_num,codeLiftN_str,codeLiftS_num,codeLiftS_str]
        · simp only [subTag,h3,if_neg,dif_neg]
          by_cases h4:x.2.unpair.1=4
          · simp [subTag,subPayload,subChild1,subChild2,h4,substFullCode,substBoundCode,subst,godelFull,codeLiftN_num,codeLiftN_str,codeLiftS_num,codeLiftS_str]
          · simp only [subTag,h4,if_neg,dif_neg]
            by_cases h5:x.2.unpair.1=5
            · simp [subTag,subPayload,subChild1,subChild2,h5,substFullCode,substBoundCode,subst,godelFull,codeLiftN_num,codeLiftN_str,codeLiftS_num,codeLiftS_str]
            · simp only [subTag,h5,if_neg,dif_neg]
              by_cases h6:x.2.unpair.1=6
              · simp [subTag,subPayload,subChild1,subChild2,h6,substFullCode,substBoundCode,subst,godelFull,codeLiftN_num,codeLiftN_str,codeLiftS_num,codeLiftS_str]
              · simp only [subTag,h6,if_neg,dif_neg]
                by_cases h7:x.2.unpair.1=7
                · simp [subTag,subPayload,subChild1,subChild2,h7,substFullCode,substBoundCode,subst,godelFull,codeLiftN_num,codeLiftN_str,codeLiftS_num,codeLiftS_str]
                · simp only [subTag,h7,if_neg,dif_neg]
                  by_cases h8:x.2.unpair.1=8
                  · simp [subTag,subPayload,subChild1,subChild2,h8,substFullCode,substBoundCode,subst,godelFull,codeLiftN_num,codeLiftN_str,codeLiftS_num,codeLiftS_str]
                  · simp only [subTag,h8,if_neg,dif_neg]
                    by_cases h9:x.2.unpair.1=9
                    · simp [subTag,subPayload,subChild1,subChild2,h9,substFullCode,substBoundCode,subst,godelFull,codeLiftN_num,codeLiftN_str,codeLiftS_num,codeLiftS_str]
                    · simp only [subTag,h9,if_neg,dif_neg]
                      by_cases h10:x.2.unpair.1=10
                      · simp [subTag,subPayload,subChild1,subChild2,h10,substFullCode,substBoundCode,subst,godelFull,codeLiftN_num,codeLiftN_str,codeLiftS_num,codeLiftS_str]
                      · simp only [subTag,h10,if_neg,dif_neg]
                        have hn : ¬ (3≤x.2.unpair.1 ∧ x.2.unpair.1≤5) := by omega
                        simp [hn,subTag,subst,godelFull]

theorem substFullCode_prim : Primrec substFullCode := by
  let f : Unit→SubInput→Nat := fun _ x=>substFullCode x
  have h : Primrec₂ f := by
    apply Primrec.nat_omega_rec f (m:=fun _ x=>x.2) (l:=fun _ x=>fullSubChildren x)
      (g:=fun _ x=>fullSubStep x)
    · exact (Primrec.snd.comp Primrec.snd).to₂
    · exact (fullSubChildren_prim.comp Primrec.snd).to₂
    · exact (fullSubStep_prim.comp Primrec.snd).to₂
    · intro u x y hy;exact fullSubChildren_lt x y hy
    · intro u x;exact fullSubStep_exact x
  exact h.comp (Primrec.const ()) Primrec.id

#print axioms boundSubChildren_lt
#print axioms substBoundCode_prim
#print axioms fullSubChildren_lt
#print axioms substFullCode_prim
end
end ATG.GuardedResourcePrograms
