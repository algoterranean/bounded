import PaperIIICantorBooleanCoding

namespace ATG.GuardedResourcePrograms
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.GuardedDualPrograms ATGPaperIIIActualMixedCut
noncomputable section
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

/-- Concrete computable translation from our native expression code to
the original full old-language Gödel code, based on the actual power
probe generator (including arbitrary fixed prime powers). -/
def atomGodel (p:Nat) (n:Nat) : Nat :=
  let r:=n.unpair.2.unpair
  if 0<r.1 ∧ r.1<r.2 then variableClosedCode (r,p^(n.unpair.1+1))
  else godelFull .truth

theorem atomGodel_prim (p:Nat) : Primrec (atomGodel p) := by
  have hu:Primrec (fun n:Nat=>n.unpair):=Primrec.unpair
  have hk:=Primrec.fst.comp hu
  have hr:=Primrec.unpair.comp (Primrec.snd.comp hu)
  have ha:=Primrec.fst.comp hr
  have hd:=Primrec.snd.comp hr
  have hm:=natPow_prim.comp (Primrec.const p) (Primrec.succ.comp hk)
  exact Primrec.ite ((Primrec.nat_lt.comp (Primrec.const 0) ha).and
    (Primrec.nat_lt.comp ha hd)) (variableClosedCode_prim.comp (hr.pair hm)) (Primrec.const _)

theorem atomGodel_exact (p q:Nat) (b:Bool) (n:Nat) :
    atomGodel (if b then q else p) n=godelFull ((rawAtom b n).formula p q) := by
  by_cases h:0<n.unpair.2.unpair.1 ∧ n.unpair.2.unpair.1<n.unpair.2.unpair.2
  · cases b <;> simp [atomGodel,rawAtom,h,BooleanProbeExpr.formula,sideGrant,
      Probe.sentence,variableClosedCode_exact]
  · cases b <;> simp [atomGodel,rawAtom,h,BooleanProbeExpr.formula,sideGrant,
      Probe.sentence,variableClosedCode_exact]

def booleanGodel (p q:Nat) (n:Nat) :=
  godelFull ((decodeBoolean n).formula p q)

def booleanGodelStep (p q:Nat) (L:List Nat) : Nat :=
  let c:=L.length.unpair
  let a:=L.getD c.2.unpair.1 (godelFull .truth)
  let b:=L.getD c.2.unpair.2 (godelFull .truth)
  let ch:=L.getD c.2 (godelFull .truth)
  if c.1=0 then atomGodel p c.2
  else if c.1=1 then atomGodel q c.2
  else if c.1=2 then godelFull .truth
  else if c.1=3 then godelFull .falsum
  else if c.1=4 then tag2 3 a b
  else if c.1=5 then tag2 4 a b
  else if c.1=6 then tag2 5 a b
  else if c.1=7 then tag1 6 ch
  else godelFull .truth

theorem booleanGodelStep_prim (p q:Nat) : Primrec (booleanGodelStep p q) := by
  have hc:Primrec (fun L:List Nat=>L.length.unpair):=Primrec.unpair.comp Primrec.list_length
  have ht:=Primrec.fst.comp hc
  have hp:=Primrec.snd.comp hc
  have hch:=Primrec.unpair.comp hp
  have ha:=(Primrec.list_getD (godelFull .truth)).comp Primrec.id (Primrec.fst.comp hch)
  have hb:=(Primrec.list_getD (godelFull .truth)).comp Primrec.id (Primrec.snd.comp hch)
  have hm:=(Primrec.list_getD (godelFull .truth)).comp Primrec.id hp
  exact Primrec.ite (Primrec.eq.comp ht (Primrec.const 0)) ((atomGodel_prim p).comp hp)
    (Primrec.ite (Primrec.eq.comp ht (Primrec.const 1)) ((atomGodel_prim q).comp hp)
    (Primrec.ite (Primrec.eq.comp ht (Primrec.const 2)) (Primrec.const _)
    (Primrec.ite (Primrec.eq.comp ht (Primrec.const 3)) (Primrec.const _)
    (Primrec.ite (Primrec.eq.comp ht (Primrec.const 4)) ((tag2_prim 3).comp ha hb)
    (Primrec.ite (Primrec.eq.comp ht (Primrec.const 5)) ((tag2_prim 4).comp ha hb)
    (Primrec.ite (Primrec.eq.comp ht (Primrec.const 6)) ((tag2_prim 5).comp ha hb)
    (Primrec.ite (Primrec.eq.comp ht (Primrec.const 7)) ((tag1_prim 6).comp hm)
      (Primrec.const _))))))))

theorem booleanGodelStep_exact (p q:Nat) (n:Nat) :
    booleanGodelStep p q ((List.range n).map (booleanGodel p q))=booleanGodel p q n := by
  simp only [booleanGodelStep,List.length_map,List.length_range]
  rw [booleanGodel,decodeBoolean]
  by_cases h0:n.unpair.1=0
  · simp only [h0,if_pos,dif_pos]
    exact atomGodel_exact p q false _
  · simp only [h0,if_neg,dif_neg]
    by_cases h1:n.unpair.1=1
    · simp only [h1,if_pos,dif_pos]
      exact atomGodel_exact p q true _
    · simp only [h1,if_neg,dif_neg]
      by_cases h2:n.unpair.1=2
      · simp [h2,BooleanProbeExpr.formula]
      · simp only [h2,if_neg,dif_neg]
        by_cases h3:n.unpair.1=3
        · simp [h3,BooleanProbeExpr.formula]
        · simp only [h3,if_neg,dif_neg]
          by_cases h4:n.unpair.1=4
          · simp only [h4,if_pos,dif_pos]
            rw [rangeMap_getD _ _ _ _ (child1_lt (by omega)),rangeMap_getD _ _ _ _ (child2_lt (by omega))]
            rfl
          · simp only [h4,if_neg,dif_neg]
            by_cases h5:n.unpair.1=5
            · simp only [h5,if_pos,dif_pos]
              rw [rangeMap_getD _ _ _ _ (child1_lt (by omega)),rangeMap_getD _ _ _ _ (child2_lt (by omega))]
              rfl
            · simp only [h5,if_neg,dif_neg]
              by_cases h6:n.unpair.1=6
              · simp only [h6,if_pos,dif_pos]
                rw [rangeMap_getD _ _ _ _ (child1_lt (by omega)),rangeMap_getD _ _ _ _ (child2_lt (by omega))]
                rfl
              · simp only [h6,if_neg,dif_neg]
                by_cases h7:n.unpair.1=7
                · simp only [h7,if_pos,dif_pos]
                  rw [rangeMap_getD _ _ _ _ (payload_lt (by omega))]
                  rfl
                · simp [h7,BooleanProbeExpr.formula]

theorem booleanGodel_prim (p q:Nat) : Primrec (booleanGodel p q) := by
  let f:Unit→Nat→Nat:=fun _=>booleanGodel p q
  have h:Primrec₂ f:=by
    apply Primrec.nat_strong_rec f (g:=fun _ L=>some (booleanGodelStep p q L))
    · exact Primrec.option_some.comp ((booleanGodelStep_prim p q).comp Primrec.snd)
    · intro u n
      simp [f,booleanGodelStep_exact]
  exact h.comp (Primrec.const ()) Primrec.id

#print axioms atomGodel_prim
#print axioms atomGodel_exact
#print axioms booleanGodelStep_prim
#print axioms booleanGodelStep_exact
#print axioms booleanGodel_prim
end
end ATG.GuardedResourcePrograms
