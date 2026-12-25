import GuardedFullEnumeration

set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace ATG.GuardedResourcePrograms
open ATG.TwoSorted ATG.TwoSorted.FullFormula
noncomputable section

abbrev ScopePair := Nat×Nat
def scopeJoin (a b : ScopePair) : ScopePair := (max a.1 b.1,max a.2 b.2)
def scopeN (a : ScopePair) : ScopePair := (a.1-1,a.2)
def scopeS (a : ScopePair) : ScopePair := (a.1,a.2-1)
def natReq (i : Nat) : ScopePair := (i+1,0)
def strReq (i : Nat) : ScopePair := (0,i+1)
def scopeZero : ScopePair := (0,0)

theorem scopeJoin_prim : Primrec₂ scopeJoin :=
  (Primrec.nat_max.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)).pair
    (Primrec.nat_max.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))
theorem scopeN_prim : Primrec scopeN :=
  (Primrec.nat_sub.comp Primrec.fst (Primrec.const 1)).pair Primrec.snd
theorem scopeS_prim : Primrec scopeS :=
  Primrec.fst.pair (Primrec.nat_sub.comp Primrec.snd (Primrec.const 1))
theorem natReq_prim : Primrec natReq := Primrec.succ.pair (Primrec.const 0)
theorem strReq_prim : Primrec strReq := (Primrec.const 0).pair Primrec.succ

def termReq : NTerm→ScopePair
  | .var i=>natReq i
  | .zero | .one=>scopeZero
  | .length i=>strReq i
  | .add a b | .mul a b=>scopeJoin (termReq a) (termReq b)

def boundReq : Formula→ScopePair
  | .falsum | .truth=>scopeZero
  | .eq a b | .le a b=>scopeJoin (termReq a) (termReq b)
  | .strEq i j=>scopeJoin (strReq i) (strReq j)
  | .bit a i=>scopeJoin (termReq a) (strReq i)
  | .not p=>boundReq p
  | .and p q | .or p q | .implies p q=>scopeJoin (boundReq p) (boundReq q)
  | .allLE t p | .someLE t p=>scopeJoin (termReq t) (scopeN (boundReq p))

def fullReq : FullFormula→ScopePair
  | .bounded p=>boundReq p
  | .truth | .falsum=>scopeZero
  | .not p=>fullReq p
  | .and p q | .or p q | .implies p q=>scopeJoin (fullReq p) (fullReq q)
  | .allN p | .someN p=>scopeN (fullReq p)
  | .allS p | .someS p=>scopeS (fullReq p)

theorem termReq_exact (t : NTerm) (n s : Nat) :
    termScoped n s t ↔ (termReq t).1≤n ∧ (termReq t).2≤s := by
  induction t <;> simp_all [termReq,termScoped,scopeJoin,natReq,strReq,scopeZero,max_le_iff] <;> omega

theorem boundReq_exact (p : Formula) (n s : Nat) :
    formulaScoped n s p ↔ (boundReq p).1≤n ∧ (boundReq p).2≤s := by
  induction p generalizing n s <;> simp_all [boundReq,formulaScoped,termReq_exact,scopeJoin,scopeN,strReq,scopeZero,max_le_iff] <;> omega

theorem fullReq_exact (p : FullFormula) (n s : Nat) :
    fullScoped n s p ↔ (fullReq p).1≤n ∧ (fullReq p).2≤s := by
  induction p generalizing n s <;> simp_all [fullReq,fullScoped,boundReq_exact,scopeJoin,scopeN,scopeS,scopeZero,max_le_iff] <;> omega

def termReqCode (n : Nat) : ScopePair := termReq (decodeTerm n)
def termReqStep (l : List ScopePair) : ScopePair :=
  let c:=l.length.unpair
  let a:=l.getD c.2.unpair.1 scopeZero
  let b:=l.getD c.2.unpair.2 scopeZero
  let ch:=l.getD c.2 scopeZero
  if c.1=0 then natReq c.2
  else if c.1=1 then scopeZero
  else if c.1=2 then scopeZero
  else if c.1=3 then scopeJoin a b
  else if c.1=4 then scopeJoin a b
  else if c.1=5 then strReq c.2
  else scopeZero

theorem termReqStep_prim : Primrec termReqStep := by
  have hc : Primrec (fun l : List ScopePair=>l.length.unpair) := Primrec.unpair.comp Primrec.list_length
  have ht := Primrec.fst.comp hc
  have hp := Primrec.snd.comp hc
  have hch := Primrec.unpair.comp hp
  have ha := (Primrec.list_getD scopeZero).comp Primrec.id (Primrec.fst.comp hch)
  have hb := (Primrec.list_getD scopeZero).comp Primrec.id (Primrec.snd.comp hch)
  have hm := (Primrec.list_getD scopeZero).comp Primrec.id hp
  exact (Primrec.ite (Primrec.eq.comp ht (Primrec.const 0)) (natReq_prim.comp hp) (Primrec.ite (Primrec.eq.comp ht (Primrec.const 1)) (Primrec.const _) (Primrec.ite (Primrec.eq.comp ht (Primrec.const 2)) (Primrec.const _) (Primrec.ite (Primrec.eq.comp ht (Primrec.const 3)) (scopeJoin_prim.comp ha hb) (Primrec.ite (Primrec.eq.comp ht (Primrec.const 4)) (scopeJoin_prim.comp ha hb) (Primrec.ite (Primrec.eq.comp ht (Primrec.const 5)) (strReq_prim.comp hp) (Primrec.const scopeZero)))))))

theorem termReqStep_exact (n : Nat) : termReqStep ((List.range n).map termReqCode)=termReqCode n := by
  simp only [termReqStep,List.length_map,List.length_range]
  rw [termReqCode,decodeTerm]
  by_cases h0 : n.unpair.1=0
  · simp only [h0,if_pos,dif_pos]
    rfl
  · simp only [h0,if_neg,dif_neg]
    by_cases h1 : n.unpair.1=1
    · simp only [h1,if_pos,dif_pos]
      rfl
    · simp only [h1,if_neg,dif_neg]
      by_cases h2 : n.unpair.1=2
      · simp only [h2,if_pos,dif_pos]
        rfl
      · simp only [h2,if_neg,dif_neg]
        by_cases h3 : n.unpair.1=3
        · simp only [h3,if_pos,dif_pos]
          rw [rangeMap_getD _ _ _ _ (child1_lt (by omega))]
          rw [rangeMap_getD _ _ _ _ (child2_lt (by omega))]
          rfl
        · simp only [h3,if_neg,dif_neg]
          by_cases h4 : n.unpair.1=4
          · simp only [h4,if_pos,dif_pos]
            rw [rangeMap_getD _ _ _ _ (child1_lt (by omega))]
            rw [rangeMap_getD _ _ _ _ (child2_lt (by omega))]
            rfl
          · simp only [h4,if_neg,dif_neg]
            by_cases h5 : n.unpair.1=5
            · simp only [h5,if_pos,dif_pos]
              rfl
            · simp only [h5,if_neg,dif_neg]
              rfl

theorem termReqCode_prim : Primrec termReqCode := by
  let f : Unit→Nat→ScopePair := fun _ n=>termReqCode n
  have h : Primrec₂ f := by
    apply Primrec.nat_strong_rec f (g:=fun _ l=>some (termReqStep l))
    · exact Primrec.option_some.comp (termReqStep_prim.comp Primrec.snd)
    · intro u n
      simp [f,termReqStep_exact]
  exact h.comp (Primrec.const ()) Primrec.id

def boundReqCode (n : Nat) : ScopePair := boundReq (decodeBound n)
def boundReqStep (l : List ScopePair) : ScopePair :=
  let c:=l.length.unpair
  let a:=l.getD c.2.unpair.1 scopeZero
  let b:=l.getD c.2.unpair.2 scopeZero
  let ch:=l.getD c.2 scopeZero
  let u:=termReqCode c.2.unpair.1
  let v:=termReqCode c.2.unpair.2
  if c.1=0 then scopeZero
  else if c.1=1 then scopeZero
  else if c.1=2 then scopeJoin u v
  else if c.1=3 then scopeJoin (strReq c.2.unpair.1) (strReq c.2.unpair.2)
  else if c.1=4 then scopeJoin u v
  else if c.1=5 then scopeJoin u (strReq c.2.unpair.2)
  else if c.1=6 then ch
  else if c.1=7 then scopeJoin a b
  else if c.1=8 then scopeJoin a b
  else if c.1=9 then scopeJoin a b
  else if c.1=10 then scopeJoin u (scopeN b)
  else if c.1=11 then scopeJoin u (scopeN b)
  else scopeZero

theorem boundReqStep_prim : Primrec boundReqStep := by
  have hc : Primrec (fun l : List ScopePair=>l.length.unpair) := Primrec.unpair.comp Primrec.list_length
  have ht := Primrec.fst.comp hc
  have hp := Primrec.snd.comp hc
  have hch := Primrec.unpair.comp hp
  have ha := (Primrec.list_getD scopeZero).comp Primrec.id (Primrec.fst.comp hch)
  have hb := (Primrec.list_getD scopeZero).comp Primrec.id (Primrec.snd.comp hch)
  have hm := (Primrec.list_getD scopeZero).comp Primrec.id hp
  have hu := termReqCode_prim.comp (Primrec.fst.comp hch)
  have hv := termReqCode_prim.comp (Primrec.snd.comp hch)
  have hi := strReq_prim.comp (Primrec.fst.comp hch)
  have hj := strReq_prim.comp (Primrec.snd.comp hch)
  exact (Primrec.ite (Primrec.eq.comp ht (Primrec.const 0)) (Primrec.const _) (Primrec.ite (Primrec.eq.comp ht (Primrec.const 1)) (Primrec.const _) (Primrec.ite (Primrec.eq.comp ht (Primrec.const 2)) (scopeJoin_prim.comp hu hv) (Primrec.ite (Primrec.eq.comp ht (Primrec.const 3)) (scopeJoin_prim.comp hi hj) (Primrec.ite (Primrec.eq.comp ht (Primrec.const 4)) (scopeJoin_prim.comp hu hv) (Primrec.ite (Primrec.eq.comp ht (Primrec.const 5)) (scopeJoin_prim.comp hu hj) (Primrec.ite (Primrec.eq.comp ht (Primrec.const 6)) (hm) (Primrec.ite (Primrec.eq.comp ht (Primrec.const 7)) (scopeJoin_prim.comp ha hb) (Primrec.ite (Primrec.eq.comp ht (Primrec.const 8)) (scopeJoin_prim.comp ha hb) (Primrec.ite (Primrec.eq.comp ht (Primrec.const 9)) (scopeJoin_prim.comp ha hb) (Primrec.ite (Primrec.eq.comp ht (Primrec.const 10)) (scopeJoin_prim.comp hu (scopeN_prim.comp hb)) (Primrec.ite (Primrec.eq.comp ht (Primrec.const 11)) (scopeJoin_prim.comp hu (scopeN_prim.comp hb)) (Primrec.const scopeZero)))))))))))))

theorem boundReqStep_exact (n : Nat) : boundReqStep ((List.range n).map boundReqCode)=boundReqCode n := by
  simp only [boundReqStep,List.length_map,List.length_range]
  rw [boundReqCode,decodeBound]
  by_cases h0 : n.unpair.1=0
  · simp only [h0,if_pos,dif_pos]
    rfl
  · simp only [h0,if_neg,dif_neg]
    by_cases h1 : n.unpair.1=1
    · simp only [h1,if_pos,dif_pos]
      rfl
    · simp only [h1,if_neg,dif_neg]
      by_cases h2 : n.unpair.1=2
      · simp only [h2,if_pos,dif_pos]
        rfl
      · simp only [h2,if_neg,dif_neg]
        by_cases h3 : n.unpair.1=3
        · simp only [h3,if_pos,dif_pos]
          rfl
        · simp only [h3,if_neg,dif_neg]
          by_cases h4 : n.unpair.1=4
          · simp only [h4,if_pos,dif_pos]
            rfl
          · simp only [h4,if_neg,dif_neg]
            by_cases h5 : n.unpair.1=5
            · simp only [h5,if_pos,dif_pos]
              rfl
            · simp only [h5,if_neg,dif_neg]
              by_cases h6 : n.unpair.1=6
              · simp only [h6,if_pos,dif_pos]
                rw [rangeMap_getD _ _ _ _ (payload_lt (by omega))]
                rfl
              · simp only [h6,if_neg,dif_neg]
                by_cases h7 : n.unpair.1=7
                · simp only [h7,if_pos,dif_pos]
                  rw [rangeMap_getD _ _ _ _ (child1_lt (by omega))]
                  rw [rangeMap_getD _ _ _ _ (child2_lt (by omega))]
                  rfl
                · simp only [h7,if_neg,dif_neg]
                  by_cases h8 : n.unpair.1=8
                  · simp only [h8,if_pos,dif_pos]
                    rw [rangeMap_getD _ _ _ _ (child1_lt (by omega))]
                    rw [rangeMap_getD _ _ _ _ (child2_lt (by omega))]
                    rfl
                  · simp only [h8,if_neg,dif_neg]
                    by_cases h9 : n.unpair.1=9
                    · simp only [h9,if_pos,dif_pos]
                      rw [rangeMap_getD _ _ _ _ (child1_lt (by omega))]
                      rw [rangeMap_getD _ _ _ _ (child2_lt (by omega))]
                      rfl
                    · simp only [h9,if_neg,dif_neg]
                      by_cases h10 : n.unpair.1=10
                      · simp only [h10,if_pos,dif_pos]
                        rw [rangeMap_getD _ _ _ _ (child2_lt (by omega))]
                        rfl
                      · simp only [h10,if_neg,dif_neg]
                        by_cases h11 : n.unpair.1=11
                        · simp only [h11,if_pos,dif_pos]
                          rw [rangeMap_getD _ _ _ _ (child2_lt (by omega))]
                          rfl
                        · simp only [h11,if_neg,dif_neg]
                          rfl

theorem boundReqCode_prim : Primrec boundReqCode := by
  let f : Unit→Nat→ScopePair := fun _ n=>boundReqCode n
  have h : Primrec₂ f := by
    apply Primrec.nat_strong_rec f (g:=fun _ l=>some (boundReqStep l))
    · exact Primrec.option_some.comp (boundReqStep_prim.comp Primrec.snd)
    · intro u n
      simp [f,boundReqStep_exact]
  exact h.comp (Primrec.const ()) Primrec.id

def fullReqCode (n : Nat) : ScopePair := fullReq (decodeFull n)
def fullReqStep (l : List ScopePair) : ScopePair :=
  let c:=l.length.unpair
  let a:=l.getD c.2.unpair.1 scopeZero
  let b:=l.getD c.2.unpair.2 scopeZero
  let ch:=l.getD c.2 scopeZero
  if c.1=0 then boundReqCode c.2
  else if c.1=1 then scopeZero
  else if c.1=2 then scopeZero
  else if c.1=3 then scopeJoin a b
  else if c.1=4 then scopeJoin a b
  else if c.1=5 then scopeJoin a b
  else if c.1=6 then ch
  else if c.1=7 then scopeN ch
  else if c.1=8 then scopeN ch
  else if c.1=9 then scopeS ch
  else if c.1=10 then scopeS ch
  else scopeZero

theorem fullReqStep_prim : Primrec fullReqStep := by
  have hc : Primrec (fun l : List ScopePair=>l.length.unpair) := Primrec.unpair.comp Primrec.list_length
  have ht := Primrec.fst.comp hc
  have hp := Primrec.snd.comp hc
  have hch := Primrec.unpair.comp hp
  have ha := (Primrec.list_getD scopeZero).comp Primrec.id (Primrec.fst.comp hch)
  have hb := (Primrec.list_getD scopeZero).comp Primrec.id (Primrec.snd.comp hch)
  have hm := (Primrec.list_getD scopeZero).comp Primrec.id hp
  exact (Primrec.ite (Primrec.eq.comp ht (Primrec.const 0)) (boundReqCode_prim.comp hp) (Primrec.ite (Primrec.eq.comp ht (Primrec.const 1)) (Primrec.const _) (Primrec.ite (Primrec.eq.comp ht (Primrec.const 2)) (Primrec.const _) (Primrec.ite (Primrec.eq.comp ht (Primrec.const 3)) (scopeJoin_prim.comp ha hb) (Primrec.ite (Primrec.eq.comp ht (Primrec.const 4)) (scopeJoin_prim.comp ha hb) (Primrec.ite (Primrec.eq.comp ht (Primrec.const 5)) (scopeJoin_prim.comp ha hb) (Primrec.ite (Primrec.eq.comp ht (Primrec.const 6)) (hm) (Primrec.ite (Primrec.eq.comp ht (Primrec.const 7)) (scopeN_prim.comp hm) (Primrec.ite (Primrec.eq.comp ht (Primrec.const 8)) (scopeN_prim.comp hm) (Primrec.ite (Primrec.eq.comp ht (Primrec.const 9)) (scopeS_prim.comp hm) (Primrec.ite (Primrec.eq.comp ht (Primrec.const 10)) (scopeS_prim.comp hm) (Primrec.const scopeZero))))))))))))

theorem fullReqStep_exact (n : Nat) : fullReqStep ((List.range n).map fullReqCode)=fullReqCode n := by
  simp only [fullReqStep,List.length_map,List.length_range]
  rw [fullReqCode,decodeFull]
  by_cases h0 : n.unpair.1=0
  · simp only [h0,if_pos,dif_pos]
    rfl
  · simp only [h0,if_neg,dif_neg]
    by_cases h1 : n.unpair.1=1
    · simp only [h1,if_pos,dif_pos]
      rfl
    · simp only [h1,if_neg,dif_neg]
      by_cases h2 : n.unpair.1=2
      · simp only [h2,if_pos,dif_pos]
        rfl
      · simp only [h2,if_neg,dif_neg]
        by_cases h3 : n.unpair.1=3
        · simp only [h3,if_pos,dif_pos]
          rw [rangeMap_getD _ _ _ _ (child1_lt (by omega))]
          rw [rangeMap_getD _ _ _ _ (child2_lt (by omega))]
          rfl
        · simp only [h3,if_neg,dif_neg]
          by_cases h4 : n.unpair.1=4
          · simp only [h4,if_pos,dif_pos]
            rw [rangeMap_getD _ _ _ _ (child1_lt (by omega))]
            rw [rangeMap_getD _ _ _ _ (child2_lt (by omega))]
            rfl
          · simp only [h4,if_neg,dif_neg]
            by_cases h5 : n.unpair.1=5
            · simp only [h5,if_pos,dif_pos]
              rw [rangeMap_getD _ _ _ _ (child1_lt (by omega))]
              rw [rangeMap_getD _ _ _ _ (child2_lt (by omega))]
              rfl
            · simp only [h5,if_neg,dif_neg]
              by_cases h6 : n.unpair.1=6
              · simp only [h6,if_pos,dif_pos]
                rw [rangeMap_getD _ _ _ _ (payload_lt (by omega))]
                rfl
              · simp only [h6,if_neg,dif_neg]
                by_cases h7 : n.unpair.1=7
                · simp only [h7,if_pos,dif_pos]
                  rw [rangeMap_getD _ _ _ _ (payload_lt (by omega))]
                  rfl
                · simp only [h7,if_neg,dif_neg]
                  by_cases h8 : n.unpair.1=8
                  · simp only [h8,if_pos,dif_pos]
                    rw [rangeMap_getD _ _ _ _ (payload_lt (by omega))]
                    rfl
                  · simp only [h8,if_neg,dif_neg]
                    by_cases h9 : n.unpair.1=9
                    · simp only [h9,if_pos,dif_pos]
                      rw [rangeMap_getD _ _ _ _ (payload_lt (by omega))]
                      rfl
                    · simp only [h9,if_neg,dif_neg]
                      by_cases h10 : n.unpair.1=10
                      · simp only [h10,if_pos,dif_pos]
                        rw [rangeMap_getD _ _ _ _ (payload_lt (by omega))]
                        rfl
                      · simp only [h10,if_neg,dif_neg]
                        rfl

theorem fullReqCode_prim : Primrec fullReqCode := by
  let f : Unit→Nat→ScopePair := fun _ n=>fullReqCode n
  have h : Primrec₂ f := by
    apply Primrec.nat_strong_rec f (g:=fun _ l=>some (fullReqStep l))
    · exact Primrec.option_some.comp (fullReqStep_prim.comp Primrec.snd)
    · intro u n
      simp [f,fullReqStep_exact]
  exact h.comp (Primrec.const ()) Primrec.id

def closedCodeCheck (n : Nat) : Bool := decide (fullReqCode n=scopeZero)

theorem closedCodeCheck_prim : Primrec closedCodeCheck :=
  (Primrec.eq.comp fullReqCode_prim (Primrec.const scopeZero)).decide

theorem closedCodeCheck_exact (p : FullFormula) :
    closedCodeCheck (godelFull p)=true ↔ fullScoped 0 0 p := by
  rw [fullReq_exact]
  simp [closedCodeCheck,fullReqCode,decodeFull_godel,scopeZero,Prod.ext_iff]

#print axioms termReq_exact
#print axioms boundReq_exact
#print axioms fullReq_exact
#print axioms termReqCode_prim
#print axioms boundReqCode_prim
#print axioms fullReqCode_prim
#print axioms closedCodeCheck_prim
#print axioms closedCodeCheck_exact
end
end ATG.GuardedResourcePrograms
