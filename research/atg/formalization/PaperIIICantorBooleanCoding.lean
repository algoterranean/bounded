import PaperIIICantorBooleanFiniteTail
import PaperIIICantorRationalQueries
import PaperIIIActualMixedThreshold

namespace ATG.GuardedResourcePrograms
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.GuardedDualPrograms ATGPaperIIIActualMixedCut
open Set
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

/-- Effective native propositional syntax coding. Every natural code
decodes to a well-formed expression (malformed tags/atoms default to truth).
Every actual expression has an exact code. -/
def atomicPayload (z:Probe) : Nat := Nat.pair z.k (Nat.pair z.a z.d)
def rawAtom (b:Bool) (n:Nat) : BooleanProbeExpr :=
  if h:0<n.unpair.2.unpair.1 ∧ n.unpair.2.unpair.1<n.unpair.2.unpair.2
  then .atom (b,⟨n.unpair.1,n.unpair.2.unpair.1,n.unpair.2.unpair.2,h.1,h.2⟩)
  else .truth

def booleanCode : BooleanProbeExpr→Nat
  | .atom (b,z)=>Nat.pair (if b then 1 else 0) (atomicPayload z)
  | .truth=>Nat.pair 2 0
  | .falsum=>Nat.pair 3 0
  | .conj e f=>Nat.pair 4 (Nat.pair (booleanCode e) (booleanCode f))
  | .disj e f=>Nat.pair 5 (Nat.pair (booleanCode e) (booleanCode f))
  | .imp e f=>Nat.pair 6 (Nat.pair (booleanCode e) (booleanCode f))
  | .neg e=>Nat.pair 7 (booleanCode e)

def decodeBoolean (n:Nat) : BooleanProbeExpr :=
  if h0:n.unpair.1=0 then rawAtom false n.unpair.2
  else if h1:n.unpair.1=1 then rawAtom true n.unpair.2
  else if h2:n.unpair.1=2 then .truth
  else if h3:n.unpair.1=3 then .falsum
  else if h4:n.unpair.1=4 then .conj (decodeBoolean n.unpair.2.unpair.1) (decodeBoolean n.unpair.2.unpair.2)
  else if h5:n.unpair.1=5 then .disj (decodeBoolean n.unpair.2.unpair.1) (decodeBoolean n.unpair.2.unpair.2)
  else if h6:n.unpair.1=6 then .imp (decodeBoolean n.unpair.2.unpair.1) (decodeBoolean n.unpair.2.unpair.2)
  else if h7:n.unpair.1=7 then .neg (decodeBoolean n.unpair.2)
  else .truth
termination_by n
decreasing_by all_goals first | apply payload_lt; omega | apply child1_lt; omega | apply child2_lt; omega

theorem rawAtom_payload (b:Bool) (z:Probe) : rawAtom b (atomicPayload z)=.atom (b,z) := by
  rcases z with ⟨k,a,d,ha,hd⟩
  simp [rawAtom,atomicPayload,Nat.unpair_pair,ha,hd]

theorem decodeBoolean_exact (e:BooleanProbeExpr) : decodeBoolean (booleanCode e)=e := by
  induction e with
  | atom z=>
    obtain ⟨b,z⟩:=z
    cases b <;> rw [booleanCode,decodeBoolean] <;> simp [Nat.unpair_pair,rawAtom_payload]
  | truth | falsum | conj | disj | imp | neg =>
    rw [booleanCode,decodeBoolean]
    simp_all [Nat.unpair_pair]

abbrev FractionCode := Nat×Nat

def fracOf (z:Probe) : FractionCode := (z.a,z.d)

def numericLess (a b:FractionCode) : Bool := decide (a.1*b.2<b.1*a.2)
def numericLE (a b:FractionCode) : Bool := decide (a.1*b.2≤b.1*a.2)

theorem numericLess_prim : Primrec₂ numericLess :=
  (Primrec.nat_lt.comp
    (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))
    (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.fst))).decide

theorem numericLE_prim : Primrec₂ numericLE :=
  (Primrec.nat_le.comp
    (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))
    (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.fst))).decide

theorem numericLess_exact (a b:FractionCode) (ha:0<a.2) (hb:0<b.2) :
    numericLess a b=true ↔ rate a.1 a.2<rate b.1 b.2 := by
  unfold numericLess
  rw [decide_eq_true_eq]
  exact ATGPaperIIICantorCompactKernel.fracLT_iff a b ha hb

theorem numericLE_exact (a b:FractionCode) (ha:0<a.2) (hb:0<b.2) :
    numericLE a b=true ↔ rate a.1 a.2≤rate b.1 b.2 := by
  unfold numericLE
  rw [decide_eq_true_eq]
  exact ATGPaperIIICantorCompactKernel.fracLE_iff a b ha hb

/-- Numeric evaluator on the actual formula, using exact rational
cross products, including implication and negation. -/
def boolEval (r:BoxCode) : BooleanProbeExpr→Bool
  | .atom (b,z)=>numericLess (fracOf z) (if b then r.2 else r.1)
  | .truth=>true
  | .falsum=>false
  | .conj x y=>boolEval r x && boolEval r y
  | .disj x y=>boolEval r x || boolEval r y
  | .imp x y=> !boolEval r x || boolEval r y
  | .neg x=> !boolEval r x

theorem boolEval_exact (r:BoxCode) (hr:validBox r) (e:BooleanProbeExpr) :
    boolEval r e=true ↔ e.eval (sideAdmitted (boxX r) (boxY r)) := by
  have h₁:0<r.1.2:=hr.1.trans_le hr.2.1
  have h₂:0<r.2.2:=hr.2.2.1.trans_le hr.2.2.2
  induction e with
  | atom z=>
    rcases z with ⟨b,z⟩
    cases b
    · exact numericLess_exact (fracOf z) r.1 z.den_pos h₁
    · exact numericLess_exact (fracOf z) r.2 z.den_pos h₂
  | truth | falsum=>simp [boolEval,BooleanProbeExpr.eval]
  | conj x y hx hy=>simp [boolEval,BooleanProbeExpr.eval,hx,hy]
  | disj x y hx hy=>simp [boolEval,BooleanProbeExpr.eval,hx,hy]
  | imp x y hx hy=>
    classical
    simp [boolEval,BooleanProbeExpr.eval,←hx,←hy]
    cases boolEval r x <;> cases boolEval r y <;> decide
  | neg x hx=>simp [boolEval,BooleanProbeExpr.eval,←hx]

abbrev BooleanData := List FractionCode × Bool

def booleanData (r:BoxCode) (n:Nat) : BooleanData :=
  ((decodeBoolean n).support.map (fun z=>fracOf z.2),boolEval r (decodeBoolean n))

def boolFallback : BooleanData := ([],true)
def boolConstant (b:Bool) : BooleanData := ([],b)
def boolJoin (op:Bool→Bool→Bool) (a b:BooleanData) : BooleanData :=
  (a.1++b.1,op a.2 b.2)
def boolNeg (a:BooleanData) : BooleanData := (a.1,!a.2)

def numericAtom (r:BoxCode) (b:Bool) (n:Nat) : BooleanData :=
  let x:=n.unpair.2.unpair
  if 0<x.1 ∧ x.1<x.2 then ([x],numericLess x (if b then r.2 else r.1))
  else boolFallback

theorem numericAtom_exact (r:BoxCode) (b:Bool) (n:Nat) :
    numericAtom r b n=((rawAtom b n).support.map (fun z=>fracOf z.2),boolEval r (rawAtom b n)) := by
  by_cases h:0<n.unpair.2.unpair.1 ∧ n.unpair.2.unpair.1<n.unpair.2.unpair.2
  · simp [rawAtom,numericAtom,h,boolFallback,BooleanProbeExpr.support,boolEval,fracOf]
  · simp [rawAtom,numericAtom,h,boolFallback,BooleanProbeExpr.support,boolEval,fracOf]

theorem numericAtom_prim (b:Bool) : Primrec₂ (fun r n=>numericAtom r b n) := by
  have hr:Primrec (@Prod.fst BoxCode Nat):=Primrec.fst
  have hn:Primrec (@Prod.snd BoxCode Nat):=Primrec.snd
  have hx:=Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp hn))
  have ha:=Primrec.fst.comp hx
  have hd:=Primrec.snd.comp hx
  have hgood:PrimrecPred (fun x:BoxCode×Nat=>0<x.2.unpair.2.unpair.1 ∧
      x.2.unpair.2.unpair.1<x.2.unpair.2.unpair.2) :=
    (Primrec.nat_lt.comp (Primrec.const 0) ha).and (Primrec.nat_lt.comp ha hd)
  have haxis:Primrec (fun x:BoxCode×Nat=>if b then x.1.2 else x.1.1) := by
    cases b
    · exact Primrec.fst.comp hr
    · exact Primrec.snd.comp hr
  exact Primrec.ite hgood ((Primrec.list_cons.comp hx (Primrec.const [])).pair
    (numericLess_prim.comp hx haxis)) (Primrec.const boolFallback)

theorem bool_not_prim : Primrec (fun x:Bool=> !x) :=
  (Primrec.eq.comp Primrec.id (Primrec.const false)).decide.of_eq (fun x=>by cases x <;> rfl)
theorem bool_or_prim : Primrec₂ (fun a b:Bool=>a||b) :=
  ((Primrec.eq.comp Primrec.fst (Primrec.const true)).or
    (Primrec.eq.comp Primrec.snd (Primrec.const true))).decide.of_eq (fun ⟨a,b⟩=>by cases a <;> cases b <;> rfl)
theorem bool_imp_prim : Primrec₂ (fun a b:Bool=> !a||b) :=
  bool_or_prim.comp (bool_not_prim.comp Primrec.fst) Primrec.snd

theorem boolJoin_prim (op:Bool→Bool→Bool) (ho:Primrec₂ op) : Primrec₂ (boolJoin op) :=
  (Primrec.list_append.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)).pair
    (ho.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))

theorem boolNeg_prim : Primrec boolNeg :=
  Primrec.fst.pair (bool_not_prim.comp Primrec.snd)

def booleanStep (r:BoxCode) (L:List BooleanData) : BooleanData :=
  let c:=L.length.unpair
  let a:=L.getD c.2.unpair.1 boolFallback
  let b:=L.getD c.2.unpair.2 boolFallback
  let ch:=L.getD c.2 boolFallback
  if c.1=0 then numericAtom r false c.2
  else if c.1=1 then numericAtom r true c.2
  else if c.1=2 then boolConstant true
  else if c.1=3 then boolConstant false
  else if c.1=4 then boolJoin (·&&·) a b
  else if c.1=5 then boolJoin (·||·) a b
  else if c.1=6 then boolJoin (fun a b=> !a||b) a b
  else if c.1=7 then boolNeg ch
  else boolFallback

theorem booleanStep_prim : Primrec₂ booleanStep := by
  have hr:Primrec (@Prod.fst BoxCode (List BooleanData)):=Primrec.fst
  have hL:Primrec (@Prod.snd BoxCode (List BooleanData)):=Primrec.snd
  have hc:=Primrec.unpair.comp (Primrec.list_length.comp hL)
  have ht:=Primrec.fst.comp hc
  have hp:=Primrec.snd.comp hc
  have hch:=Primrec.unpair.comp hp
  have ha:=(Primrec.list_getD boolFallback).comp hL (Primrec.fst.comp hch)
  have hb:=(Primrec.list_getD boolFallback).comp hL (Primrec.snd.comp hch)
  have hm:=(Primrec.list_getD boolFallback).comp hL hp
  exact Primrec.ite (Primrec.eq.comp ht (Primrec.const 0)) ((numericAtom_prim false).comp hr hp)
    (Primrec.ite (Primrec.eq.comp ht (Primrec.const 1)) ((numericAtom_prim true).comp hr hp)
    (Primrec.ite (Primrec.eq.comp ht (Primrec.const 2)) (Primrec.const _)
    (Primrec.ite (Primrec.eq.comp ht (Primrec.const 3)) (Primrec.const _)
    (Primrec.ite (Primrec.eq.comp ht (Primrec.const 4)) ((boolJoin_prim _ boolAnd_prim).comp ha hb)
    (Primrec.ite (Primrec.eq.comp ht (Primrec.const 5)) ((boolJoin_prim _ bool_or_prim).comp ha hb)
    (Primrec.ite (Primrec.eq.comp ht (Primrec.const 6)) ((boolJoin_prim _ bool_imp_prim).comp ha hb)
    (Primrec.ite (Primrec.eq.comp ht (Primrec.const 7)) (boolNeg_prim.comp hm)
      (Primrec.const boolFallback))))))))

theorem booleanStep_exact (r:BoxCode) (n:Nat) :
    booleanStep r ((List.range n).map (booleanData r))=booleanData r n := by
  simp only [booleanStep,List.length_map,List.length_range]
  rw [booleanData,decodeBoolean]
  by_cases h0:n.unpair.1=0
  · simp only [h0,if_pos,dif_pos]
    exact numericAtom_exact r false n.unpair.2
  · simp only [h0,if_neg,dif_neg]
    by_cases h1:n.unpair.1=1
    · simp only [h1,if_pos,dif_pos]
      exact numericAtom_exact r true n.unpair.2
    · simp only [h1,if_neg,dif_neg]
      by_cases h2:n.unpair.1=2
      · simp [h2,boolConstant,BooleanProbeExpr.support,boolEval]
      · simp only [h2,if_neg,dif_neg]
        by_cases h3:n.unpair.1=3
        · simp [h3,boolConstant,BooleanProbeExpr.support,boolEval]
        · simp only [h3,if_neg,dif_neg]
          by_cases h4:n.unpair.1=4
          · simp only [h4,if_pos,dif_pos]
            rw [rangeMap_getD _ _ _ _ (child1_lt (by omega)),rangeMap_getD _ _ _ _ (child2_lt (by omega))]
            simp [booleanData,boolJoin,BooleanProbeExpr.support,boolEval]
          · simp only [h4,if_neg,dif_neg]
            by_cases h5:n.unpair.1=5
            · simp only [h5,if_pos,dif_pos]
              rw [rangeMap_getD _ _ _ _ (child1_lt (by omega)),rangeMap_getD _ _ _ _ (child2_lt (by omega))]
              simp [booleanData,boolJoin,BooleanProbeExpr.support,boolEval]
            · simp only [h5,if_neg,dif_neg]
              by_cases h6:n.unpair.1=6
              · simp only [h6,if_pos,dif_pos]
                rw [rangeMap_getD _ _ _ _ (child1_lt (by omega)),rangeMap_getD _ _ _ _ (child2_lt (by omega))]
                simp [booleanData,boolJoin,BooleanProbeExpr.support,boolEval]
              · simp only [h6,if_neg,dif_neg]
                by_cases h7:n.unpair.1=7
                · simp only [h7,if_pos,dif_pos]
                  rw [rangeMap_getD _ _ _ _ (payload_lt (by omega))]
                  simp [booleanData,boolNeg,BooleanProbeExpr.support,boolEval]
                · simp [h7,boolFallback,BooleanProbeExpr.support,boolEval]

theorem booleanData_prim : Primrec₂ booleanData := by
  apply Primrec.nat_strong_rec booleanData (g:=fun r L=>some (booleanStep r L))
  · exact Primrec.option_some.comp booleanStep_prim
  · intro r n
    simp [booleanStep_exact]

#print axioms rawAtom_payload
#print axioms decodeBoolean_exact
#print axioms numericLess_prim
#print axioms numericLE_prim
#print axioms numericLess_exact
#print axioms numericLE_exact
#print axioms boolEval_exact
#print axioms numericAtom_exact
#print axioms numericAtom_prim
#print axioms bool_not_prim
#print axioms bool_or_prim
#print axioms bool_imp_prim
#print axioms boolJoin_prim
#print axioms boolNeg_prim
#print axioms booleanStep_prim
#print axioms booleanStep_exact
#print axioms booleanData_prim
end
end ATG.GuardedResourcePrograms
