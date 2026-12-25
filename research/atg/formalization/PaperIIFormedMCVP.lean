import GrammarVPVFormedCYK
import MonotoneTV0

/-! Genuine intrinsic CN formation code for the exact literal
Cook--Nguyen Def.8.43 monotone layered evaluation oracle. One recursion
over depth accumulates all genuine prior rows with a fixed polynomial
pair-address bound. The arbitrary input edge/gate strings are read
literally, including vacuous conjunctions. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace ATG.PaperII.FormedMCVP
open ATG.GrammarVPVSorted ATG.GrammarVPVNamed ATG.GrammarVPVLanguage ATG.GrammarVPVFormation ATG.GrammarVPVSchemes
open ATG.GrammarVPVFormedPower ATG.GrammarVPVBoundedCompiler ATG.GrammarVPVAxiomSchemas
open ATG.GrammarVPVFormedCYK (bEq bLt bBit suc pair pairBase pairBase_value bEq_sat bBit_sat trunc_identity)
open ATG.CanonicalStrings ATG.NonstandardStrings ATG.MonotoneTV0
noncomputable section

abbrev Arg : Fin 5→Ty := ![Ty.num,Ty.num,Ty.str,Ty.str,Ty.str]
abbrev InitBit:=prepend Arg
abbrev InitX:=prepend InitBit
abbrev Step:=StepCtx Arg
abbrev Bit:=prepend Step
abbrev X:=prepend Bit
abbrev UCtx:=prepend X

def cap {k:Nat}{ctx:Fin k→Ty}(g d:Base ctx):Base ctx:=.add (pairBase d g) .one
theorem cap_value {k:Nat}{ctx:Fin k→Ty}(g d:Base ctx)(x:Env ctx):
    (cap g d).op.run x=pairN (d.op.run x) (g.op.run x)+1:=rfl

def args (g d:Nat)(E G I:Str):Env Arg:=ATG.GrammarVPVFormedCYK.args g d E G I

-- InitBit [k,g,d,E,G,I]; InitX [x,k,g,d,E,G,I].
def initPredicate:BFormula InitBit:=
  .ex (.sizeVar 1) (.and (bEq (.var 1) (pair zT (.var 0))) (bBit (.var 0) (.var 6)))
def baseCode:Code 5 Arg .str:=bcomp initPredicate (cap (.sizeVar 0) (.sizeVar 1))

-- Bit [k,C,i,g,d,E,G,I]; X [x,k,C,i,g,d,E,G,I];
-- UCtx [u,x,k,C,i,g,d,E,G,I]. Pair addresses exactly as Def.8.43.
def edge:BFormula UCtx:=bBit (pair (pair (.var 4) (.var 0)) (.var 1)) (.var 7)
def oldGate:BFormula UCtx:=bBit (pair (.var 4) (.var 0)) (.var 3)
def isAnd:BFormula X:=bBit (pair (suc (.var 3)) (.var 0)) (.var 7)
def nextValue:BFormula X:=BFormula.or
  (.and isAnd (BFormula.all (.sizeVar 4) (BFormula.or (.neg edge) oldGate)))
  (.and (.neg isAnd) (.ex (.sizeVar 4) (.and edge oldGate)))
def stepPredicate:BFormula Bit:=BFormula.or (bBit (.var 0) (.var 1))
  (.ex (.sizeVar 3) (.and (bEq (.var 1) (pair (suc (.var 3)) (.var 0))) nextValue))
def stepCode:Code 7 Step .str:=bcomp stepPredicate (cap (.sizeVar 2) (.sizeVar 3))
def recCode:Code 6 (prepend Arg) .str:=.recursion baseCode stepCode (cap (.sizeVar 1) (.sizeVar 2))
def run (g d:Nat)(E G I:Str)(i:Nat):Str:=(realizeCode recCode).run (extend i (args g d E G I))

def gateNext (g:Nat)(E G C:Str)(i x:Nat):Prop:=
  (rawBit (pairN (i+1) x) G.val ∧
    ∀ u < g,rawBit (pairN (pairN i u) x) E.val → rawBit (pairN i u) C.val) ∨
  (¬rawBit (pairN (i+1) x) G.val ∧
    ∃ u < g,rawBit (pairN (pairN i u) x) E.val∧rawBit (pairN i u) C.val)

theorem init_predicate (g d k:Nat)(E G I:Str):
    bsat (extend k (args g d E G I)) initPredicate↔
      ∃ x < g,k=pairN 0 x∧rawBit x I.val:=by
  simp only [initPredicate,bsat,bEq_sat,bBit_sat]
  rfl

theorem next_predicate (g d i k:Nat)(E G I C:Str):
    bsat (extend k (extendSort Ty.str C (extend i (args g d E G I)))) stepPredicate↔
      rawBit k C.val∨∃ x < g,k=pairN (i+1) x∧gateNext g E G C i x:=by
  simp only [stepPredicate,edge,oldGate,isAnd,nextValue,bsat_or,bsat_all,bsat,bEq_sat,bBit_sat]
  change (rawBit k C.val∨∃ x < g,k=pairN (i+1) x∧
    ((rawBit (pairN (i+1) x) G.val∧
      ∀ u < g,¬rawBit (pairN (pairN i u) x) E.val∨rawBit (pairN i u) C.val)∨
      (¬rawBit (pairN (i+1) x) G.val∧
      ∃ u < g,rawBit (pairN (pairN i u) x) E.val∧rawBit (pairN i u) C.val)))↔_
  unfold gateNext
  apply or_congr_right
  apply exists_congr
  intro x
  apply and_congr_right
  intro hx
  apply and_congr_right
  intro hK
  apply or_congr_left
  apply and_congr_right
  intro hG
  constructor
  · intro h u hu he
    exact (h u hu).resolve_left (fun hn=>hn he)
  · intro h u hu
    by_cases he:rawBit (pairN (pairN i u) x) E.val
    · exact Or.inr (h u hu he)
    · exact Or.inl he

theorem base_bit (g d k:Nat)(E G I:Str):
    rawBit k (run g d E G I 0).val↔
      k < pairN d g+1∧∃ x < g,k=pairN 0 x∧rawBit x I.val:=by
  change rawBit k ((realizeCode baseCode).run (args g d E G I)).val↔_
  rw [baseCode,bcomp_bit,cap_value,init_predicate]
  rfl

theorem step_bit (g d i k:Nat)(E G I C:Str):
    rawBit k ((realizeCode stepCode).run (extendSort Ty.str C (extend i (args g d E G I)))).val↔
      k < pairN d g+1∧(rawBit k C.val∨∃ x < g,k=pairN (i+1) x∧gateNext g E G C i x):=by
  rw [stepCode,bcomp_bit,cap_value,next_predicate]
  rfl

theorem step_length (g d i:Nat)(E G I C:Str):
    ((realizeCode stepCode).run (extendSort Ty.str C (extend i (args g d E G I)))).val.length≤pairN d g+1:=
  bcomp_length _ _ _

theorem run_succ (g d i:Nat)(E G I:Str):
    run g d E G I (i+1)=(realizeCode stepCode).run (extendSort Ty.str (run g d E G I i) (extend i (args g d E G I))):=by
  have he:=eq82 (realizeCode baseCode) (callH (realizeCode stepCode))
    (cap (.sizeVar 1) (.sizeVar 2)).op (args g d E G I) i
  change run g d E G I (i+1)=truncate
    ((realizeCode stepCode).run (extendSort Ty.str (run g d E G I i) (extend i (args g d E G I))))
    ((cap (.sizeVar 1) (.sizeVar 2)).op.run (extend i (args g d E G I))) at he
  rw [cap_value] at he
  exact he.trans (trunc_identity _ _ (step_length _ _ _ _ _ _ _))

theorem run_length (g d i:Nat)(E G I:Str):(run g d E G I i).val.length≤pairN d g+1:=by
  cases i with
  | zero=>
    change ((realizeCode baseCode).run (args g d E G I)).val.length≤pairN d g+1
    exact bcomp_length _ _ _
  | succ i=>rw [run_succ];exact step_length _ _ _ _ _ _ _

theorem run_bit_exact (g d i:Nat)(E G I:Str)(hi:i ≤ d)(k:Nat):
    rawBit k (run g d E G I i).val↔
      ∃ z ≤ i,∃ x < g,k=pairN z x∧gateValue g E.val G.val I.val z x:=by
  induction i generalizing k with
  | zero=>
    rw [base_bit]
    constructor
    · rintro ⟨_,x,hx,hK,hV⟩
      exact ⟨0,by omega,x,hx,hK,hV⟩
    · rintro ⟨z,hz,x,hx,hK,hV⟩
      have hz0:z=0:=by omega
      subst z
      refine ⟨?_,x,hx,hK,hV⟩
      rw [hK]
      have hb:=pair_monotone (Nat.zero_le d) hx.le
      omega
  | succ i ih=>
    have hi':i ≤ d:=by omega
    have old:=ih hi'
    let C:=run g d E G I i
    have hV (u:Nat)(hu:u < g):rawBit (pairN i u) C.val↔gateValue g E.val G.val I.val i u:=by
      rw [old]
      constructor
      · rintro ⟨z,hz,x,hx,hK,h⟩
        obtain ⟨e1,e2⟩:=pair_injective hK
        subst z;subst x;exact h
      · intro h
        exact ⟨i,le_rfl,u,hu,rfl,h⟩
    have hNext (x:Nat):gateNext g E G C i x↔gateValue g E.val G.val I.val (i+1) x:=by
      unfold gateNext gateValue
      constructor
      · rintro (⟨hg,ha⟩|⟨hg,u,hu,he,hb⟩)
        · exact Or.inl ⟨hg,fun u hu he=>(hV u hu).mp (ha u hu he)⟩
        · exact Or.inr ⟨hg,u,hu,he,(hV u hu).mp hb⟩
      · rintro (⟨hg,ha⟩|⟨hg,u,hu,he,hb⟩)
        · exact Or.inl ⟨hg,fun u hu he=>(hV u hu).mpr (ha u hu he)⟩
        · exact Or.inr ⟨hg,u,hu,he,(hV u hu).mpr hb⟩
    rw [run_succ,step_bit]
    constructor
    · rintro ⟨_,hOld|⟨x,hx,hK,hG⟩⟩
      · obtain ⟨z,hz,x,hx,hK,hV⟩:=(old k).mp hOld
        exact ⟨z,by omega,x,hx,hK,hV⟩
      · exact ⟨i+1,le_rfl,x,hx,hK,(hNext x).mp hG⟩
    · rintro ⟨z,hz,x,hx,hK,hG⟩
      have hCap:k < pairN d g+1:=by
        rw [hK]
        have hb:=pair_monotone (by omega:z ≤ d) hx.le
        omega
      refine ⟨hCap,?_⟩
      by_cases hLast:z=i+1
      · subst z
        exact Or.inr ⟨x,hx,hK,(hNext x).mpr hG⟩
      · exact Or.inl ((old k).mpr ⟨z,by omega,x,hx,hK,hG⟩)

theorem run_table (g d:Nat)(E G I:Str):
    (run g d E G I d).val=trim (table g d E.val G.val I.val):=by
  apply canon_ext (run g d E G I d).property (trim_canon _)
  intro k
  rw [run_bit_exact _ _ _ _ _ _ le_rfl,trim_bit]
  classical
  unfold rawBit table
  rw [List.getElem?_ofFn]
  by_cases hk:k < pairN d g+1
  · simp [hk]
  · rw [dif_neg hk,Option.getD_none,Bool.false_eq_true,iff_false]
    rintro ⟨z,hz,x,hx,rfl,_⟩
    have hb:=pair_monotone hz hx.le
    omega

#print axioms cap_value
#print axioms init_predicate
#print axioms next_predicate
#print axioms base_bit
#print axioms step_bit
#print axioms step_length
#print axioms run_succ
#print axioms run_length
#print axioms run_bit_exact
#print axioms run_table
end
end ATG.PaperII.FormedMCVP
