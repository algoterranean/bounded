import GrammarVPVFormedField

/-! Concrete width decoder formed from capped unary doubling and
bounded search; exactly floor(log2 q)+1 for positive q. -/
namespace ATG.GrammarVPVFormedWidth
open ATG.GrammarVPVSorted ATG.GrammarVPVNamed ATG.GrammarVPVSchemes
open ATG.GrammarVPVFormation ATG.GrammarVPVLanguage ATG.GrammarVPVFormedPower
open ATG.GrammarVPVAxiomSchemas ATG.GrammarVPVFormedField
open ATG.GrammarRecords ATG.NonstandardStrings
noncomputable section
set_option maxHeartbeats 1500000

abbrev Arg : Fin 1→Ty := fun _=>Ty.num
abbrev Step := StepCtx Arg
abbrev Bit := prepend Step

def initial : Code 1 Arg Ty.str := .comp (cneg .falsum) .one

-- z, previous, y, cap
def doubling : Code 3 Step Ty.str :=
  .comp (clt (.var 0) (cplus (clen (.var 1)) (clen (.var 1)))) (.sizeVar 2)

def cappedPow : Code 2 (prepend Arg) Ty.str := .recursion initial doubling (.sizeVar 1)
def pow (cap y : Nat) : Str := (realizeCode cappedPow).run (extend (arg:=Arg) y ![cap])

theorem pow_zero (cap : Nat) : (pow cap 0).val.length=1 := by
  change (bits 1 (fun _=>¬False)).val.length=1
  apply canonical_prefix_length _ _
  intro z
  rw [bits_spec]
  tauto

theorem doubling_bit (cap y : Nat) (prev : Str) (z : Nat) :
    rawBit z ((realizeCode doubling).run (extendSort Ty.str prev (extend (arg:=Arg) y ![cap]))).val ↔
      z<min cap (2*prev.val.length) := by
  change rawBit z ((comp (predicate (realizeMatrix (clt (.var 0) (cplus (clen (.var 1)) (clen (.var 1))))))
    (Base.sizeVar 2).op).run (extendSort Ty.str prev (extend (arg:=Arg) y ![cap]))).val ↔ _
  rw [eq537]
  unfold predicate
  rw [sat_lt]
  change (z<cap ∧ z<prev.val.length+prev.val.length) ↔ _
  omega

theorem doubling_len (cap y : Nat) (prev : Str) :
    ((realizeCode doubling).run (extendSort Ty.str prev (extend (arg:=Arg) y ![cap]))).val.length=
      min cap (2*prev.val.length) :=
  canonical_prefix_length _ _ (doubling_bit cap y prev)

theorem pow_step (cap y : Nat) :
    (pow cap (y+1)).val.length=min cap (2*(pow cap y).val.length) := by
  have he := eq82 (realizeCode initial) (callH (realizeCode doubling)) (Base.sizeVar 1).op ![cap] y
  change pow cap (y+1)=truncate ((realizeCode doubling).run (extendSort Ty.str (pow cap y) (extend (arg:=Arg) y ![cap]))) cap at he
  rw [he,truncate_id _ _ (by rw [doubling_len]; exact Nat.min_le_left _ _),doubling_len]

theorem pow_correct (cap : Nat) (hc : 1≤cap) (y : Nat) :
    (pow cap y).val.length=min cap (2^y) := by
  induction y with
  | zero=>rw [pow_zero]; simp [Nat.min_eq_right hc]
  | succ y ih=>
    rw [pow_step,ih,show 2*min cap (2^y)=2*min cap (2^y)+0 by simp,
       saturated_step, Nat.add_zero,pow_succ,Nat.mul_comm]

def widthCode : Code 1 Arg Ty.num :=
  .mini (.equal (clen (.app cappedPow
    (fun i=>Fin.cases (motive:=fun i=>CTerm 2 (prepend Arg) (prepend Arg i))
      (.var 0) (fun _=>cplus (.var 1) oT) i))) (cplus (.var 1) oT))
    (.add (.sizeVar 0) (.add .one .one))

theorem widthCode_correct (q : Nat) (hq : 0<q) :
    (realizeCode widthCode).run ![q]=width q := by
  let p : Nat→Prop := fun y=>(pow (q+1) y).val.length=q+1
  have he : (realizeCode widthCode).run ![q]=least (q+2) p := by
    change least (q+(1+1)) _=_
    congr 1
    funext y
    apply propext
    unfold predicate
    change ((realizeCode cappedPow).run (fun i=>eval (extend (arg:=Arg) y ![q])
      (realizeTerm (Fin.cases (motive:=fun i=>CTerm 2 (prepend Arg) (prepend Arg i))
        (.var 0) (fun _=>cplus (.var 1) oT) i)))).val.length=q+1 ↔ _
    have ha : (fun i=>eval (extend (arg:=Arg) y ![q])
      (realizeTerm (Fin.cases (motive:=fun i=>CTerm 2 (prepend Arg) (prepend Arg i))
        (.var 0) (fun _=>cplus (.var 1) oT) i)))=extend (arg:=Arg) y ![q+1] := by
      funext i
      refine Fin.cases ?_ (fun j=>?_) i
      · rfl
      · have hj : j=0 := by omega
        subst j; rfl
    rw [ha]
    rfl
  rw [he]
  have hp (y : Nat) : p y↔q<2^y := by
    unfold p
    rw [pow_correct _ (by omega)]
    omega
  have hw := field_room q hq
  have hw2 : width q<q+2 := by
    unfold width
    have hh:=Nat.log2_le_self q
    omega
  have hmin : least (q+2) p≤width q := by
    by_contra hh
    exact (least_spec (q+2) p (width q)).2.2 (by omega) ((hp _).mpr hw)
  have hprop := (least_spec (q+2) p 0).2.1 (by omega)
  have hless := (hp _).mp hprop
  have hlower : width q≤least (q+2) p := by
    by_contra hh
    have hlog := ((Nat.log2_eq_iff (by omega : q≠0)).mp rfl).1
    have hpow := Nat.pow_le_pow_right (by decide : 0<2)
      (show least (q+2) p≤q.log2 by unfold width at hh; omega)
    omega
  exact Nat.le_antisymm hmin hlower

#print axioms pow_zero
#print axioms doubling_bit
#print axioms doubling_len
#print axioms pow_step
#print axioms pow_correct
#print axioms widthCode_correct
end
end ATG.GrammarVPVFormedWidth
