import CheckHelpers
namespace G2436
open ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVBoundedInduction
open ATG.BinaryPVFOL ATG.BinaryPVProof ATG.BinaryPVSelect ATG.BinaryPVCompare
open ATG.NativeSharpCode2428 G2428
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

def CheckSpec (A : G2420.Normal H n) (q : Term (n+1)) : Prop :=
 ∀ x w,evalTerm q (push w x)=boolNum (A.check x w=true)

theorem boolNum_congr {p q : Prop} (h : p↔q) : boolNum p=boolNum q := by rw [propext h]

def rowCheck {n} (M clock : Term n) (W : Term (n+1)) (q : Term (n+2)) : Term (n+2) :=
 let B := liftTerm (liftTerm M)
 let T := liftTerm (liftTerm clock)
 let w := digitTerm B (.var 1) (.var 0) T
 let input : Fin n→Term (n+2) := fun j=>.var j.succ.succ
 let inst := substTerm (Fin.cases (.var 0) input) W
 andT (ltT w inst) (argsTwo w (.var 0) input q)

theorem rowCheck_exact {H : G2420.Hull} {n} (M clock : Term n)
 (A : G2420.Normal H (n+1)) (W : Term (n+1)) (q : Term (n+2))
 (hW : ∀ x,evalTerm W x=A.bound.run x) (hq : CheckSpec A q)
 (x : Args n) (z i : Nat) (hi : i<G2420.bits (evalTerm clock x)) :
 evalTerm (rowCheck M clock W q) (push i (push z x))=boolNum
   (G2420.digit (evalTerm M x) z i < A.bound.run (push i x) ∧
    A.check (push i x) (G2420.digit (evalTerm M x) z i)=true) := by
 unfold rowCheck
 let B:=liftTerm (liftTerm M)
 let T:=liftTerm (liftTerm clock)
 let w:=digitTerm B (.var 1) (.var 0) T
 let input : Fin n→Term (n+2) := fun j=>.var j.succ.succ
 have hw : evalTerm w (push i (push z x))=G2420.digit (evalTerm M x) z i := by
   rw [digitTerm_exact]
   · simp only [B,lift_exact]
     rfl
   · change i≤G2420.bits (evalTerm T (push i (push z x)))
     simp only [T,lift_exact]
     exact hi.le
 apply andTerm_exact
 · rw [lt_exact,hw,eval_subst]
   have he:(fun j=>evalTerm (Fin.cases (.var 0) input j) (push i (push z x)))=push i x := by
     funext j
     cases j using Fin.cases <;>rfl
   rw [he,hW]
 · rw [argsTwo_exact,hw]
   exact hq (push i x) _

theorem pack_rows_formed {H : G2420.Hull} {n} (M clock : Term n)
 (A : G2420.Normal H (n+1)) (W : Term (n+1)) (q : Term (n+2))
 (hW : ∀ x,evalTerm W x=A.bound.run x) (hq : CheckSpec A q) :
 ∃ r : Term (n+1),∀ x z, evalTerm r (push z x)=boolNum
 (∀ i<G2420.bits (evalTerm clock x),
    G2420.digit (evalTerm M x) z i<A.bound.run (push i x) ∧
    A.check (push i x) (G2420.digit (evalTerm M x) z i)=true) := by
 refine ⟨allT (liftTerm clock) (rowCheck M clock W q),fun x z=>?_⟩
 rw [←lift_exact clock x z]
 apply allTerm_exact
 intro i hi
 rw [lift_exact] at hi
 exact rowCheck_exact M clock A W q hW hq x z i hi

/-- Every normalized Boolean matrix is a real formed function, not an
unrestricted externally named predicate. This covers nested sharp forall
using the actual bounded search code and paid digit extraction. -/
theorem normal_check_formed {H : G2420.Hull} {B : Bridge H} (o : G2420.ArithOps H)
 {n} {p : BForm n} {a : G2420.Sigma H n} (h : Translated B p a) :
 ∃ q : Term (n+1),CheckSpec (a.normal o) q := by
 induction h with
 | sharp hp =>
   obtain ⟨s,hs⟩:=sharpCode_surj hp
   refine ⟨liftTerm (sharpTest s),fun x w=>?_⟩
   rw [lift_exact,sharpTest_exact,hs]
   apply boolNum_congr
   exact ((B.chosenSharp_syntax hp).standard x).trans ((B.chosenSharp hp).check_correct x).symm
 | @and n p q a b h j ih ij =>
   obtain ⟨u,hu⟩:=ih
   obtain ⟨v,hv⟩:=ij
   obtain ⟨A,hA⟩:=normal_bound_formed o h
   obtain ⟨C,hC⟩:=normal_bound_formed o j
   let lo := modTerm (.var 0) (liftTerm A)
   let hi := divTerm (.var 0) (liftTerm A)
   refine ⟨andT (andT (andT (ltT lo (liftTerm A)) (argReplace lo u))
     (ltT hi (liftTerm C))) (argReplace hi v),fun x w=>?_⟩
   have hlo : evalTerm lo (push w x)=w%(a.normal o).bound.run x := by
     rw [modTerm_exact,lift_exact,hA];rfl
   have hhi : evalTerm hi (push w x)=w/(a.normal o).bound.run x := by
     rw [divTerm_exact,lift_exact,hA];rfl
   simp only [G2420.Sigma.normal,G2420.Normal.andN,Bool.and_eq_true,decide_eq_true_eq]
   apply andTerm_exact
   · apply andTerm_exact
     · apply andTerm_exact
       · rw [lt_exact,hlo,lift_exact,hA]
       · rw [argReplace_exact,hlo,hu]
     · rw [lt_exact,hhi,lift_exact,hC]
   · rw [argReplace_exact,hhi,hv]
 | @or n p q a b h j ih ij =>
   obtain ⟨u,hu⟩:=ih
   obtain ⟨v,hv⟩:=ij
   obtain ⟨A,hA⟩:=normal_bound_formed o h
   refine ⟨chooseT (ltT (.var 0) (liftTerm A)) u
     (argReplace (subTerm (.var 0) (liftTerm A)) v),fun x w=>?_⟩
   rw [chooseTerm_exact,lt_exact,lift_exact,hA,hu,argReplace_exact,subTerm_exact,lift_exact,hA,hv]
   change (if boolNum (w<(a.normal o).bound.run x)=0
      then boolNum ((b.normal o).check x (w-(a.normal o).bound.run x)=true)
      else boolNum ((a.normal o).check x w=true))=_
   simp only [G2420.Sigma.normal,G2420.Normal.orN]
   by_cases hh:w<(a.normal o).bound.run x <;> simp [boolNum_if,hh]
 | @someLE n t M p a h ih =>
   obtain ⟨u,hu⟩:=ih
   obtain ⟨A,hA⟩:=normal_bound_formed o h
   let lo := modTerm (.var 0) (liftTerm (succ t))
   let hi := divTerm (.var 0) (liftTerm (succ t))
   let input : Fin n→Term (n+1) := fun j=>.var j.succ
   let bound := substTerm (Fin.cases lo input) A
   refine ⟨andT (andT (leT lo (liftTerm t)) (ltT hi bound))
      (argsTwo hi lo input u),fun x w=>?_⟩
   have hlo : evalTerm lo (push w x)=w%(evalTerm t x+1) := by
     rw [modTerm_exact,lift_exact];rfl
   have hhi : evalTerm hi (push w x)=w/(evalTerm t x+1) := by
     rw [divTerm_exact,lift_exact];rfl
   simp only [G2420.Sigma.normal,G2420.Normal.existsN,G2428.Bridge.t,Bool.and_eq_true,decide_eq_true_eq]
   apply andTerm_exact
   · apply andTerm_exact
     · rw [leTerm_exact,hlo,lift_exact]
     · rw [lt_exact,hhi]
       dsimp only [bound]
       rw [eval_subst]
       have he:(fun j=>evalTerm (Fin.cases lo input j) (push w x))=push (w%(evalTerm t x+1)) x := by
         funext j;cases j using Fin.cases
         · exact hlo
         · rfl
       rw [he,hA]
       congr 1
   · rw [argsTwo_exact,hhi,hlo]
     exact hu _ _
 | @allLen n t M p a h ih =>
   obtain ⟨u,hu⟩:=ih
   obtain ⟨A,hA⟩:=normal_bound_formed o h
   let clock:=succ (mul (numTerm 2) t)
   obtain ⟨r,hr⟩:=pack_rows_formed M clock (a.normal o) A u hA hu
   refine ⟨r,fun x w=>?_⟩
   rw [hr]
   apply boolNum_congr
   simp only [G2420.Sigma.normal,G2420.Normal.allN,G2420.Term.inclusive,G2420.Term.addOne,
      G2420.Term.prod,G2420.Term.const,G2428.Bridge.t,List.all_eq_true,List.mem_range,
      Bool.and_eq_true,decide_eq_true_eq]
   rfl

/-- Complete native bounded certificate check, in original parameter order
with numeric witness first. -/
theorem bounded_normal_check {H : G2420.Hull} {B : Bridge H} (o : G2420.ArithOps H)
 {n} {p : BForm n} {a : G2420.Sigma H n} (h : Translated B p a) :
 ∃ W : Term n,∃ q : Term (n+1), (∀ x,evalTerm W x=(a.normal o).bound.run x) ∧
   ∀ x w,evalTerm q (push w x)=boolNum
     (w<evalTerm W x ∧ (a.normal o).check x w=true) := by
 obtain ⟨W,hW⟩:=normal_bound_formed o h
 obtain ⟨q,hq⟩:=normal_check_formed o h
 refine ⟨W,andT (ltT (.var 0) (liftTerm W)) q,hW,fun x w=>?_⟩
 apply andTerm_exact
 · rw [lt_exact,lift_exact];rfl
 · exact hq _ _

#print axioms rowCheck_exact
#print axioms pack_rows_formed
#print axioms normal_check_formed
#print axioms bounded_normal_check
end
end G2436
