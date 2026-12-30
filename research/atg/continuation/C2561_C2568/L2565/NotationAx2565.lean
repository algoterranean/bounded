import BaseAx2565
namespace ATG.PAResearch.L2565
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549 ATG.PAResearch.L2557
open ATG.BinaryPVFormation ATG.BinaryPVFOL ATG.BinaryPVBaseAxioms ATG.BinaryPVOpenInduction ATG.BinaryPVDefiningAxioms
variable (A:Arithmetic.{0}) (P:ModelsPA A)
local notation "C0" => core_of_literal_PA A P
local notation "E" => expanded A C0
local notation "Q" => expanded_half A C0
local notation "B0" => actualBinary A P

include P in
theorem capBound (r b:A.α):leP A (capRun A r b) b := by
  classical
  unfold capRun
  by_cases h:leP A r b
  · rw [if_pos h];exact h
  · rw [if_neg h];exact zero_le A C0 _

theorem capExact (r b:A.α) (h:leP A r b):capRun A r b=r:=by
  classical
  simp [capRun,h]

theorem recBound {n:Nat} (g:LiteralFn A n) (h0 h1:LiteralFn A (n+2)) (b:LiteralFn A (n+1))
    (x:Fin n→A.α) (k:A.α):
    leP A (recRun A P g h0 h1 b x k) (b.run (fpush k x)) := by
  classical
  by_cases hk:k=A.zero
  · subst k; rw [recRun_zero];exact capBound A P _ _
  · rw [recRun_step A P _ _ _ _ _ _ hk];exact capBound A P _ _

include P in
theorem even_nonzero (k:A.α) (hk:k≠A.zero):A.mul (twoA A) k≠A.zero := by
  exact pos_ne_zero A C0 _ (positive_mul A C0 _ _ (succ_pos A C0 _) ((zero_or_pos A C0 _).resolve_left hk))

theorem recEven {n:Nat} (g:LiteralFn A n) (h0 h1:LiteralFn A (n+2)) (b:LiteralFn A (n+1))
    (x:Fin n→A.α) (k:A.α) (hk:k≠A.zero)
    (h:leP A (h0.run (fpush (recRun A P g h0 h1 b x k) (fpush k x))) (b.run (fpush (A.mul (twoA A) k) x))) :
    recRun A P g h0 h1 b x (A.mul (twoA A) k)=h0.run (fpush (recRun A P g h0 h1 b x k) (fpush k x)) := by
  classical
  have he:prependBit A k A.zero=A.mul (twoA A) k:= (C0).add0 _
  rw [←he] at h ⊢
  rw [recRun_step A P _ _ _ _ _ _ (he.symm ▸ even_nonzero A P k hk),
    prepend_half A P _ _ (Or.inl rfl),prepend_rem A P _ _ (Or.inl rfl),if_pos rfl]
  exact capExact A _ _ h

theorem recOdd {n:Nat} (g:LiteralFn A n) (h0 h1:LiteralFn A (n+2)) (b:LiteralFn A (n+1))
    (x:Fin n→A.α) (k:A.α)
    (h:leP A (h1.run (fpush (recRun A P g h0 h1 b x k) (fpush k x))) (b.run (fpush (A.succ (A.mul (twoA A) k)) x))) :
    recRun A P g h0 h1 b x (A.succ (A.mul (twoA A) k))=h1.run (fpush (recRun A P g h0 h1 b x k) (fpush k x)) := by
  classical
  have he:prependBit A k (oneA A)=A.succ (A.mul (twoA A) k):=add_one A C0 _
  rw [←he] at h ⊢
  rw [recRun_step A P _ _ _ _ _ _ (he.symm ▸ ((C0).noZero _)),
    prepend_half A P _ _ (Or.inr rfl),prepend_rem A P _ _ (Or.inr rfl),
    if_neg (show oneA A≠A.zero from (C0).noZero A.zero)]
  exact capExact A _ _ h

def xtail {n:Nat} (x:Fin (n+1)→A.α):Fin n→A.α:=fun i=>x i.succ

theorem val_appY {n:Nat} (f:Code (n+1)) (y:Term (n+1)) (x:Fin (n+1)→A.α):
    value B0 (appY f y) x=(formedCode A P f).run (fpush (value B0 y x) (xtail A x)) := by
  change (formedCode A P f).run _=_
  congr 1;funext j;cases j using Fin.cases <;> rfl

theorem val_appStep {n:Nat} (f:Code (n+2)) (u v:Term (n+1)) (x:Fin (n+1)→A.α):
    value B0 (appStep f u v) x=(formedCode A P f).run
      (fpush (value B0 u x) (fpush (value B0 v x) (xtail A x))) := by
  change (formedCode A P f).run _=_
  congr 1;funext j;cases j using Fin.cases with
  | zero=>rfl
  | succ j=>cases j using Fin.cases <;> rfl

theorem val_appBase {n:Nat} (f:Code n) (x:Fin (n+1)→A.α):
    value B0 (appBase f) x=(formedCode A P f).run (xtail A x):=rfl

theorem notation_push {n:Nat} (g:Code n) (h0 h1:Code (n+2)) (b:Code (n+1)) (x:Fin n→A.α) (y:A.α):
    (formedCode A P (.notation g h0 h1 b)).run (fpush y x)=
      recRun A P (formedCode A P g) (formedCode A P h0) (formedCode A P h1)
        (formedCode A P b) x y:=rfl

theorem term_actual {n:Nat} (t:Term n) (x:Fin n→A.α):Holds B0 x (embedOpen (termAxiom t)) := by
  change (formedTerm A P t).run x=value B0 t x
  exact (formed_term_value A P t x).symm

theorem notation_actual {n:Nat}(g:Code n)(h0 h1:Code (n+2))(b:Code (n+1))
    (p:OpenFormula (n+1))(hp:p∈notationAxioms g h0 h1 b)(x:Fin (n+1)→A.α):
    Holds B0 x (embedOpen p) := by
  simp only [notationAxioms,List.mem_cons,List.mem_nil_iff,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl
  all_goals simp only [embedOpen,Holds,val_appY A P,val_appStep A P,val_appBase A P,
    notation_push A P,yVar,val_var A P,val_z A P,val_two A P,val_mul A P,val_succ A P]
  · exact recBound A P _ _ _ _ _ _
  · intro h
    rw [recRun_zero]
    exact capExact A _ _ h
  · intro h
    exact recEven A P _ _ _ _ _ _ h.1 h.2
  · exact recOdd A P _ _ _ _ _ _

#print axioms term_actual
#print axioms notation_actual
end ATG.PAResearch.L2565
