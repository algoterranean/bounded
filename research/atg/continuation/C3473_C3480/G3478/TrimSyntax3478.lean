import FinalCook3470
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

namespace G3478
open G3470 ATG.TwoSorted ATG.TwoSorted.FullFormula
open PaperI.PrefixInternal PaperI.PrefixAcquire
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith

def trimTerm (l:NTerm) : NTerm→NTerm
  | .length i => if i=1 then l else .length i
  | .add a b => .add (trimTerm l a) (trimTerm l b)
  | .mul a b => .mul (trimTerm l a) (trimTerm l b)
  | t=>t

def liftT (t:NTerm) := renameTerm Nat.succ id t

def trimF (l b:NTerm) : Formula→Formula
  | .eq t u=>.eq (trimTerm l t) (trimTerm l u)
  | .le t u=>.le (trimTerm l t) (trimTerm l u)
  | .bit t j=>if j=1 then .and (V0.lt (trimTerm l t) b) (.bit (trimTerm l t) j)
                 else .bit (trimTerm l t) j
  | .not p=>.not (trimF l b p)
  | .and p q=>.and (trimF l b p) (trimF l b q)
  | .or p q=>.or (trimF l b p) (trimF l b q)
  | .implies p q=>.implies (trimF l b p) (trimF l b q)
  | .allLE t p=>.allLE (trimTerm l t) (trimF (liftT l) (liftT b) p)
  | .someLE t p=>.someLE (trimTerm l t) (trimF (liftT l) (liftT b) p)
  | p=>p

theorem trimTerm_exact (M:Model)(n:NEnv M)(s:SEnv M)(T Y:M.Str)(l:NTerm)
    (hl:evalTerm M n (replaceTrace M s T) l=M.length Y)(t:NTerm) :
    evalTerm M n (replaceTrace M s T) (trimTerm l t)=evalTerm M n (replaceTrace M s Y) t := by
  induction t with
  | length i=>by_cases h:i=1 <;> simp [trimTerm,h,evalTerm,replaceTrace,hl]
  | add t u ht hu=>simp [trimTerm,evalTerm,ht,hu]
  | mul t u ht hu=>simp [trimTerm,evalTerm,ht,hu]
  | zero | one | var=>rfl

theorem lift_eval (M:Model)(n:NEnv M)(s:SEnv M)(x:M.Num)(t:NTerm):
    evalTerm M (push x n) s (liftT t)=evalTerm M n s t := by
  rw [liftT,eval_renameTerm]
  rfl

theorem trimF_exact (M:Model)(s:SEnv M)(T Y:M.Str)(B:M.Num)
    (hb:∀j,M.bit j Y↔strict M j B∧M.bit j T)(p:Formula)(hp:NoSE p=true):
    ∀(n:NEnv M)(l b:NTerm),
    evalTerm M n (replaceTrace M s T) l=M.length Y→
    evalTerm M n (replaceTrace M s T) b=B→
    (Eval M n (replaceTrace M s T) (trimF l b p)↔Eval M n (replaceTrace M s Y) p) := by
  induction p with
  | falsum | truth=>intros;rfl
  | strEq i j=>simp [NoSE] at hp
  | eq t u=>intro n l b hl hb';simp [trimF,Eval,trimTerm_exact M n s T Y l hl]
  | le t u=>intro n l b hl hb';simp [trimF,Eval,trimTerm_exact M n s T Y l hl]
  | bit t i=>
    intro n l b hl hb'
    by_cases hi:i=1
    · subst i
      change ((M.le (evalTerm M n (replaceTrace M s T) (trimTerm l t)) (evalTerm M n (replaceTrace M s T) b) ∧
        evalTerm M n (replaceTrace M s T) (trimTerm l t)≠evalTerm M n (replaceTrace M s T) b)∧
        M.bit (evalTerm M n (replaceTrace M s T) (trimTerm l t)) T) ↔
        M.bit (evalTerm M n (replaceTrace M s Y) t) Y
      rw [trimTerm_exact M n s T Y l hl,hb']
      exact (hb _).symm
    · simp [trimF,hi,Eval,trimTerm_exact M n s T Y l hl,replaceTrace]
  | not p ih=>
    intro n l b hl hb'
    exact not_congr (ih hp n l b hl hb')
  | and p q ihp ihq =>
    intro n l b hl hb'
    simp only [NoSE,Bool.and_eq_true] at hp
    obtain ⟨hp,hq⟩:=hp
    exact and_congr (ihp hp n l b hl hb') (ihq hq n l b hl hb')
  | or p q ihp ihq =>
    intro n l b hl hb'
    simp only [NoSE,Bool.and_eq_true] at hp
    obtain ⟨hp,hq⟩:=hp
    exact or_congr (ihp hp n l b hl hb') (ihq hq n l b hl hb')
  | implies p q ihp ihq =>
    intro n l b hl hb'
    simp only [NoSE,Bool.and_eq_true] at hp
    obtain ⟨hp,hq⟩:=hp
    exact imp_congr (ihp hp n l b hl hb') (ihq hq n l b hl hb')
  | allLE t p ih =>
    intro n l b hl hb'
    change (∀x,M.le x (evalTerm M n (replaceTrace M s T) (trimTerm l t))→
      Eval M (push x n) (replaceTrace M s T) (trimF (liftT l) (liftT b) p)) ↔ _
    rw [trimTerm_exact M n s T Y l hl]
    exact forall_congr' (fun x=>imp_congr_right (fun _=>ih hp (push x n) _ _
       ((lift_eval M n _ x l).trans hl) ((lift_eval M n _ x b).trans hb')))
  | someLE t p ih =>
    intro n l b hl hb'
    change (∃x,M.le x (evalTerm M n (replaceTrace M s T) (trimTerm l t))∧
      Eval M (push x n) (replaceTrace M s T) (trimF (liftT l) (liftT b) p)) ↔ _
    rw [trimTerm_exact M n s T Y l hl]
    exact exists_congr (fun x=>and_congr_right (fun _=>ih hp (push x n) _ _
       ((lift_eval M n _ x l).trans hl) ((lift_eval M n _ x b).trans hb')))

theorem noSE_sub (p:Formula)(hs:NoSE p=true) : ∀ n s,NoSE (subBound n s p)=true := by
  induction p <;> intros <;> simp_all [NoSE,subBound]

#print axioms trimTerm_exact
#print axioms lift_eval
#print axioms trimF_exact
#print axioms noSE_sub
end G3478
