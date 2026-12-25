import LiteralHenkinModel

set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
namespace ATG.TwoSorted
open FullFormula
namespace HenkinState
variable {T : Theory} (S : HenkinState T)

theorem numEnv_push_mk (a : NSub) (t : NTerm) :
    push (Quotient.mk S.numSetoid t) (S.numEnv a)=S.numEnv (push t a) := S.numEnv_push a t

theorem strEnv_push_mk (b : SSub) (i : Nat) :
    push (Quotient.mk S.strSetoid i) (S.strEnv b)=S.strEnv (push i b) := S.strEnv_push b i

theorem boundedInstN (p : Formula) (a : NSub) (b : SSub) (t : NTerm) :
    instN (expand (subBound (liftNN a) b p)) t=expand (subBound (push t a) b p) := by
  rw [←subst_expand,instN_subst_lift,subst_expand]

theorem boundAllInst (t : NTerm) (p : Formula) (a : NSub) (b : SSub) (u : NTerm) :
    instN (.implies (.bounded (.le (.var 0) (renameTerm Nat.succ id (subTerm a b t))))
      (expand (subBound (liftNN a) b p))) u =
      .implies (leAt u (subTerm a b t)) (expand (subBound (push u a) b p)) := by
  change FullFormula.implies _ (instN (expand (subBound (liftNN a) b p)) u) = _
  rw [boundedInstN]
  simp [instN,subst,subBound,subTerm,leAt,push,id,undo_liftTermN]

theorem boundSomeInst (t : NTerm) (p : Formula) (a : NSub) (b : SSub) (u : NTerm) :
    instN (.and (.bounded (.le (.var 0) (renameTerm Nat.succ id (subTerm a b t))))
      (expand (subBound (liftNN a) b p))) u =
      .and (leAt u (subTerm a b t)) (expand (subBound (push u a) b p)) := by
  change FullFormula.and _ (instN (expand (subBound (liftNN a) b p)) u) = _
  rw [boundedInstN]
  simp [instN,subst,subBound,subTerm,leAt,push,id,undo_liftTermN]

theorem bounded_truth (p : Formula) : ∀ (a : NSub) (b : SSub),
    Eval S.model (S.numEnv a) (S.strEnv b) p ↔ S.has (.bounded (subBound a b p)) := by
  induction p with
  | falsum=>intro a b; simp [Eval,subBound,S.bounded_iff,expand,S.not_false]
  | truth=>intro a b; simp [Eval,subBound,S.bounded_iff,expand,S.truth]
  | eq x y=>
    intro a b
    simp only [Eval,subBound,S.term_realize,S.mkN_eq]
    rfl
  | strEq i j=>
    intro a b
    change S.mkS (b i)=S.mkS (b j) ↔ S.sEq (b i) (b j)
    exact S.mkS_eq _ _
  | le x y=>
    intro a b
    simp only [Eval,subBound,S.term_realize]
    rfl
  | bit t i=>
    intro a b
    simp only [Eval,subBound,S.term_realize]
    rfl
  | not p ih=>
    intro a b
    rw [subBound,S.bounded_iff]
    simp only [expand,S.not_iff,Eval,ih,S.bounded_iff]
  | and p q ih jh =>
    intro a b; rw [subBound,S.bounded_iff]
    simp only [expand,S.and_iff,Eval,ih,jh,S.bounded_iff]
  | or p q ih jh =>
    intro a b; rw [subBound,S.bounded_iff]
    simp only [expand,S.or_iff,Eval,ih,jh,S.bounded_iff]
  | implies p q ih jh =>
    intro a b; rw [subBound,S.bounded_iff]
    simp only [expand,S.imp_iff,Eval,ih,jh,S.bounded_iff]
  | allLE t p ih=>
    intro a b
    rw [subBound,S.bounded_iff]
    simp only [expand,S.allN_iff]
    change (∀ x:S.model.Num,S.model.le x (evalTerm S.model (S.numEnv a) (S.strEnv b) t) →
      Eval S.model (push x (S.numEnv a)) (S.strEnv b) p) ↔ _
    rw [S.term_realize]
    constructor
    · intro h x
      have hh:=h (S.mkN x)
      rw [S.numEnv_push,ih] at hh
      simpa only [boundAllInst,S.imp_iff,S.bounded_iff] using hh
    · intro h x
      refine Quotient.inductionOn x (fun u=>?_)
      have hh:=h u
      rw [S.numEnv_push_mk,ih]
      simpa only [boundAllInst,S.imp_iff,S.bounded_iff] using hh
  | someLE t p ih=>
    intro a b
    rw [subBound,S.bounded_iff]
    simp only [expand,S.someN_iff]
    change (∃ x:S.model.Num,S.model.le x (evalTerm S.model (S.numEnv a) (S.strEnv b) t) ∧
      Eval S.model (push x (S.numEnv a)) (S.strEnv b) p) ↔ _
    rw [S.term_realize]
    constructor
    · rintro ⟨x,hx⟩
      revert hx
      refine Quotient.inductionOn x (fun u hu=>?_)
      refine ⟨u,?_⟩
      rw [S.numEnv_push_mk,ih] at hu
      simpa only [boundSomeInst,S.and_iff,S.bounded_iff] using hu
    · rintro ⟨u,hu⟩
      refine ⟨S.mkN u,?_⟩
      rw [S.numEnv_push,ih]
      simpa only [boundSomeInst,S.and_iff,S.bounded_iff] using hu

theorem full_truth (p : FullFormula) : ∀ (a : NSub) (b : SSub),
    Holds S.model (S.numEnv a) (S.strEnv b) p ↔ S.has (subst a b p) := by
  induction p with
  | bounded p=>exact S.bounded_truth p
  | falsum=>intro a b; simp [Holds,subst,S.not_false]
  | truth=>intro a b; simp [Holds,subst,S.truth]
  | not p ih=>intro a b; simp [Holds,subst,ih,S.not_iff]
  | and p q ih jh=>intro a b; simp [Holds,subst,ih,jh,S.and_iff]
  | or p q ih jh=>intro a b; simp [Holds,subst,ih,jh,S.or_iff]
  | implies p q ih jh=>intro a b; simp [Holds,subst,ih,jh,S.imp_iff]
  | allN p ih=>
    intro a b
    simp only [Holds,subst,S.allN_iff]
    constructor
    · intro h t
      rw [instN_subst_lift]
      exact (ih _ _).mp (by simpa only [S.numEnv_push] using h (S.mkN t))
    · intro h x
      refine Quotient.inductionOn x (fun u=>?_)
      rw [S.numEnv_push_mk,ih]
      exact (instN_subst_lift p a b u) ▸ h u
  | someN p ih=>
    intro a b
    simp only [Holds,subst,S.someN_iff]
    constructor
    · rintro ⟨x,hx⟩; revert hx
      refine Quotient.inductionOn x (fun t ht=>?_)
      refine ⟨t,?_⟩
      rw [instN_subst_lift]
      exact (ih _ _).mp (by simpa only [S.numEnv_push_mk] using ht)
    · rintro ⟨t,ht⟩
      refine ⟨S.mkN t,?_⟩
      rw [S.numEnv_push,ih]
      exact (instN_subst_lift p a b t) ▸ ht
  | allS p ih=>
    intro a b
    simp only [Holds,subst,S.allS_iff]
    constructor
    · intro h i
      rw [instS_subst_lift]
      exact (ih _ _).mp (by simpa only [S.strEnv_push] using h (S.mkS i))
    · intro h x
      refine Quotient.inductionOn x (fun i=>?_)
      rw [S.strEnv_push_mk,ih]
      exact (instS_subst_lift p a b i) ▸ h i
  | someS p ih=>
    intro a b
    simp only [Holds,subst,S.someS_iff]
    constructor
    · rintro ⟨x,hx⟩; revert hx
      refine Quotient.inductionOn x (fun i hi=>?_)
      refine ⟨i,?_⟩
      rw [instS_subst_lift]
      exact (ih _ _).mp (by simpa only [S.strEnv_push_mk] using hi)
    · rintro ⟨i,hi⟩
      refine ⟨S.mkS i,?_⟩
      rw [S.strEnv_push,ih]
      exact (instS_subst_lift p a b i) ▸ hi

end HenkinState
end ATG.TwoSorted
#print axioms ATG.TwoSorted.HenkinState.bounded_truth
#print axioms ATG.TwoSorted.HenkinState.full_truth
