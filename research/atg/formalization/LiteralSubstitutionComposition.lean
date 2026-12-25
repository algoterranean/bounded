import GuardedClosedShift

namespace ATG.TwoSorted
open FullFormula

/-- Literal two-sort simultaneous substitution composition. -/
theorem subTerm_id (t : NTerm) : subTerm NTerm.var id t=t := by
  induction t <;> simp_all [subTerm,id]

theorem subTerm_rename (f g : Nat→Nat) (t : NTerm) :
    subTerm (fun i=>NTerm.var (f i)) g t=renameTerm f g t := by
  induction t <;> simp_all [subTerm,renameTerm]

def compN (a : NSub) (b : SSub) (c : NSub) : NSub :=
  fun i=>subTerm a b (c i)
def compS (b d : SSub) : SSub := b ∘ d

theorem subTerm_comp (a c : NSub) (b d : SSub) (t : NTerm) :
    subTerm a b (subTerm c d t)=subTerm (compN a b c) (compS b d) t := by
  induction t <;> simp_all [subTerm,compN,compS,Function.comp_def]

theorem subTerm_liftN (a : NSub) (b : SSub) (t : NTerm) :
    subTerm (liftNN a) b (renameTerm Nat.succ id t)=
      renameTerm Nat.succ id (subTerm a b t) := by
  induction t <;> simp_all [subTerm,renameTerm,liftNN,id]

theorem subTerm_liftS (a : NSub) (b : SSub) (t : NTerm) :
    subTerm (liftSN a) (liftSS b) (renameTerm id Nat.succ t)=
      renameTerm id Nat.succ (subTerm a b t) := by
  induction t <;> simp_all [subTerm,renameTerm,liftSN,liftSS,id]

theorem compN_liftN (a c : NSub) (b : SSub) :
    compN (liftNN a) b (liftNN c)=liftNN (compN a b c) := by
  funext i
  cases i with
  | zero=>rfl
  | succ i=>exact subTerm_liftN a b (c i)

theorem compN_liftS (a c : NSub) (b : SSub) :
    compN (liftSN a) (liftSS b) (liftSN c)=liftSN (compN a b c) := by
  funext i
  exact subTerm_liftS a b (c i)

theorem compS_liftS (b d : SSub) :
    compS (liftSS b) (liftSS d)=liftSS (compS b d) := by
  funext i
  cases i <;> rfl

theorem subBound_comp (p : Formula) : ∀ (a c : NSub) (b d : SSub),
    subBound a b (subBound c d p)=subBound (compN a b c) (compS b d) p := by
  induction p with
  | falsum | truth | eq | strEq | le | bit =>
    intros; simp [subBound,subTerm_comp,compS,Function.comp_def]
  | not p ih => intros; simp [subBound,ih]
  | and p q ih jq | or p q ih jq | implies p q ih jq =>
    intros; simp [subBound,ih,jq]
  | allLE t p ih | someLE t p ih =>
    intros; simp [subBound,subTerm_comp,ih,compN_liftN]

theorem subst_comp (p : FullFormula) : ∀ (a c : NSub) (b d : SSub),
    subst a b (subst c d p)=subst (compN a b c) (compS b d) p := by
  induction p with
  | bounded p => intros; simp [subst,subBound_comp]
  | falsum | truth => intros; rfl
  | not p ih => intros; simp [subst,ih]
  | and p q ih jq | or p q ih jq | implies p q ih jq =>
    intros; simp [subst,ih,jq]
  | allN p ih | someN p ih => intros; simp [subst,ih,compN_liftN]
  | allS p ih | someS p ih => intros; simp [subst,ih,compN_liftS,compS_liftS]

theorem subBound_id (p : Formula) : subBound NTerm.var id p=p := by
  induction p <;> simp_all [subBound,subTerm_id,ATG.GuardedResourcePrograms.liftNN_id,id]

theorem subst_id (p : FullFormula) : subst NTerm.var id p=p := by
  induction p <;> simp_all [subst,subBound_id,ATG.GuardedResourcePrograms.liftNN_id,
    ATG.GuardedResourcePrograms.liftSN_id,ATG.GuardedResourcePrograms.liftSS_id]

theorem compSub_weakN (a : NSub) (b : SSub) (p : FullFormula) :
    subst (liftNN a) b (weakN p)=weakN (subst a b p) := by
  unfold weakN
  rw [subst_comp,subst_comp]
  congr 1
  funext i
  simp [compN,subTerm,liftNN,subTerm_rename]

theorem compSub_weakS (a : NSub) (b : SSub) (p : FullFormula) :
    subst (liftSN a) (liftSS b) (weakS p)=weakS (subst a b p) := by
  unfold weakS
  rw [subst_comp,subst_comp]
  congr 1
  funext i
  exact (subTerm_rename id Nat.succ (a i)).symm

theorem undo_liftTermN (t u : NTerm) :
    subTerm (push u NTerm.var) id (renameTerm Nat.succ id t)=t := by
  induction t <;> simp_all [subTerm,renameTerm,push,id]

theorem undo_liftTermS (t : NTerm) (i : Nat) :
    subTerm NTerm.var (push i id) (renameTerm id Nat.succ t)=t := by
  induction t <;> simp_all [subTerm,renameTerm,push,id]

theorem compSub_instN (a : NSub) (b : SSub) (p : FullFormula) (t : NTerm) :
    subst a b (instN p t)=instN (subst (liftNN a) b p) (subTerm a b t) := by
  unfold instN
  rw [subst_comp,subst_comp]
  congr 1
  funext i
  cases i with
  | zero=>rfl
  | succ i=>exact (undo_liftTermN (a i) (subTerm a b t)).symm

theorem compSub_instS (a : NSub) (b : SSub) (p : FullFormula) (i : Nat) :
    subst a b (instS p i)=instS (subst (liftSN a) (liftSS b) p) (b i) := by
  unfold instS
  rw [subst_comp,subst_comp]
  congr 1
  · funext j
    exact (undo_liftTermS (a j) (b i)).symm
  · funext j
    cases j <;> rfl

end ATG.TwoSorted
#print axioms ATG.TwoSorted.subst_comp
#print axioms ATG.TwoSorted.compSub_weakN
#print axioms ATG.TwoSorted.compSub_weakS
#print axioms ATG.TwoSorted.compSub_instN
#print axioms ATG.TwoSorted.compSub_instS
