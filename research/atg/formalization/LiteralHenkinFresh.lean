import LiteralDerivesSubstitution

namespace ATG.TwoSorted
open FullFormula ATG.GuardedResourcePrograms

def freshN (k : Nat) : NSub := fun i=>if i=k then .var 0 else .var (i+1)
def freshS (k : Nat) : SSub := fun i=>if i=k then 0 else i+1

theorem freshN_weak (k l : Nat) (p : FullFormula) (h : fullScoped k l p) :
    subst (freshN k) id p=weakN p := by
  unfold weakN
  exact subst_scoped_agree p k l h _ _ _ _ (fun i hi=>by simp [freshN,ne_of_lt hi]) (by simp)

theorem freshS_weak (k l : Nat) (p : FullFormula) (h : fullScoped l k p) :
    subst NTerm.var (freshS k) p=weakS p := by
  unfold weakS
  exact subst_scoped_agree p l k h _ _ _ _ (by simp) (fun i hi=>by simp [freshS,ne_of_lt hi])

theorem freshN_inst (k l : Nat) (p : FullFormula) (h : fullScoped (k+1) l p) :
    subst (freshN k) id (instN p (.var k))=p := by
  unfold instN; rw [subst_comp]
  refine (subst_scoped_agree p (k+1) l h _ NTerm.var _ id ?_ (by simp [compS])).trans (subst_id p)
  intro i hi
  cases i with
  | zero=>simp [compN,subTerm,push,freshN]
  | succ i=>simp [compN,subTerm,push,freshN,show i≠k by omega]

theorem freshS_inst (k l : Nat) (p : FullFormula) (h : fullScoped l (k+1) p) :
    subst NTerm.var (freshS k) (instS p k)=p := by
  unfold instS; rw [subst_comp]
  refine (subst_scoped_agree p l (k+1) h _ NTerm.var _ id (by simp [compN,subTerm]) ?_).trans (subst_id p)
  intro i hi
  cases i with
  | zero=>simp [compS,Function.comp_def,push,freshS]
  | succ i=>simp [compS,Function.comp_def,push,freshS,show i≠k by omega]

theorem freshN_context (Γ : List FullFormula) (k l : Nat) (h : ∀ p∈Γ,fullScoped k l p) :
    Γ.map (subst (freshN k) id)=Γ.map weakN := by
  induction Γ with
  | nil=>rfl
  | cons p Γ ih=>simp [freshN_weak k l p (h p (by simp)),ih (fun q hq=>h q (by simp [hq]))]

theorem freshS_context (Γ : List FullFormula) (k l : Nat) (h : ∀ p∈Γ,fullScoped l k p) :
    Γ.map (subst NTerm.var (freshS k))=Γ.map weakS := by
  induction Γ with
  | nil=>rfl
  | cons p Γ ih=>simp [freshS_weak k l p (h p (by simp)),ih (fun q hq=>h q (by simp [hq]))]

/-- A genuine fresh numerical eigenvariable witness can be added to a
    consistent finite context containing a numerical existential. -/
theorem freshN_consistent {T : Theory} (hc : ∀ p,T p→fullScoped 0 0 p)
    (Γ : List FullFormula) (p : FullFormula) (k l : Nat)
    (hΓ : ∀ q∈Γ,fullScoped k l q) (hp : fullScoped (k+1) l p)
    (hn : ¬Derives T Γ .falsum) (he : Derives T Γ (.someN p)) :
    ¬Derives T (instN p (.var k)::Γ) .falsum := by
  intro h
  apply hn
  apply Derives.someNE he
  have d:=derives_subst hc h (freshN k) id
  simpa only [List.map_cons,freshN_inst k l p hp,freshN_context Γ k l hΓ,subst,weakN] using d

theorem freshS_consistent {T : Theory} (hc : ∀ p,T p→fullScoped 0 0 p)
    (Γ : List FullFormula) (p : FullFormula) (k l : Nat)
    (hΓ : ∀ q∈Γ,fullScoped l k q) (hp : fullScoped l (k+1) p)
    (hn : ¬Derives T Γ .falsum) (he : Derives T Γ (.someS p)) :
    ¬Derives T (instS p k::Γ) .falsum := by
  intro h
  apply hn
  apply Derives.someSE he
  have d:=derives_subst hc h NTerm.var (freshS k)
  simpa only [List.map_cons,freshS_inst k l p hp,freshS_context Γ k l hΓ,subst,weakS] using d

end ATG.TwoSorted
#print axioms ATG.TwoSorted.freshN_consistent
#print axioms ATG.TwoSorted.freshS_consistent
