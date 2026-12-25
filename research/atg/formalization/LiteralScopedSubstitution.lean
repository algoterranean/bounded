import LiteralSubstitutionComposition

namespace ATG.TwoSorted
open FullFormula ATG.GuardedResourcePrograms

/-- Any simultaneous substitutions agreeing on a term's free variables are
    syntactically identical on the term. -/
theorem subTerm_scoped_agree (t : NTerm) (n s : Nat)
    (h : termScoped n s t) (a c : NSub) (b d : SSub)
    (ha : ∀ i<n,a i=c i) (hb : ∀ i<s,b i=d i) :
    subTerm a b t=subTerm c d t := by
  induction t with
  | var i=>exact ha i h
  | length i=>simp [subTerm,hb i h]
  | zero | one=>rfl
  | add x y ih jh | mul x y ih jh=>
    simp only [termScoped] at h
    simp only [subTerm,ih h.1,jh h.2]

theorem liftNN_agree {n : Nat} {a c : NSub} (h : ∀ i<n,a i=c i) :
    ∀ i<n+1,liftNN a i=liftNN c i := by
  intro i hi
  cases i with
  | zero=>rfl
  | succ i=>simp [liftNN,h i (by omega)]

theorem liftSN_agree {n : Nat} {a c : NSub} (h : ∀ i<n,a i=c i) :
    ∀ i<n,liftSN a i=liftSN c i := by
  intro i hi; simp [liftSN,h i hi]

theorem liftSS_agree {n : Nat} {a c : SSub} (h : ∀ i<n,a i=c i) :
    ∀ i<n+1,liftSS a i=liftSS c i := by
  intro i hi
  cases i with
  | zero=>rfl
  | succ i=>simp [liftSS,h i (by omega)]

theorem subBound_scoped_agree (p : Formula) : ∀ n s,
    formulaScoped n s p → ∀ (a c : NSub) (b d : SSub),
    (∀ i<n,a i=c i) → (∀ i<s,b i=d i) →
    subBound a b p=subBound c d p := by
  induction p with
  | falsum | truth=>intros; rfl
  | eq x y | le x y =>
    intro n s h a c b d ha hb
    simp only [formulaScoped] at h
    simp [subBound,subTerm_scoped_agree x n s h.1 a c b d ha hb,
      subTerm_scoped_agree y n s h.2 a c b d ha hb]
  | strEq i j=>
    intro n s h a c b d ha hb
    simp only [formulaScoped] at h
    simp [subBound,hb i h.1,hb j h.2]
  | bit t j=>
    intro n s h a c b d ha hb
    simp only [formulaScoped] at h
    simp [subBound,subTerm_scoped_agree t n s h.1 a c b d ha hb,hb j h.2]
  | not p ih=>
    intro n s h a c b d ha hb
    simp [subBound,ih n s h a c b d ha hb]
  | and p q ih jh | or p q ih jh | implies p q ih jh=>
    intro n s h a c b d ha hb
    simp only [formulaScoped] at h
    simp [subBound,ih n s h.1 a c b d ha hb,jh n s h.2 a c b d ha hb]
  | allLE t p ih | someLE t p ih =>
    intro n s h a c b d ha hb
    simp only [formulaScoped] at h
    simp [subBound,subTerm_scoped_agree t n s h.1 a c b d ha hb,
      ih (n+1) s h.2 _ _ b d (liftNN_agree ha) hb]

theorem subst_scoped_agree (p : FullFormula) : ∀ n s,
    fullScoped n s p → ∀ (a c : NSub) (b d : SSub),
    (∀ i<n,a i=c i) → (∀ i<s,b i=d i) →
    subst a b p=subst c d p := by
  induction p with
  | bounded p=>intros; apply congrArg FullFormula.bounded; apply subBound_scoped_agree <;> assumption
  | falsum | truth=>intros; rfl
  | not p ih=>
    intro n s h a c b d ha hb
    simp [subst,ih n s h a c b d ha hb]
  | and p q ih jh | or p q ih jh | implies p q ih jh=>
    intro n s h a c b d ha hb
    simp only [fullScoped] at h
    simp [subst,ih n s h.1 a c b d ha hb,jh n s h.2 a c b d ha hb]
  | allN p ih | someN p ih=>
    intro n s h a c b d ha hb
    simp [subst,ih (n+1) s h _ _ b d (liftNN_agree ha) hb]
  | allS p ih | someS p ih=>
    intro n s h a c b d ha hb
    simp [subst,ih n (s+1) h _ _ _ _ (liftSN_agree ha) (liftSS_agree hb)]

theorem subst_closed (p : FullFormula) (hp : fullScoped 0 0 p) (a : NSub) (b : SSub) :
    subst a b p=p :=
  (subst_scoped_agree p 0 0 hp a NTerm.var b id (by simp) (by simp)).trans (subst_id p)

theorem subst_expand (p : Formula) : ∀ (a : NSub) (b : SSub),
    subst a b (expand p)=expand (subBound a b p) := by
  induction p with
  | falsum | truth | eq | strEq | le | bit => intros; rfl
  | not p ih=> intros; simp [subst,expand,subBound,ih]
  | and p q ih jh | or p q ih jh | implies p q ih jh =>
    intros; simp [subst,expand,subBound,ih,jh]
  | allLE t p ih | someLE t p ih=>
    intros
    simp [subst,expand,subBound,subTerm,liftNN,subTerm_liftN,ih]

end ATG.TwoSorted
#print axioms ATG.TwoSorted.subst_scoped_agree
#print axioms ATG.TwoSorted.subst_closed
#print axioms ATG.TwoSorted.subst_expand
