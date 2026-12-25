import LiteralScopedSubstitution

namespace ATG.TwoSorted
open FullFormula ATG.GuardedResourcePrograms

theorem context_sub_weakN (Γ : List FullFormula) (a : NSub) (b : SSub) :
    (Γ.map weakN).map (subst (liftNN a) b)=(Γ.map (subst a b)).map weakN := by
  induction Γ with
  | nil=>rfl
  | cons p Γ ih=>simp [List.map_cons,compSub_weakN,ih]

theorem context_sub_weakS (Γ : List FullFormula) (a : NSub) (b : SSub) :
    (Γ.map weakS).map (subst (liftSN a) (liftSS b))=(Γ.map (subst a b)).map weakS := by
  induction Γ with
  | nil=>rfl
  | cons p Γ ih=>simp [List.map_cons,compSub_weakS,ih]

/-- Admissibility of arbitrary capture-avoiding simultaneous substitution
    in the actual custom proof system, for genuinely closed theory axioms.
    Both eigenvariable rules use the computed lifted substitution. -/
theorem derives_subst {T : Theory} (hc : ∀ p,T p→fullScoped 0 0 p)
    {Γ : List FullFormula} {p : FullFormula} (h : Derives T Γ p) :
    ∀ (a : NSub) (b : SSub),Derives T (Γ.map (subst a b)) (subst a b p) := by
  induction h with
  | hyp hm=>
    intro a b; exact .hyp (List.mem_map.mpr ⟨_,hm,rfl⟩)
  | axiomOf ht=>
    intro a b; rw [subst_closed _ (hc _ ht)]; exact .axiomOf ht
  | weakening hm _ ih=>
    intro a b
    exact .weakening (fun q hq=>by
      obtain ⟨p,hp,rfl⟩:=List.mem_map.mp hq
      exact List.mem_map.mpr ⟨p,hm p hp,rfl⟩) (ih a b)
  | truthI=>intros; exact .truthI
  | falseE _ ih=>intro a b; exact .falseE (ih a b)
  | andI _ _ ih jh=>intro a b; exact .andI (ih a b) (jh a b)
  | andEL _ ih=>intro a b; exact .andEL (ih a b)
  | andER _ ih=>intro a b; exact .andER (ih a b)
  | orIL _ ih=>intro a b; exact .orIL (ih a b)
  | orIR _ ih=>intro a b; exact .orIR (ih a b)
  | orE _ _ _ ih jh kh=>intro a b; exact .orE (ih a b) (jh a b) (kh a b)
  | impI _ ih=>intro a b; exact .impI (ih a b)
  | impE _ _ ih jh=>intro a b; exact .impE (ih a b) (jh a b)
  | notI _ ih=>intro a b; exact .notI (ih a b)
  | notE _ _ ih jh=>intro a b; exact .notE (ih a b) (jh a b)
  | classicalE _ ih=>intro a b; exact .classicalE (ih a b)
  | allNI _ ih=>
    intro a b; apply Derives.allNI
    simpa only [context_sub_weakN] using ih (liftNN a) b
  | allNE t h ih=>
    intro a b
    rw [compSub_instN]
    exact .allNE (subTerm a b t) (ih a b)
  | someNI t h ih=>
    intro a b
    apply Derives.someNI (subTerm a b t)
    simpa only [compSub_instN] using ih a b
  | someNE h k ih jh=>
    intro a b
    apply Derives.someNE (ih a b)
    simpa only [List.map_cons,context_sub_weakN,compSub_weakN] using jh (liftNN a) b
  | allSI _ ih=>
    intro a b; apply Derives.allSI
    simpa only [context_sub_weakS] using ih (liftSN a) (liftSS b)
  | allSE i h ih=>
    intro a b
    rw [compSub_instS]
    exact .allSE (b i) (ih a b)
  | someSI i h ih=>
    intro a b
    apply Derives.someSI (b i)
    simpa only [compSub_instS] using ih a b
  | someSE h k ih jh=>
    intro a b
    apply Derives.someSE (ih a b)
    simpa only [List.map_cons,context_sub_weakS,compSub_weakS] using jh (liftSN a) (liftSS b)
  | eqNI t=>intro a b; exact .eqNI (subTerm a b t)
  | eqNE p h k ih jh=>
    intro a b
    rw [compSub_instN]
    exact .eqNE (subst (liftNN a) b p) (ih a b) (by
      simpa only [compSub_instN] using jh a b)
  | eqSI i=>intro a b; exact .eqSI (b i)
  | eqSE p h k ih jh=>
    intro a b
    rw [compSub_instS]
    exact .eqSE (subst (liftSN a) (liftSS b) p) (ih a b) (by
      simpa only [compSub_instS] using jh a b)
  | boundedUnfold h ih=>
    intro a b; rw [subst_expand]; exact .boundedUnfold (ih a b)
  | boundedFold h ih=>
    intro a b; exact .boundedFold (by simpa only [subst_expand] using ih a b)

end ATG.TwoSorted
#print axioms ATG.TwoSorted.derives_subst
