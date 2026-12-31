import SharpNormalize3454
namespace G3446
open ATG.TwoSorted
noncomputable section
structure OrderFacts (M:Model):Prop where
  refl : ∀a,M.le a a
  trans : ∀a b c,M.le a b→M.le b c→M.le a c
  zero : ∀a,M.le M.zero a
  addL : ∀a b,M.le a (M.add a b)
  addR : ∀a b,M.le b (M.add a b)
  addMono : ∀a b c d,M.le a c→M.le b d→M.le (M.add a b) (M.add c d)
  mulMono : ∀a b c d,M.le a c→M.le b d→M.le (M.mul a b) (M.mul c d)

def envTerm (M:Model)(L:M.Num):NTerm→M.Num
 | .var _ | .length _=>L
 | .zero=>M.zero
 | .one=>M.one
 | .add t u=>M.add (envTerm M L t) (envTerm M L u)
 | .mul t u=>M.mul (envTerm M L t) (envTerm M L u)

def Budget (M:Model):Formula→M.Num→M.Num
 | .not p,L=>Budget M p L
 | .and p q,L | .or p q,L | .implies p q,L=>M.add (Budget M p L) (Budget M q L)
 | .allLE t p,L | .someLE t p,L=>Budget M p (M.add L (envTerm M L t))
 | _,L=>L

theorem term_dom (M:Model)(H:OrderFacts M)(v:NEnv M)(s:SEnv M)(L:M.Num)
    (hv:∀i,M.le (v i) L)(hs:∀i,M.le (M.length (s i)) L)(t:NTerm):
    M.le (ATG.TwoSorted.evalTerm M v s t) (envTerm M L t):=by
  induction t with
  | var i=>exact hv i
  | length i=>exact hs i
  | zero | one=>exact H.refl _
  | add t u ht hu=>exact H.addMono _ _ _ _ ht hu
  | mul t u ht hu=>exact H.mulMono _ _ _ _ ht hu

theorem budget_ge (M:Model)(H:OrderFacts M)(p:Formula):
    ∀L,M.le L (Budget M p L):=by
  induction p with
  | not p hp=>exact hp
  | and p q hp hq | or p q hp hq | implies p q hp hq=>
    intro L;exact H.trans _ _ _ (hp L) (H.addL _ _)
  | allLE t p hp | someLE t p hp=>
    intro L;exact H.trans _ _ _ (H.addL _ _) (hp _)
  | falsum | truth | eq | le | bit | strEq=>intro L;exact H.refl _

theorem within_mono (M:Model)(H:OrderFacts M)(p:Formula) :
    ∀ (L K:M.Num)(v:NEnv M)(s:SEnv M),M.le L K→
      Within M L v s p→Within M K v s p:=by
  induction p with
  | not p hp=>intros;exact hp _ _ _ _ ‹_› ‹_›
  | and p q hp hq | or p q hp hq | implies p q hp hq=>
    intro L K v s h hk;exact ⟨hp _ _ _ _ h hk.1,hq _ _ _ _ h hk.2⟩
  | allLE t p hp | someLE t p hp=>
    intro L K v s h hk;exact ⟨H.trans _ _ _ hk.1 h,fun u hu=>hp _ _ _ _ h (hk.2 u hu)⟩
  | falsum | truth | eq | le | bit | strEq=>intros;trivial

/-- Every fixed literal formula has an explicit polynomial numeric budget,
using only addition/multiplication on actual old length values. -/
theorem budget_within (M:Model)(H:OrderFacts M)(p:Formula):
    ∀ (L:M.Num)(v:NEnv M)(s:SEnv M), (∀i,M.le (v i) L)→
      (∀i,M.le (M.length (s i)) L)→Within M (Budget M p L) v s p:=by
  induction p with
  | not p hp=>exact hp
  | and p q hp hq | or p q hp hq | implies p q hp hq=>
    intro L v s hv hs
    exact ⟨within_mono M H p _ _ _ _ (H.addL _ _) (hp L v s hv hs),
      within_mono M H q _ _ _ _ (H.addR _ _) (hq L v s hv hs)⟩
  | allLE t p hp | someLE t p hp=>
    intro L v s hv hs
    let L' := M.add L (envTerm M L t)
    have he := term_dom M H v s L hv hs t
    have he':M.le (ATG.TwoSorted.evalTerm M v s t) L' :=H.trans _ _ _ he (H.addR _ _)
    refine ⟨H.trans _ _ _ he' (budget_ge M H p L'),?_⟩
    intro u hu
    apply hp L'
    · intro i;cases i with
      | zero=>exact H.trans _ _ _ hu he'
      | succ i=>exact H.trans _ _ _ (hv i) (H.addL _ _)
    · intro i;exact H.trans _ _ _ (hs i) (H.addL _ _)
  | falsum | truth | eq | le | bit | strEq=>intros;trivial

#print axioms term_dom
#print axioms budget_ge
#print axioms within_mono
#print axioms budget_within
end
end G3446
