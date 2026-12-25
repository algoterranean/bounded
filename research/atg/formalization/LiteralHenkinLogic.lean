import LiteralHenkinStages

namespace ATG.TwoSorted
open FullFormula ATG.GuardedResourcePrograms

structure HenkinState (T : Theory) where
  closed : ∀ p,T p→fullScoped 0 0 p
  initial : List FullFormula
  consistent : ConsistentContext T initial

namespace HenkinState
variable {T : Theory} (S : HenkinState T)
def has (p : FullFormula) : Prop := HenkinSet T S.initial p

theorem derives {Δ : List FullFormula} {p : FullFormula}
    (hΔ : ∀ q∈Δ,S.has q) (d : Derives T Δ p) : S.has p :=
  henkin_derivation_closed S.closed S.consistent hΔ d

theorem from0 {p : FullFormula} (d : Derives T [] p) : S.has p :=
  S.derives (by simp) d

theorem from1 {p q : FullFormula} (hp:S.has p) (d : Derives T [p] q) : S.has q :=
  S.derives (by simpa using hp) d

theorem from2 {p q r : FullFormula} (hp:S.has p) (hq:S.has q) (d : Derives T [p,q] r) :
    S.has r := S.derives (by intro w hw; simp at hw; rcases hw with rfl|rfl <;> assumption) d

theorem not_false : ¬S.has .falsum := fun hf=>
  henkin_finite_consistent S.closed S.consistent [.falsum] (by simpa using hf) (.hyp (by simp))

theorem truth : S.has .truth := S.from0 .truthI

theorem not_iff (p : FullFormula) : S.has p.not ↔ ¬S.has p := by
  constructor
  · exact fun hn hp=>henkin_no_both S.closed S.consistent p ⟨hp,hn⟩
  · intro hn
    exact (henkin_decides T S.initial p).resolve_left hn

theorem and_iff (p q : FullFormula) : S.has (.and p q) ↔ S.has p ∧ S.has q := by
  constructor
  · intro h
    exact ⟨S.from1 h (.andEL (p:=p) (q:=q) (.hyp (by simp))),S.from1 h (.andER (p:=p) (q:=q) (.hyp (by simp)))⟩
  · rintro ⟨hp,hq⟩
    exact S.from2 hp hq (.andI (.hyp (by simp)) (.hyp (by simp)))

theorem or_iff (p q : FullFormula) : S.has (.or p q) ↔ S.has p ∨ S.has q := by
  classical
  constructor
  · intro h
    by_cases hp:S.has p
    · exact Or.inl hp
    · right
      have hn: S.has p.not := (S.not_iff p).mpr hp
      apply S.from2 h hn
      apply Derives.orE (.hyp (by simp) : Derives T [.or p q,p.not] (.or p q))
      · exact .falseE (.notE (p:=p) (.hyp (by simp)) (.hyp (by simp)))
      · exact .hyp (by simp)
  · intro h
    rcases h with hp|hq
    · exact S.from1 hp (.orIL (.hyp (by simp)))
    · exact S.from1 hq (.orIR (.hyp (by simp)))

theorem imp_iff (p q : FullFormula) : S.has (.implies p q) ↔ (S.has p→S.has q) := by
  classical
  constructor
  · exact fun h hp=>S.from2 h hp (.impE (p:=p) (q:=q) (.hyp (by simp)) (.hyp (by simp)))
  · intro h
    by_cases hp:S.has p
    · exact S.from1 (h hp) (.impI (.hyp (by simp)))
    · have hn:= (S.not_iff p).mpr hp
      exact S.from1 hn (.impI (.falseE (.notE (p:=p) (.hyp (by simp)) (.hyp (by simp)))))

theorem bounded_iff (p : Formula) : S.has (.bounded p) ↔ S.has (expand p) :=
  ⟨fun hp=>S.from1 hp (.boundedUnfold (.hyp (by simp))),fun hp=>S.from1 hp (.boundedFold (.hyp (by simp)))⟩

theorem witnessN (p : FullFormula) (h:S.has (.someN p)) : ∃ k,S.has (instN p (.var k)) := by
  let q:=FullFormula.someN p
  let i:=godelFull q
  let Γ:=henkinStage T S.initial i
  have he : S.has q := h
  have hp : ConsistentContext T (q::Γ) := by
    classical
    by_contra hn
    have hm : q.not∈henkinStep T q Γ := by simp [henkinStep,hn]
    have hh : S.has q.not := ⟨i+1,by simpa [henkinStage,i,Γ,decodeFull_godel] using hm⟩
    exact (S.not_iff q).mp hh he
  let k:=witnessBound q (q::Γ)
  have hm : instN p (.var k)∈henkinStep T q Γ := by
    classical
    simp [henkinStep,hp,q,k,addWitness]
  exact ⟨k,⟨i+1,by simpa [henkinStage,i,Γ,decodeFull_godel] using hm⟩⟩

theorem witnessS (p : FullFormula) (h:S.has (.someS p)) : ∃ k,S.has (instS p k) := by
  let q:=FullFormula.someS p
  let i:=godelFull q
  let Γ:=henkinStage T S.initial i
  have he : S.has q := h
  have hp : ConsistentContext T (q::Γ) := by
    classical
    by_contra hn
    have hm : q.not∈henkinStep T q Γ := by simp [henkinStep,hn]
    have hh : S.has q.not := ⟨i+1,by simpa [henkinStage,i,Γ,decodeFull_godel] using hm⟩
    exact (S.not_iff q).mp hh he
  let k:=witnessBound q (q::Γ)
  have hm : instS p k∈henkinStep T q Γ := by
    classical
    simp [henkinStep,hp,q,k,addWitness]
  exact ⟨k,⟨i+1,by simpa [henkinStage,i,Γ,decodeFull_godel] using hm⟩⟩

theorem someN_iff (p : FullFormula) : S.has (.someN p) ↔ ∃ t,S.has (instN p t) := by
  constructor
  · intro h; obtain ⟨k,hk⟩:=S.witnessN p h; exact ⟨.var k,hk⟩
  · rintro ⟨t,ht⟩; exact S.from1 ht (.someNI t (.hyp (by simp)))

theorem someS_iff (p : FullFormula) : S.has (.someS p) ↔ ∃ k,S.has (instS p k) :=
  ⟨S.witnessS p,fun ⟨k,hk⟩=>S.from1 hk (.someSI k (.hyp (by simp)))⟩

end HenkinState
end ATG.TwoSorted
#print axioms ATG.TwoSorted.HenkinState.witnessN
#print axioms ATG.TwoSorted.HenkinState.witnessS
#print axioms ATG.TwoSorted.HenkinState.someN_iff
#print axioms ATG.TwoSorted.HenkinState.someS_iff
