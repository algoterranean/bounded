import GuardedFullEnumeration

set_option maxHeartbeats 2000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace ATG.GuardedResourcePrograms
open ATG.TwoSorted ATG.TwoSorted.FullFormula

abbrev ProofJudgment := List FullFormula × FullFormula

/-- Literal finite row for each rule of the actual calculus.  All arguments are
ordinary syntax trees; a row names no semantic entailment or truth predicate. -/
inductive ProofRule where
  | hyp (G : List FullFormula) (p : FullFormula)
  | axiomOf (G : List FullFormula) (p : FullFormula)
  | weakening (G : List FullFormula) (D : List FullFormula) (p : FullFormula)
  | truthI (G : List FullFormula)
  | falseE (G : List FullFormula) (p : FullFormula)
  | andI (G : List FullFormula) (p : FullFormula) (q : FullFormula)
  | andEL (G : List FullFormula) (p : FullFormula) (q : FullFormula)
  | andER (G : List FullFormula) (p : FullFormula) (q : FullFormula)
  | orIL (G : List FullFormula) (p : FullFormula) (q : FullFormula)
  | orIR (G : List FullFormula) (p : FullFormula) (q : FullFormula)
  | orE (G : List FullFormula) (p : FullFormula) (q : FullFormula) (r : FullFormula)
  | impI (G : List FullFormula) (p : FullFormula) (q : FullFormula)
  | impE (G : List FullFormula) (p : FullFormula) (q : FullFormula)
  | notI (G : List FullFormula) (p : FullFormula)
  | notE (G : List FullFormula) (p : FullFormula)
  | classicalE (G : List FullFormula) (p : FullFormula)
  | allNI (G : List FullFormula) (p : FullFormula)
  | allNE (G : List FullFormula) (p : FullFormula) (a : NTerm)
  | someNI (G : List FullFormula) (p : FullFormula) (a : NTerm)
  | someNE (G : List FullFormula) (p : FullFormula) (q : FullFormula)
  | allSI (G : List FullFormula) (p : FullFormula)
  | allSE (G : List FullFormula) (p : FullFormula) (i : Nat)
  | someSI (G : List FullFormula) (p : FullFormula) (i : Nat)
  | someSE (G : List FullFormula) (p : FullFormula) (q : FullFormula)
  | eqNI (G : List FullFormula) (a : NTerm)
  | eqNE (G : List FullFormula) (p : FullFormula) (a : NTerm) (b : NTerm)
  | eqSI (G : List FullFormula) (i : Nat)
  | eqSE (G : List FullFormula) (p : FullFormula) (i : Nat) (j : Nat)
  | boundedUnfold (G : List FullFormula) (v : Formula)
  | boundedFold (G : List FullFormula) (v : Formula)

def ProofRule.conclusion : ProofRule → ProofJudgment
  | .hyp G p => (G,p)
  | .axiomOf G p => (G,p)
  | .weakening G D p => (D,p)
  | .truthI G => (G,.truth)
  | .falseE G p => (G,p)
  | .andI G p q => (G,.and p q)
  | .andEL G p q => (G,p)
  | .andER G p q => (G,q)
  | .orIL G p q => (G,.or p q)
  | .orIR G p q => (G,.or p q)
  | .orE G p q r => (G,r)
  | .impI G p q => (G,.implies p q)
  | .impE G p q => (G,q)
  | .notI G p => (G,.not p)
  | .notE G p => (G,.falsum)
  | .classicalE G p => (G,p)
  | .allNI G p => (G,.allN p)
  | .allNE G p a => (G,instN p a)
  | .someNI G p a => (G,.someN p)
  | .someNE G p q => (G,q)
  | .allSI G p => (G,.allS p)
  | .allSE G p i => (G,instS p i)
  | .someSI G p i => (G,.someS p)
  | .someSE G p q => (G,q)
  | .eqNI G a => (G,eqN a a)
  | .eqNE G p a b => (G,instN p b)
  | .eqSI G i => (G,eqS i i)
  | .eqSE G p i j => (G,instS p j)
  | .boundedUnfold G v => (G,expand v)
  | .boundedFold G v => (G,.bounded v)

def ProofRule.premises : ProofRule → List ProofJudgment
  | .hyp G p => []
  | .axiomOf G p => []
  | .weakening G D p => [(G,p)]
  | .truthI G => []
  | .falseE G p => [(G,.falsum)]
  | .andI G p q => [(G,p),(G,q)]
  | .andEL G p q => [(G,.and p q)]
  | .andER G p q => [(G,.and p q)]
  | .orIL G p q => [(G,p)]
  | .orIR G p q => [(G,q)]
  | .orE G p q r => [(G,.or p q),(p::G,r),(q::G,r)]
  | .impI G p q => [(p::G,q)]
  | .impE G p q => [(G,.implies p q),(G,p)]
  | .notI G p => [(p::G,.falsum)]
  | .notE G p => [(G,.not p),(G,p)]
  | .classicalE G p => [(p.not::G,.falsum)]
  | .allNI G p => [(G.map weakN,p)]
  | .allNE G p a => [(G,.allN p)]
  | .someNI G p a => [(G,instN p a)]
  | .someNE G p q => [(G,.someN p),(p::G.map weakN,weakN q)]
  | .allSI G p => [(G.map weakS,p)]
  | .allSE G p i => [(G,.allS p)]
  | .someSI G p i => [(G,instS p i)]
  | .someSE G p q => [(G,.someS p),(p::G.map weakS,weakS q)]
  | .eqNI G a => []
  | .eqNE G p a b => [(G,eqN a b),(G,instN p a)]
  | .eqSI G i => []
  | .eqSE G p i j => [(G,eqS i j),(G,instS p i)]
  | .boundedUnfold G v => [(G,.bounded v)]
  | .boundedFold G v => [(G,expand v)]

def ProofRule.condition (T : Theory) : ProofRule → Prop
  | .hyp G p => p∈G
  | .axiomOf G p => T p
  | .weakening G D p => ∀ z,z∈G → z∈D
  | .truthI G => True
  | .falseE G p => True
  | .andI G p q => True
  | .andEL G p q => True
  | .andER G p q => True
  | .orIL G p q => True
  | .orIR G p q => True
  | .orE G p q r => True
  | .impI G p q => True
  | .impE G p q => True
  | .notI G p => True
  | .notE G p => True
  | .classicalE G p => True
  | .allNI G p => True
  | .allNE G p a => True
  | .someNI G p a => True
  | .someNE G p q => True
  | .allSI G p => True
  | .allSE G p i => True
  | .someSI G p i => True
  | .someSE G p q => True
  | .eqNI G a => True
  | .eqNE G p a b => True
  | .eqSI G i => True
  | .eqSE G p i j => True
  | .boundedUnfold G v => True
  | .boundedFold G v => True


theorem proofRule_sound (T : Theory) (s : ProofRule) (h : s.condition T)
    (H : ∀ j, j∈s.premises → Derives T j.1 j.2) :
    Derives T s.conclusion.1 s.conclusion.2 := by
  cases s with
  | hyp G p => exact Derives.hyp h
  | axiomOf G p => exact Derives.axiomOf h
  | weakening G D p => exact Derives.weakening h (H (G,p) (by simp [ProofRule.premises]))
  | truthI G => exact Derives.truthI
  | falseE G p => exact Derives.falseE (H (G,.falsum) (by simp [ProofRule.premises]))
  | andI G p q => exact Derives.andI (H (G,p) (by simp [ProofRule.premises])) (H (G,q) (by simp [ProofRule.premises]))
  | andEL G p q => exact Derives.andEL (H (G,.and p q) (by simp [ProofRule.premises]))
  | andER G p q => exact Derives.andER (H (G,.and p q) (by simp [ProofRule.premises]))
  | orIL G p q => exact Derives.orIL (H (G,p) (by simp [ProofRule.premises]))
  | orIR G p q => exact Derives.orIR (H (G,q) (by simp [ProofRule.premises]))
  | orE G p q r => exact Derives.orE (H (G,.or p q) (by simp [ProofRule.premises])) (H (p::G,r) (by simp [ProofRule.premises])) (H (q::G,r) (by simp [ProofRule.premises]))
  | impI G p q => exact Derives.impI (H (p::G,q) (by simp [ProofRule.premises]))
  | impE G p q => exact Derives.impE (H (G,.implies p q) (by simp [ProofRule.premises])) (H (G,p) (by simp [ProofRule.premises]))
  | notI G p => exact Derives.notI (H (p::G,.falsum) (by simp [ProofRule.premises]))
  | notE G p => exact Derives.notE (H (G,.not p) (by simp [ProofRule.premises])) (H (G,p) (by simp [ProofRule.premises]))
  | classicalE G p => exact Derives.classicalE (H (p.not::G,.falsum) (by simp [ProofRule.premises]))
  | allNI G p => exact Derives.allNI (H (G.map weakN,p) (by simp [ProofRule.premises]))
  | allNE G p a => exact Derives.allNE a (H (G,.allN p) (by simp [ProofRule.premises]))
  | someNI G p a => exact Derives.someNI a (H (G,instN p a) (by simp [ProofRule.premises]))
  | someNE G p q => exact Derives.someNE (H (G,.someN p) (by simp [ProofRule.premises])) (H (p::G.map weakN,weakN q) (by simp [ProofRule.premises]))
  | allSI G p => exact Derives.allSI (H (G.map weakS,p) (by simp [ProofRule.premises]))
  | allSE G p i => exact Derives.allSE i (H (G,.allS p) (by simp [ProofRule.premises]))
  | someSI G p i => exact Derives.someSI i (H (G,instS p i) (by simp [ProofRule.premises]))
  | someSE G p q => exact Derives.someSE (H (G,.someS p) (by simp [ProofRule.premises])) (H (p::G.map weakS,weakS q) (by simp [ProofRule.premises]))
  | eqNI G a => exact Derives.eqNI a
  | eqNE G p a b => exact Derives.eqNE p (H (G,eqN a b) (by simp [ProofRule.premises])) (H (G,instN p a) (by simp [ProofRule.premises]))
  | eqSI G i => exact Derives.eqSI i
  | eqSE G p i j => exact Derives.eqSE p (H (G,eqS i j) (by simp [ProofRule.premises])) (H (G,instS p i) (by simp [ProofRule.premises]))
  | boundedUnfold G v => exact Derives.boundedUnfold (H (G,.bounded v) (by simp [ProofRule.premises]))
  | boundedFold G v => exact Derives.boundedFold (H (G,expand v) (by simp [ProofRule.premises]))


/-- Reverse-chronological proof rows; each predecessor judgment must occur in
the already checked suffix.  Repeated or unused rows are harmless. -/
def ProofRowsGood (T : Theory) : List ProofRule → Prop
  | [] => True
  | r::rs => r.condition T ∧ (∀ j∈r.premises,j∈rs.map ProofRule.conclusion) ∧ ProofRowsGood T rs

theorem proofRows_sound (T : Theory) (rs : List ProofRule) (h : ProofRowsGood T rs)
    (j : ProofJudgment) (hj : j∈rs.map ProofRule.conclusion) : Derives T j.1 j.2 := by
  induction rs generalizing j with
  | nil => simp at hj
  | cons r rs ih =>
    rcases List.mem_cons.mp hj with rfl | hj
    · exact proofRule_sound T r h.1 (fun k hk=>ih h.2.2 k (h.2.1 k hk))
    · exact ih h.2.2 j hj

theorem proofRows_append (T : Theory) (rs ss : List ProofRule)
    (hr : ProofRowsGood T rs) (hs : ProofRowsGood T ss) : ProofRowsGood T (rs++ss) := by
  induction rs with
  | nil => simpa using hs
  | cons r rs ih =>
    refine ⟨hr.1,?_,ih hr.2.2⟩
    intro k hk
    change k∈(rs++ss).map ProofRule.conclusion
    rw [List.map_append]
    exact List.mem_append_left _ (hr.2.1 k hk)

theorem proofRows_concat (T : Theory) (s : ProofRule)
    (hc : s.condition T)
    (H : ∀ j∈s.premises,∃ rs,ProofRowsGood T rs ∧ j∈rs.map ProofRule.conclusion) :
    ∃ rs,ProofRowsGood T rs ∧ s.conclusion∈rs.map ProofRule.conclusion := by
  have aux : ∀ js : List ProofJudgment,
      (∀ j∈js,∃ rs,ProofRowsGood T rs ∧ j∈rs.map ProofRule.conclusion) →
      ∃ rs,ProofRowsGood T rs ∧ ∀ j∈js,j∈rs.map ProofRule.conclusion := by
    intro js
    induction js with
    | nil => exact fun _=>⟨[],True.intro,by simp⟩
    | cons j js ih =>
      intro h
      obtain ⟨r,hr,hj⟩:=h j (by simp)
      obtain ⟨s,hs,hjs⟩:=ih (fun k hk=>h k (by simp [hk]))
      refine ⟨r++s,proofRows_append T r s hr hs,?_⟩
      intro k hk
      rcases List.mem_cons.mp hk with rfl|hk
      · simp [hj]
      · simp [hjs k hk]
  obtain ⟨rs,hr,hp⟩:=aux s.premises H
  exact ⟨s::rs,⟨hc,hp,hr⟩,by simp⟩

theorem proofRows_complete (T : Theory) {G : List FullFormula} {p : FullFormula}
    (h : Derives T G p) : ∃ rs,ProofRowsGood T rs ∧ (G,p)∈rs.map ProofRule.conclusion := by
  induction h with
  | @hyp G p hc => exact proofRows_concat T (.hyp G p) hc (by simp [ProofRule.premises])
  | @axiomOf G p hc => exact proofRows_concat T (.axiomOf G p) hc (by simp [ProofRule.premises])
  | @weakening G D p hc d ih => exact proofRows_concat T (.weakening G D p) hc (by
    intro j hj
    simp only [ProofRule.premises,List.mem_cons,List.not_mem_nil,or_false] at hj
    subst j; exact ih)
  | @truthI G => exact proofRows_concat T (.truthI G) trivial (by simp [ProofRule.premises])
  | @falseE G p d ih => exact proofRows_concat T (.falseE G p) trivial (by
    intro j hj
    simp only [ProofRule.premises,List.mem_cons,List.not_mem_nil,or_false] at hj
    subst j; exact ih)
  | @andI G p q d e ih iq => exact proofRows_concat T (.andI G p q) trivial (by
    intro j hj
    simp only [ProofRule.premises,List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl
    · exact ih
    · exact iq)
  | @andEL G p q d ih => exact proofRows_concat T (.andEL G p q) trivial (by
    intro j hj
    simp only [ProofRule.premises,List.mem_cons,List.not_mem_nil,or_false] at hj
    subst j; exact ih)
  | @andER G p q d ih => exact proofRows_concat T (.andER G p q) trivial (by
    intro j hj
    simp only [ProofRule.premises,List.mem_cons,List.not_mem_nil,or_false] at hj
    subst j; exact ih)
  | @orIL G p q d ih => exact proofRows_concat T (.orIL G p q) trivial (by
    intro j hj
    simp only [ProofRule.premises,List.mem_cons,List.not_mem_nil,or_false] at hj
    subst j; exact ih)
  | @orIR G p q d ih => exact proofRows_concat T (.orIR G p q) trivial (by
    intro j hj
    simp only [ProofRule.premises,List.mem_cons,List.not_mem_nil,or_false] at hj
    subst j; exact ih)
  | @orE G p q r d e f ih iq ir => exact proofRows_concat T (.orE G p q r) trivial (by
    intro j hj
    simp only [ProofRule.premises,List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl|rfl
    · exact ih
    · exact iq
    · exact ir)
  | @impI G p q d ih => exact proofRows_concat T (.impI G p q) trivial (by
    intro j hj
    simp only [ProofRule.premises,List.mem_cons,List.not_mem_nil,or_false] at hj
    subst j; exact ih)
  | @impE G p q d e ih iq => exact proofRows_concat T (.impE G p q) trivial (by
    intro j hj
    simp only [ProofRule.premises,List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl
    · exact ih
    · exact iq)
  | @notI G p d ih => exact proofRows_concat T (.notI G p) trivial (by
    intro j hj
    simp only [ProofRule.premises,List.mem_cons,List.not_mem_nil,or_false] at hj
    subst j; exact ih)
  | @notE G p d e ih iq => exact proofRows_concat T (.notE G p) trivial (by
    intro j hj
    simp only [ProofRule.premises,List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl
    · exact ih
    · exact iq)
  | @classicalE G p d ih => exact proofRows_concat T (.classicalE G p) trivial (by
    intro j hj
    simp only [ProofRule.premises,List.mem_cons,List.not_mem_nil,or_false] at hj
    subst j; exact ih)
  | @allNI G p d ih => exact proofRows_concat T (.allNI G p) trivial (by
    intro j hj
    simp only [ProofRule.premises,List.mem_cons,List.not_mem_nil,or_false] at hj
    subst j; exact ih)
  | @allNE G p a d ih => exact proofRows_concat T (.allNE G p a) trivial (by
    intro j hj
    simp only [ProofRule.premises,List.mem_cons,List.not_mem_nil,or_false] at hj
    subst j; exact ih)
  | @someNI G p a d ih => exact proofRows_concat T (.someNI G p a) trivial (by
    intro j hj
    simp only [ProofRule.premises,List.mem_cons,List.not_mem_nil,or_false] at hj
    subst j; exact ih)
  | @someNE G p q d e ih iq => exact proofRows_concat T (.someNE G p q) trivial (by
    intro j hj
    simp only [ProofRule.premises,List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl
    · exact ih
    · exact iq)
  | @allSI G p d ih => exact proofRows_concat T (.allSI G p) trivial (by
    intro j hj
    simp only [ProofRule.premises,List.mem_cons,List.not_mem_nil,or_false] at hj
    subst j; exact ih)
  | @allSE G p i d ih => exact proofRows_concat T (.allSE G p i) trivial (by
    intro j hj
    simp only [ProofRule.premises,List.mem_cons,List.not_mem_nil,or_false] at hj
    subst j; exact ih)
  | @someSI G p i d ih => exact proofRows_concat T (.someSI G p i) trivial (by
    intro j hj
    simp only [ProofRule.premises,List.mem_cons,List.not_mem_nil,or_false] at hj
    subst j; exact ih)
  | @someSE G p q d e ih iq => exact proofRows_concat T (.someSE G p q) trivial (by
    intro j hj
    simp only [ProofRule.premises,List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl
    · exact ih
    · exact iq)
  | @eqNI G a => exact proofRows_concat T (.eqNI G a) trivial (by simp [ProofRule.premises])
  | @eqNE G a b p d e ih iq => exact proofRows_concat T (.eqNE G p a b) trivial (by
    intro j hj
    simp only [ProofRule.premises,List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl
    · exact ih
    · exact iq)
  | @eqSI G i => exact proofRows_concat T (.eqSI G i) trivial (by simp [ProofRule.premises])
  | @eqSE G i j p d e ih iq => exact proofRows_concat T (.eqSE G p i j) trivial (by
    intro j hj
    simp only [ProofRule.premises,List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl
    · exact ih
    · exact iq)
  | @boundedUnfold G v d ih => exact proofRows_concat T (.boundedUnfold G v) trivial (by
    intro j hj
    simp only [ProofRule.premises,List.mem_cons,List.not_mem_nil,or_false] at hj
    subst j; exact ih)
  | @boundedFold G v d ih => exact proofRows_concat T (.boundedFold G v) trivial (by
    intro j hj
    simp only [ProofRule.premises,List.mem_cons,List.not_mem_nil,or_false] at hj
    subst j; exact ih)

theorem proofRows_iff (T : Theory) (G : List FullFormula) (p : FullFormula) :
    Derives T G p ↔ ∃ rs,ProofRowsGood T rs ∧ (G,p)∈rs.map ProofRule.conclusion :=
  ⟨proofRows_complete T,fun ⟨rs,h,hm⟩=>proofRows_sound T rs h (G,p) hm⟩

#print axioms proofRule_sound
#print axioms proofRows_sound
#print axioms proofRows_append
#print axioms proofRows_concat
#print axioms proofRows_complete
#print axioms proofRows_iff
end ATG.GuardedResourcePrograms
