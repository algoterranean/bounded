import PAOrder2525
namespace ATG.PAResearch.L2525
open PNP.Meta.PA ATG.PAResearch.L2517
open Arithmetic (feval teval push)
variable (A : Arithmetic)

def DivRel (x n q r:A.α) : Prop :=
  x=A.add (A.mul n q) r ∧ ltP A r n

-- Literal formula, free x=0,n=1. Exist quotient q then remainder r.
def divisionD : DFormula :=
  .ex (.ex (dand
    (.eq (.var 2) (.add (.mul (.var 3) (.var 1)) (.var 0)))
    (dlt (.var 0) (.var 3))))

theorem divisionD_exact (ρ:A.Env) :
    feval A ρ divisionD↔∃ q r,DivRel A (ρ 0) (ρ 1) q r := by
  unfold divisionD
  change (∃ q r,feval A (push r (push q ρ)) (dand _ _))↔_
  constructor
  · rintro ⟨q,r,h⟩
    rw [Arithmetic.dand_eval,dlt_eval_pure] at h
    exact ⟨q,r,h⟩
  · rintro ⟨q,r,h⟩
    refine ⟨q,r,?_⟩
    rw [Arithmetic.dand_eval,dlt_eval_pure]
    exact h

theorem div_exists (C:Core A) (x n:A.α) (hn:ltP A A.zero n) :
    ∃ q r,DivRel A x n q r := by
  let ρ:=env1 A n
  have hs:∀ i,feval A (push i ρ) divisionD↔∃ q r,DivRel A i n q r :=
    fun i=>divisionD_exact A _
  have hb:feval A (push A.zero ρ) divisionD := by
    apply (hs _).mpr
    refine ⟨A.zero,A.zero,?_,hn⟩
    rw [C.mul0,C.add0]
  have step (i:A.α) (hi:feval A (push i ρ) divisionD) :
      feval A (push (A.succ i) ρ) divisionD := by
    obtain ⟨q,r,he,hr⟩:=(hs _).mp hi
    apply (hs _).mpr
    have hle:leP A (A.succ r) n:=(succ_le_lt A C _ _).mpr hr
    rcases (le_lt_or_eq A C _ _).mp hle with hlt|heq
    · refine ⟨q,A.succ r,?_,hlt⟩
      rw [C.addS,←he]
    · refine ⟨A.succ q,A.zero,?_,hn⟩
      rw [C.add0,C.mulS,←heq,C.addS,he,heq]
  exact (hs _).mp (C.induction divisionD ρ hb step x)

theorem div_bound (C:Core A) (x n q r:A.α) (h:DivRel A x n q r) :
    leP A (A.mul n q) x ∧ ltP A x (A.mul n (A.succ q)) := by
  obtain ⟨he,hr⟩:=h
  constructor
  · exact ⟨r,he.symm⟩
  · rw [C.mulS,he]
    exact add_lt_mono_left A C _ _ _ hr

theorem div_quot_unique (C:Core A) (x n q r q' r':A.α)
    (h:DivRel A x n q r) (h':DivRel A x n q' r') : q=q' := by
  have hbound:=div_bound A C x n q r h
  have hbound':=div_bound A C x n q' r' h'
  rcases trichotomy A C q q' with hlt|he|hlt
  · have hm:leP A (A.mul n (A.succ q)) (A.mul n q') :=
      mul_mono_left A C _ _ _ ((succ_le_lt A C _ _).mpr hlt)
    exact False.elim (lt_not_le A C _ _ hbound.2 (le_trans A C _ _ _ hm hbound'.1))
  · exact he
  · have hm:leP A (A.mul n (A.succ q')) (A.mul n q) :=
      mul_mono_left A C _ _ _ ((succ_le_lt A C _ _).mpr hlt)
    exact False.elim (lt_not_le A C _ _ hbound'.2 (le_trans A C _ _ _ hm hbound.1))

theorem div_unique (C:Core A) (x n q r q' r':A.α)
    (h:DivRel A x n q r) (h':DivRel A x n q' r') : q=q'∧r=r' := by
  have hq:=div_quot_unique A C x n q r q' r' h h'
  subst q'
  exact ⟨rfl,add_cancel_left A C _ _ _ (h.1.symm.trans h'.1)⟩

noncomputable def qval (C:Core A) (x n:A.α) (hn:ltP A A.zero n) : A.α :=
  Classical.choose (div_exists A C x n hn)
noncomputable def rval (C:Core A) (x n:A.α) (hn:ltP A A.zero n) : A.α :=
  Classical.choose (Classical.choose_spec (div_exists A C x n hn))

theorem div_selected (C:Core A) (x n:A.α) (hn:ltP A A.zero n) :
    DivRel A x n (qval A C x n hn) (rval A C x n hn) :=
  Classical.choose_spec (Classical.choose_spec (div_exists A C x n hn))

noncomputable def intendedRem (C:Core A) (x n:A.α) : A.α := by
  classical
  exact if hn:ltP A A.zero n then rval A C x n hn else x

noncomputable def intendedDiv (C:Core A) (x n:A.α) : A.α := by
  classical
  exact if hn:ltP A A.zero n then qval A C x n hn else A.zero

theorem intended_div_graph (C:Core A) (x n:A.α) (hn:ltP A A.zero n) :
    DivRel A x n (intendedDiv A C x n) (intendedRem A C x n) := by
  classical
  simpa [intendedDiv,intendedRem,hn] using div_selected A C x n hn

theorem remainder_unique (C:Core A) (x n r:A.α) (hn:ltP A A.zero n) :
    (((∃ q,x=A.add (A.mul n q) r)∧ltP A r n)↔r=intendedRem A C x n) := by
  constructor
  · rintro ⟨⟨q,hq⟩,hr⟩
    exact (div_unique A C x n q r _ _ ⟨hq,hr⟩ (intended_div_graph A C x n hn)).2
  · rintro rfl
    have h:=intended_div_graph A C x n hn
    exact ⟨⟨_,h.1⟩,h.2⟩

-- Actual comparison graph for the selected quotient, no external division
-- primitive is assumed in the pure Peano model.
theorem quotient_range (C:Core A) (x n q:A.α) (hn:ltP A A.zero n) :
    (leP A (A.mul n q) x∧ltP A x (A.add (A.mul n q) n))↔
      q=intendedDiv A C x n := by
  let q0:=intendedDiv A C x n
  have hb:=div_bound A C x n q0 _ (intended_div_graph A C x n hn)
  constructor
  · intro h
    rcases trichotomy A C q q0 with hlt|he|hlt
    · have hm:leP A (A.mul n (A.succ q)) (A.mul n q0):=
        mul_mono_left A C _ _ _ ((succ_le_lt A C _ _).mpr hlt)
      rw [C.mulS] at hm
      exact False.elim (lt_not_le A C _ _ h.2 (le_trans A C _ _ _ hm hb.1))
    · exact he
    · have hm:leP A (A.mul n (A.succ q0)) (A.mul n q):=
        mul_mono_left A C _ _ _ ((succ_le_lt A C _ _).mpr hlt)
      exact False.elim (lt_not_le A C _ _ hb.2 (le_trans A C _ _ _ hm h.1))
  · rintro rfl
    rw [C.mulS] at hb
    exact hb

#print axioms divisionD_exact
#print axioms div_exists
#print axioms div_unique
#print axioms intended_div_graph
#print axioms remainder_unique
#print axioms quotient_range
end ATG.PAResearch.L2525
