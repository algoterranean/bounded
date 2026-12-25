import PaperIIIActualKFiniteLattice

namespace ATGPaperIIIActualMixedCut
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.GuardedResourcePrograms ATG.PaperIIICatalan
noncomputable section

def KPoint.join (u v:KPoint) : KPoint :=
  ⟨max u.s v.s,max u.t v.t,u.tpos.trans_le (le_max_left _ _),
    max_le_max u.tle v.tle,max_lt u.sproper v.sproper⟩

def KPoint.meet (u v:KPoint) : KPoint :=
  ⟨min u.s v.s,min u.t v.t,lt_min u.tpos v.tpos,
    min_le_min u.tle v.tle,(min_le_left _ _).trans_lt u.sproper⟩

/-- Actual deductive join of two literal K theories is their coordinate
    maximum. Both directions are finite proof transformations; not an
    assumed lattice operation on parameters. -/
theorem actualK_deductive_join (p:Nat) (u v:KPoint) (z:FullFormula) :
    Provable (fun f=>Provable (actualKCut p u.s u.t) f ∨ Provable (actualKCut p v.s v.t) f) z ↔
      Provable (actualKCut p (u.join v).s (u.join v).t) z := by
  constructor
  · intro H
    apply derives_replace _ H
    intro f hf
    rcases hf with hu|hv
    · exact derives_mono (K_ax_mono p (le_max_left _ _) (le_max_left _ _)) hu
    · exact derives_mono (K_ax_mono p (le_max_right _ _) (le_max_right _ _)) hv
  · intro H
    apply derives_replace _ H
    intro f hf
    rcases hf with hv|⟨a,d,k,ha,hd,had,hr,rfl⟩|⟨a,d,ha,hd,had,hr,rfl⟩
    · exact .axiomOf (Or.inl (.axiomOf (Or.inl hv)))
    · have h:rate a d<max u.s v.s:=hr
      rcases lt_max_iff.mp h with h|h
      · exact .axiomOf (Or.inl (.axiomOf (Or.inr (Or.inl ⟨a,d,k,ha,hd,had,h,rfl⟩))))
      · exact .axiomOf (Or.inr (.axiomOf (Or.inr (Or.inl ⟨a,d,k,ha,hd,had,h,rfl⟩))))
    · have h:rate a d<max u.t v.t:=hr
      rcases lt_max_iff.mp h with h|h
      · exact .axiomOf (Or.inl (.axiomOf (Or.inr (Or.inr ⟨a,d,ha,hd,had,h,rfl⟩))))
      · exact .axiomOf (Or.inr (.axiomOf (Or.inr (Or.inr ⟨a,d,ha,hd,had,h,rfl⟩))))

/-- Crossed actual K meet has a closed common theorem missing at the
    coordinatewise minimum. It is the disjunction of a genuine prime
    probe and a genuine single B probe, using common-model omission. -/
theorem actualK_crossed_meet (p q:Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q)
    (u v:KPoint) (hs:u.s<v.s) (ht:v.t<u.t) :
    ∃ z:FullFormula,fullScoped 0 0 z ∧ Provable (actualKCut p u.s u.t) z ∧
      Provable (actualKCut p v.s v.t) z ∧ ¬Provable (actualKCut p (u.meet v).s (u.meet v).t) z := by
  obtain ⟨a,d,ha,hd,had,hl,hh⟩:=exists_rate_between (u.tpos.le.trans u.tle) hs v.sproper.le
  obtain ⟨b,e,hb,he,hbe,hlb,hhb⟩:=exists_rate_between v.tpos.le ht (u.tle.trans u.sproper.le)
  let x:WideProbe:=⟨0,a,d,ha,had.le⟩
  let y:WideProbe:=⟨0,b,e,hb,hbe.le⟩
  let L:List KAtom:=[(false,x),(true,y)]
  let z:=disjunction (L.map (KAtom.formula p))
  have hz:fullScoped 0 0 z:=by
    change fullScoped 0 0 (.or (x.Hsentence p) (.or y.Bsentence .falsum))
    exact ⟨universalClose_closed _,universalClose_closed _,trivial⟩
  refine ⟨z,hz,?_,?_,?_⟩
  · apply (actualK_clause_exact p q hpq u L).mpr
    exact ⟨(true,y),by simp [L],hhb⟩
  · apply (actualK_clause_exact p q hpq v L).mpr
    exact ⟨(false,x),by simp [L],hh⟩
  · intro H
    obtain ⟨w,hw,ha⟩:=(actualK_clause_exact p q hpq (u.meet v) L).mp H
    have hx:(u.meet v).s=u.s:=min_eq_left hs.le
    have hy:(u.meet v).t=v.t:=min_eq_right ht.le
    simp only [L,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl
    · have hwrong:x.rate<(u.meet v).s:=ha
      rw [hx] at hwrong
      exact not_lt_of_ge hl.le hwrong
    · have hwrong:y.rate<(u.meet v).t:=ha
      rw [hy] at hwrong
      exact not_lt_of_ge hlb.le hwrong

end
end ATGPaperIIIActualMixedCut

#print axioms ATGPaperIIIActualMixedCut.actualK_deductive_join
#print axioms ATGPaperIIIActualMixedCut.actualK_crossed_meet
