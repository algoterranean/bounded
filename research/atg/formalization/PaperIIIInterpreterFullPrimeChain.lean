import PaperIIIInterpreterCrossPlacement

namespace ATGPaperIIIInterpreterFullPrimeChain
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.MonotoneTV0
open ATGPaperIIINativeOnly ATGPaperIIIInterpreterSchedule ATGPaperIIIInterpreterGrant
open ATGPaperIIIInterpreterSyntacticChain ATGPaperIIIInterpreterModularStages ATGPaperIIIInterpreterModularOmission
open ATGPaperIIIInterpreterCrossPlacement ATG.GuardedResourcePrograms
noncomputable section

theorem strict_compose {S T U : Theory} (h : ProofStrict S T) (k : ProofIncl T U) :
    ProofStrict S U :=
  ⟨fun z hz=>k z (h.1 z hz),fun H=>h.2 (fun z hz=>H z (k z hz))⟩

theorem strict_precompose {S T U : Theory} (h : ProofIncl S T) (k : ProofStrict T U) :
    ProofStrict S U :=
  ⟨fun z hz=>k.1 z (h z hz),fun H=>k.2 (fun z hz=>h z (H z hz))⟩

/-- Strict lower chain including its full modular anchor endpoint. -/
theorem lower_strict_syntax (p : Nat) [Fact p.Prime]
    {a d b e : Nat} (ha:0<a) (hd:0<d) (he:0<e) (hab:a*e<b*d) (hbe:b≤e) :
    ProofStrict (modLower p a d) (modLower p b e) := by
  by_cases h : b<e
  · exact lower_strict_syntax_proper p ha hd he hab h
  · have hEq:b=e:=by omega
    subst b
    have had:a<d := by
      by_contra! h
      have hh := Nat.mul_le_mul_right e h
      rw [Nat.mul_comm d e] at hh
      omega
    have hcross : a*(2*d)<(a+d)*d := by
      have hh:=Nat.mul_lt_mul_of_pos_right had hd
      rw [Nat.mul_comm 2 d,←Nat.mul_assoc,Nat.add_mul];omega
    have hcross' : (a+d)*e≤e*(2*d) := by
      rw [Nat.add_mul,Nat.mul_comm e (2*d),Nat.mul_assoc]
      have hh:=Nat.mul_le_mul_right e had.le
      omega
    exact strict_compose (lower_strict_syntax_proper p ha hd (by omega) hcross (by omega))
      (lower_proof_mono p (a+d) (2*d) e e (by omega) hcross')

theorem lower_strict_base (p : Nat) [Fact p.Prime]
    {a d : Nat} (ha:0<a) (hd:0<d) (had:a≤d) :
    ProofStrict V0.Axiom (modLower p a d) := by
  have hcross : a*d<a*(2*d) := by
    have hh:=Nat.mul_pos ha hd
    rw [Nat.mul_comm 2 d,←Nat.mul_assoc];omega
  exact strict_precompose (base_into_lower p a (2*d))
    (lower_strict_syntax p ha (by omega) hd hcross had)

theorem lower_strict_anchor (p : Nat) [Fact p.Prime]
    {a d : Nat} (ha:0<a) (hd:0<d) (had:a<d) :
    ProofStrict (modLower p a d) (modAnchor p) := by
  have h:=lower_strict_syntax p ha hd (by decide : 0<1) (by simp;omega : a*1<1*d) (by decide : 1≤1)
  exact ⟨anchor_contains_lower p a d,fun H=>h.2 (fun z hz=>H _ (anchor_contains_lower p 1 1 _ hz))⟩

theorem anchor_strict_upper (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q)
    {a d : Nat} (ha:0<a) (hd:0<d) (had:a≤d) : ProofStrict (modAnchor p) (modUpper p a d) := by
  refine ⟨anchor_into_upper p a d,?_⟩
  intro H
  have hq:=lower_contains_B_of_rate q a d a d (Fact.out : q.Prime).pos ha ha hd (Nat.le_refl _)
  exact anchor_omit_opposite_guard p q hpq ha hd had
    (H _ (B_into_upper p a d _ (hq _ (lower_contains_guard q a d))))

theorem upper_strict_top (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q)
    {a d : Nat} (ha:0<a) (hd:0<d) (had:a<d) : ProofStrict (modUpper p a d) TV0Axiom := by
  have h:=upper_strict_syntax p q hpq ha hd (by decide : 0<1) (by simp;omega : a*1<1*d) (by decide : 1≤1)
  have hp := (Fact.out : p.Prime).pos
  exact ⟨fun z hz=>(B_one_upper_endpoint p hp z).mp (h.1 _ hz),
    fun H=>h.2 (fun z hz=>H _ ((B_one_upper_endpoint p hp z).mp hz))⟩

theorem lower_upper_strict (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q)
    {a d b e : Nat} (hb:0<b) (he:0<e) (hbe:b≤e) :
    ProofStrict (modLower p a d) (modUpper p b e) :=
  strict_precompose (anchor_contains_lower p a d) (anchor_strict_upper p q hpq hb he hbe)

/-- Midpoint density at every positive lower pair and every positive upper
    pair, including the full endpoints. Both halves use the rational
    mediant on the native scale (then rescale indices by 1/2). -/
theorem lower_dense_mediant (p : Nat) [Fact p.Prime]
    {a d b e : Nat} (ha:0<a) (hd:0<d) (he:0<e) (hab:a*e<b*d) (hbe:b≤e) :
    ProofStrict (modLower p a d) (modLower p (a+b) (d+e)) ∧
    ProofStrict (modLower p (a+b) (d+e)) (modLower p b e) := by
  have had:a<d:=by
    by_contra! h
    have h1:=Nat.mul_le_mul_right e h
    have h2:=Nat.mul_le_mul_right d hbe
    rw [Nat.mul_comm e d] at h2
    omega
  have h1:a*(d+e)<(a+b)*d:=by rw [Nat.mul_add,Nat.add_mul];omega
  have h2:(a+b)*e<b*(d+e):=by rw [Nat.add_mul,Nat.mul_add];omega
  exact ⟨lower_strict_syntax p ha hd (by omega) h1 (by omega),
    lower_strict_syntax p (by omega) (by omega) he h2 hbe⟩

theorem upper_dense_mediant (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q)
    {a d b e : Nat} (ha:0<a) (hd:0<d) (he:0<e) (hab:a*e<b*d) (hbe:b≤e) :
    ProofStrict (modUpper p a d) (modUpper p (a+b) (d+e)) ∧
    ProofStrict (modUpper p (a+b) (d+e)) (modUpper p b e) := by
  have had:a<d:=by
    by_contra! h
    have h1:=Nat.mul_le_mul_right e h
    have h2:=Nat.mul_le_mul_right d hbe
    rw [Nat.mul_comm e d] at h2
    omega
  have h1:a*(d+e)<(a+b)*d:=by rw [Nat.mul_add,Nat.add_mul];omega
  have h2:(a+b)*e<b*(d+e):=by rw [Nat.add_mul,Nat.mul_add];omega
  exact ⟨upper_strict_syntax p q hpq ha hd (by omega) h1 (by omega),
    upper_strict_syntax p q hpq (by omega) (by omega) he h2 hbe⟩

end
end ATGPaperIIIInterpreterFullPrimeChain
#print axioms ATGPaperIIIInterpreterFullPrimeChain.strict_compose
#print axioms ATGPaperIIIInterpreterFullPrimeChain.strict_precompose
#print axioms ATGPaperIIIInterpreterFullPrimeChain.lower_strict_syntax
#print axioms ATGPaperIIIInterpreterFullPrimeChain.lower_strict_base
#print axioms ATGPaperIIIInterpreterFullPrimeChain.lower_strict_anchor
#print axioms ATGPaperIIIInterpreterFullPrimeChain.anchor_strict_upper
#print axioms ATGPaperIIIInterpreterFullPrimeChain.upper_strict_top
#print axioms ATGPaperIIIInterpreterFullPrimeChain.lower_upper_strict
#print axioms ATGPaperIIIInterpreterFullPrimeChain.lower_dense_mediant
#print axioms ATGPaperIIIInterpreterFullPrimeChain.upper_dense_mediant
