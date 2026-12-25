import GuardedSemanticEffectiveCuts

namespace ATG.GuardedResourcePrograms
open ATG.TwoSorted ATG.TwoSorted.FullFormula
noncomputable section

/-- A genuine partial recursive lower-cut tester has a code whose bounded
    evaluator search semidecides the same strict proper rational cut. -/
theorem cut_machine_code {x : ℝ} (h : CEParetoCut x) :
    ∃ c : Nat.Partrec.Code,∀ a d,0<a→a<d→
      ((∃ k,(Nat.Partrec.Code.evaln k c (Nat.pair a d)).isSome)↔rate a d<x) := by
  obtain ⟨f,hf,hcut⟩ := h
  have hg : Partrec (fun n : Nat=>f n.unpair) := hf.comp Computable.unpair
  obtain ⟨c,hc⟩ := Nat.Partrec.Code.exists_code.mp (Partrec.nat_iff.mp hg)
  refine ⟨c,?_⟩
  intro a d ha had
  rw [←hcut a d ha had]
  constructor
  · rintro ⟨k,hk⟩
    obtain ⟨y,hy⟩ := Option.isSome_iff_exists.mp hk
    have hy' : y∈c.eval (Nat.pair a d) := Nat.Partrec.Code.evaln_complete.mpr ⟨k,by simp [hy]⟩
    rw [hc] at hy'
    simp only [Nat.unpair_pair] at hy'
    exact hy'.1
  · intro hdom
    have hy := Part.get_mem hdom
    have he : (f (a,d)).get hdom∈c.eval (Nat.pair a d) := by
      rw [hc]
      simpa only [Nat.unpair_pair] using hy
    obtain ⟨k,hk⟩ := Nat.Partrec.Code.evaln_complete.mp he
    exact ⟨k,Option.isSome_iff_exists.mpr ⟨_,hk⟩⟩

def bracketOK (a d b e k : Nat) : Prop :=
  0<a ∧ a<d ∧ 0<b ∧ b<e ∧ k*d*e < (a*e+b*d)*(k+1)

instance (a d b e k : Nat) : Decidable (bracketOK a d b e k) := by
  unfold bracketOK
  infer_instance

theorem bracket_fraction_iff {a d b e k : Nat} (hd : 0<d) (he : 0<e) :
    k*d*e < (a*e+b*d)*(k+1) ↔ (k:ℝ)/(k+1)<rate a d+rate b e := by
  have hd' : (0:ℝ)<d := by exact_mod_cast hd
  have he' : (0:ℝ)<e := by exact_mod_cast he
  have hk' : (0:ℝ)<(k:ℝ)+1 := by positivity
  unfold rate
  rw [div_add_div _ _ hd'.ne' he'.ne',div_lt_div_iff₀ hk' (mul_pos hd' he')]
  exact_mod_cast (show k*d*e < (a*e+b*d)*(k+1) ↔ k*(d*e)<(a*e+d*b)*(k+1) by rw [Nat.mul_assoc,Nat.mul_comm d b])

def bracketSearch (c₁ c₂ : Nat.Partrec.Code) (k j : Nat) : Option (Nat×Nat) :=
  let ad := j.unpair.1.unpair
  let be := j.unpair.2.unpair.1.unpair
  let tm := j.unpair.2.unpair.2.unpair
  if bracketOK ad.1 ad.2 be.1 be.2 k ∧
      (Nat.Partrec.Code.evaln tm.1 c₁ (Nat.pair ad.1 ad.2)).isSome ∧
      (Nat.Partrec.Code.evaln tm.2 c₂ (Nat.pair be.1 be.2)).isSome
  then some be else none

theorem bracketSearch_prim (c₁ c₂ : Nat.Partrec.Code) : Primrec₂ (bracketSearch c₁ c₂) := by
  let ctx := Nat×Nat
  have hk : Primrec (fun x : ctx=>x.1) := Primrec.fst
  have hj : Primrec (fun x : ctx=>x.2.unpair) := Primrec.unpair.comp Primrec.snd
  have had : Primrec (fun x : ctx=>x.2.unpair.1.unpair) := Primrec.unpair.comp (Primrec.fst.comp hj)
  have hbe' : Primrec (fun x : ctx=>x.2.unpair.2.unpair) := Primrec.unpair.comp (Primrec.snd.comp hj)
  have hbe : Primrec (fun x : ctx=>x.2.unpair.2.unpair.1.unpair) :=
    Primrec.unpair.comp (Primrec.fst.comp hbe')
  have htm : Primrec (fun x : ctx=>x.2.unpair.2.unpair.2.unpair) :=
    Primrec.unpair.comp (Primrec.snd.comp hbe')
  have ha := Primrec.fst.comp had
  have hd := Primrec.snd.comp had
  have hb := Primrec.fst.comp hbe
  have he := Primrec.snd.comp hbe
  have htm₁ := Primrec.fst.comp htm
  have htm₂ := Primrec.snd.comp htm
  have hp₁ := Primrec.nat_lt.comp (Primrec.const 0) ha
  have hp₂ := Primrec.nat_lt.comp ha hd
  have hp₃ := Primrec.nat_lt.comp (Primrec.const 0) hb
  have hp₄ := Primrec.nat_lt.comp hb he
  have hlt := Primrec.nat_lt.comp (Primrec.nat_mul.comp (Primrec.nat_mul.comp hk hd) he)
    (Primrec.nat_mul.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp ha he) (Primrec.nat_mul.comp hb hd))
      (Primrec.succ.comp hk))
  have hpred : PrimrecPred (fun x : ctx=>bracketOK (x.2.unpair.1.unpair.1) (x.2.unpair.1.unpair.2)
      (x.2.unpair.2.unpair.1.unpair.1) (x.2.unpair.2.unpair.1.unpair.2) x.1) :=
    hp₁.and (hp₂.and (hp₃.and (hp₄.and hlt)))
  have hc₁ := Nat.Partrec.Code.primrec_evaln.comp
    ((htm₁.pair (Primrec.const c₁)).pair (Primrec₂.natPair.comp ha hd))
  have hc₂ := Nat.Partrec.Code.primrec_evaln.comp
    ((htm₂.pair (Primrec.const c₂)).pair (Primrec₂.natPair.comp hb he))
  have h₁ : PrimrecPred (fun x : ctx => (Nat.Partrec.Code.evaln x.2.unpair.2.unpair.2.unpair.1 c₁
      (Nat.pair x.2.unpair.1.unpair.1 x.2.unpair.1.unpair.2)).isSome = true) :=
    Primrec.primrecPred ((Primrec.option_isSome.comp hc₁).of_eq (fun x=>by simp))
  have h₂ : PrimrecPred (fun x : ctx => (Nat.Partrec.Code.evaln x.2.unpair.2.unpair.2.unpair.2 c₂
      (Nat.pair x.2.unpair.2.unpair.1.unpair.1 x.2.unpair.2.unpair.1.unpair.2)).isSome = true) :=
    Primrec.primrecPred ((Primrec.option_isSome.comp hc₂).of_eq (fun x=>by simp))
  exact Primrec.ite (hpred.and (h₁.and h₂)) (Primrec.option_some.comp hbe) (Primrec.const none)

theorem bracket_success {x : ℝ} (hx : 0<x) (hx1 : x<1) (k : Nat) :
    ∃ a d b e : Nat,bracketOK a d b e k ∧ rate a d<1-x ∧ rate b e<x := by
  let eps : ℝ := 1/(2*((k:ℝ)+1))
  have heps : 0<eps := by dsimp [eps]; positivity
  have h₁ : max 0 (1-x-eps)<1-x := max_lt (by linarith) (by linarith)
  have h₂ : max 0 (x-eps)<x := max_lt hx (by linarith)
  obtain ⟨a,d,ha,hd,had,hl₁,hu₁⟩ := exists_rate_between (le_max_left _ _) h₁ (by linarith)
  obtain ⟨b,e,hb,he,hbe,hl₂,hu₂⟩ := exists_rate_between (le_max_left _ _) h₂ hx1.le
  have hlo₁ : 1-x-eps<rate a d := (le_max_right _ _).trans_lt hl₁
  have hlo₂ : x-eps<rate b e := (le_max_right _ _).trans_lt hl₂
  have hunit : (k:ℝ)/(k+1)+2*eps=1 := by
    dsimp [eps]
    field_simp
    <;> ring
  have hlt : (k:ℝ)/(k+1)<rate a d+rate b e := by linarith
  exact ⟨a,d,b,e,⟨ha,had,hb,hbe,(bracket_fraction_iff hd he).mpr hlt⟩,hu₁,hu₂⟩

/-- Computable positive rational approximants from below with guaranteed
    precision 1/(k+1). This is a standard equivalent real computability
    specification, without an unbounded or oracle search in the output. -/
def ComputableParetoReal (x : ℝ) : Prop :=
  ∃ f : Nat→Nat×Nat,Computable f ∧ ∀ k,
    0<(f k).1 ∧ (f k).1<(f k).2 ∧ rate (f k).1 (f k).2<x ∧
      x-rate (f k).1 (f k).2<1/((k:ℝ)+1)

theorem complementary_cuts_computable {x : ℝ} (hx : 0<x) (hx1 : x<1)
    (h₁ : CEParetoCut (1-x)) (h₂ : CEParetoCut x) : ComputableParetoReal x := by
  obtain ⟨c₁,hc₁⟩ := cut_machine_code h₁
  obtain ⟨c₂,hc₂⟩ := cut_machine_code h₂
  have Htotal (k : Nat) : (Nat.rfindOpt (bracketSearch c₁ c₂ k)).Dom := by
    obtain ⟨a,d,b,e,hOK,hlo,hhi⟩ := bracket_success hx hx1 k
    obtain ⟨t₁,ht₁⟩ := (hc₁ a d hOK.1 hOK.2.1).mpr hlo
    obtain ⟨t₂,ht₂⟩ := (hc₂ b e hOK.2.2.1 hOK.2.2.2.1).mpr hhi
    apply Nat.rfindOpt_dom.mpr
    exact ⟨Nat.pair (Nat.pair a d) (Nat.pair (Nat.pair b e) (Nat.pair t₁ t₂)),(b,e),by
      simp [bracketSearch,Nat.unpair_pair,hOK,ht₁,ht₂]⟩
  let f : Nat→Nat×Nat := fun k=>(Nat.rfindOpt (bracketSearch c₁ c₂ k)).get (Htotal k)
  have hcomp : Computable f := by
    apply (Partrec.rfindOpt (bracketSearch_prim c₁ c₂).to_comp).of_eq
    intro k
    exact (Part.some_get (Htotal k)).symm
  refine ⟨f,hcomp,?_⟩
  intro k
  obtain ⟨j,hj⟩ := Nat.rfindOpt_spec (Part.get_mem (Htotal k))
  unfold bracketSearch at hj
  dsimp only at hj
  split at hj
  · rename_i h
    have hbe : f k=j.unpair.2.unpair.1.unpair := by
      have hh := (Option.mem_def).mp hj
      exact (Option.some.inj hh).symm
    rw [hbe]
    let a:=j.unpair.1.unpair.1
    let d:=j.unpair.1.unpair.2
    let b:=j.unpair.2.unpair.1.unpair.1
    let e:=j.unpair.2.unpair.1.unpair.2
    have hOK : bracketOK a d b e k := h.1
    have ha : 0<a := hOK.1
    have had : a<d := hOK.2.1
    have hb : 0<b := hOK.2.2.1
    have hbe' : b<e := hOK.2.2.2.1
    have hlo := (hc₁ a d ha had).mp ⟨_,h.2.1⟩
    have hhi := (hc₂ b e hb hbe').mp ⟨_,h.2.2⟩
    have hh := (bracket_fraction_iff (ha.trans had) (hb.trans hbe')).mp hOK.2.2.2.2
    have heq : (k:ℝ)/(k+1)+1/(k+1)=1 := by field_simp
    exact ⟨hb,hbe',hhi,by linarith⟩
  · simp at hj

theorem mixedPareto_effective_consequences_computable (p q : Nat) [Fact p.Prime] [Fact q.Prime]
    (hpq : p≠q) (x : ParetoParameter)
    (h : GodelEnumerable (closedMixedPareto p q x)) : ComputableParetoReal x.val := by
  have hx₁ : 0<x.val := x.property.1
  have hx₂ : x.val<1/3 := x.property.2
  obtain ⟨h₁,h₂⟩ := mixedClosed_enumeration_recovers_cuts p q hpq
    (by linarith : 0<1-x.val) hx₁ (by linarith) (by linarith)
    (by linarith : (0:ℝ)≤1-x.val) hx₁.le h
  exact complementary_cuts_computable hx₁ (by linarith) h₁ h₂

theorem semanticPareto_effective_consequences_computable (p q : Nat) [Fact p.Prime] [Fact q.Prime]
    (hpq : p≠q) (x : ParetoParameter)
    (h : GodelEnumerable (semanticMixedPareto p q x)) : ComputableParetoReal x.val := by
  have hx₁ : 0<x.val := x.property.1
  have hx₂ : x.val<1/3 := x.property.2
  obtain ⟨h₁,h₂⟩ := semanticMixed_enumeration_recovers_cuts p q hpq
    (by linarith : 0<1-x.val) hx₁ (by linarith) (by linarith)
    (by linarith : (0:ℝ)≤1-x.val) hx₁.le h
  exact complementary_cuts_computable hx₁ (by linarith) h₁ h₂

#print axioms cut_machine_code
#print axioms bracket_fraction_iff
#print axioms bracketSearch_prim
#print axioms bracket_success
#print axioms complementary_cuts_computable
#print axioms mixedPareto_effective_consequences_computable
#print axioms semanticPareto_effective_consequences_computable
end
end ATG.GuardedResourcePrograms
