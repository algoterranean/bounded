import Power2541
namespace ATG.PAResearch.L2541
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533
open Arithmetic (feval beta push)
variable (A:Arithmetic) (P:ModelsPA A)
local notation "C0" => core_of_literal_PA A P
local notation "E" => expanded A C0
local notation "H" => expanded_base A C0
local notation "I" => expanded_induction A C0

include P in
theorem clip_of_ge (x τ:A.α) (h:leP A τ x) : clip A x τ=τ :=
  (min_relation A P x τ τ).mp (Or.inr ⟨h,rfl⟩) |>.symm

theorem clip_of_le (x τ:A.α) (h:leP A x τ) : clip A x τ=x := by
  classical
  simp [clip,h]

include P in
theorem clip_mul (b x τ:A.α) (hb:leP A (oneA A) b) :
    clip A (A.mul b (clip A x τ)) τ=clip A (A.mul b x) τ := by
  by_cases h:leP A x τ
  · rw [clip_of_le A _ _ h]
  · have hτ:= (ATG.PAResearch.L2525.le_total A C0 _ _).resolve_left h
    have ht:leP A τ (A.mul b τ):=by
      have hx:=mul_mono_left A C0 _ _ τ hb
      change leP A (A.mul τ (A.succ A.zero)) (A.mul τ b) at hx
      rw [mul_one A C0,mul_comm A C0 τ b] at hx
      exact hx
    have ht':leP A τ (A.mul b x):=by
      have hx:=mul_mono_left A C0 _ _ b hτ
      exact le_trans A C0 _ _ _ ht hx
    rw [clip_of_ge A P _ _ hτ,clip_of_ge A P _ _ ht,clip_of_ge A P _ _ ht']

-- Induction assertion equating paid capped row to min(uncapped power,τ).
-- Free i,d,a,c,r,s,τ.
def clipEqD : DFormula :=
  .imp (dle (.var 0) (.var 1))
    (.ex (.ex (dand (dand
      (dbeta (.var 4) (.var 5) (.var 2) (.var 1))
      (dbeta (.var 6) (.var 7) (.var 2) (.var 0)))
      (dor (dand (dle (.var 0) (.var 8)) (.eq (.var 1) (.var 0)))
           (dand (dle (.var 8) (.var 0)) (.eq (.var 1) (.var 8)))))))

def clipEnv (d a c r s τ:A.α) : A.Env
  | 0=>d
  | 1=>a
  | 2=>c
  | 3=>r
  | 4=>s
  | _=>τ

theorem clipEq_eval (i d a c r s τ:A.α) :
    feval E (push i (clipEnv A d a c r s τ)) clipEqD ↔
      (leP A i d→beta E a c i=clip A (beta E r s i) τ) := by
  unfold clipEqD
  change (feval E _ (dle (.var 0) (.var 1))→∃x y,feval E
      (push y (push x (push i (clipEnv A d a c r s τ)))) (dand _ _))↔_
  rw [Arithmetic.dle_eval E H]
  constructor
  · intro h hi
    obtain ⟨x,y,hh⟩:=h hi
    rw [Arithmetic.dand_eval,Arithmetic.dand_eval,Arithmetic.dbeta_eval E H,Arithmetic.dbeta_eval E H,
      Arithmetic.dor_eval,Arithmetic.dand_eval,Arithmetic.dand_eval,Arithmetic.dle_eval E H,Arithmetic.dle_eval E H] at hh
    have hx:x=beta E a c i :=hh.1.1
    have hy:y=beta E r s i :=hh.1.2
    have hm:(leP A y τ ∧ x=y)∨(leP A τ y ∧ x=τ):=hh.2
    rw [←hx,←hy]
    exact (min_relation A P _ _ _).mp hm
  · intro h hi
    refine ⟨beta E a c i,beta E r s i,?_⟩
    rw [Arithmetic.dand_eval,Arithmetic.dand_eval,Arithmetic.dbeta_eval E H,Arithmetic.dbeta_eval E H,
      Arithmetic.dor_eval,Arithmetic.dand_eval,Arithmetic.dand_eval,Arithmetic.dle_eval E H,Arithmetic.dle_eval E H]
    exact ⟨⟨rfl,rfl⟩,(min_relation A P _ _ _).mpr (h hi)⟩

theorem cap_compare (b τ d a c r s:A.α) (hb:leP A (oneA A) b)
    (hτ:leP A (oneA A) τ) (hc:CapSeq A P b τ d a c) (hp:PowSeq A P b d r s) :
    ∀ i,leP A i d→beta E a c i=clip A (beta E r s i) τ := by
  let ρ:=clipEnv A d a c r s τ
  have h0:feval E (push A.zero ρ) clipEqD := by
    apply (clipEq_eval A P _ _ _ _ _ _ _).mpr
    intro _
    rw [hc.1,hp.1,clip_of_le A _ _ hτ]
  have step (i:A.α) (hi:feval E (push i ρ) clipEqD) :
      feval E (push (A.succ i) ρ) clipEqD := by
    apply (clipEq_eval A P _ _ _ _ _ _ _).mpr
    intro hn
    have hlt:ltP A i d:=(succ_le_lt A C0 _ _).mp hn
    have he:beta E a c i=clip A (beta E r s i) τ:=
      (clipEq_eval A P _ _ _ _ _ _ _).mp hi (lt_le A _ _ hlt)
    rw [hc.2.2.2 _ hlt,hp.2 _ hlt,he,clip_mul A P _ _ _ hb]
  intro i hi
  exact (clipEq_eval A P _ _ _ _ _ _ _).mp (I clipEqD ρ h0 step i) hi

theorem cap_implies_pow_bound (b τ d a c:A.α)
    (hb:leP A (oneA A) b) (hτ:leP A (oneA A) τ)
    (hc:CapSeq A P b τ d a c) :
    ∃ y,PowGraph A P b d y ∧ leP A τ y := by
  obtain ⟨r,s,hp⟩:=actual_pow_total A P b d
  have he:=cap_compare A P b τ d a c r s hb hτ hc hp d (ATG.PAResearch.L2525.le_refl A C0 _)
  rw [hc.2.1] at he
  refine ⟨beta E r s d,⟨r,s,hp,rfl⟩,?_⟩
  rcases (min_relation A P _ _ _).mpr he with ⟨_,he⟩|⟨h,_⟩
  · rw [he]; exact ATG.PAResearch.L2525.le_refl A C0 _
  · exact h

#print axioms clip_mul
#print axioms cap_compare
#print axioms cap_implies_pow_bound
end ATG.PAResearch.L2541
