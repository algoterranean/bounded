import CapExists2541
namespace ATG.PAResearch.L2549
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541
open Arithmetic (feval beta push)
variable (A:Arithmetic) (P:ModelsPA A)
local notation "C0" => core_of_literal_PA A P
local notation "E" => expanded A C0
local notation "H" => expanded_base A C0
local notation "B" => expanded_beta A C0
local notation "I" => expanded_induction A C0
local notation "Q" => expanded_half A C0
local notation "L" => expanded_length_laws A C0

-- Literal graph of an arbitrary halving quotient (not only endpoint one).
def divG : DFormula :=
  .ex (.ex (dand divBody (dbeta (.var 1) (.var 0) (.var 3) (.var 4))))

def args3 (a b c:PATerm) : TS
  | 0=>a
  | 1=>b
  | 2=>c
  | _=>.zero

def divAt (z i y:PATerm) : DFormula := substF (args3 z i y) divG

theorem divG_eval (ρ:A.Env) :
    feval E ρ divG ↔ divRel E Q (ρ 0) (ρ 1) (ρ 2) := by
  unfold divG divRel
  change (∃a b,feval E (push b (push a ρ)) (dand _ _))↔_
  simp only [Arithmetic.dand_eval,divBody_internal E H Q,Arithmetic.dbeta_eval E H]
  rfl

theorem divAt_eval (ρ:A.Env) (z i y:PATerm) :
    feval E ρ (divAt z i y) ↔ divRel E Q
      (Arithmetic.teval E ρ z) (Arithmetic.teval E ρ i) (Arithmetic.teval E ρ y) := by
  rw [divAt,Arithmetic.substF_eval,divG_eval A P]
  rfl

theorem div_at_zero (z y:A.α) : divRel E Q z A.zero y ↔ y=z := by
  constructor
  · rintro ⟨a,b,h,hy⟩
    exact hy.trans h.1
  · intro hy
    obtain ⟨a,b,h⟩:=(B).singleton z
    exact ⟨a,b,⟨h,fun i hi=>False.elim (not_lt_zero A C0 i hi)⟩,hy.trans h.symm⟩

theorem div_at_succ (z i y:A.α) :
    divRel E Q z (A.succ i) y ↔
      ∃x,divRel E Q z i x ∧ y=(Q).half x := by
  constructor
  · rintro ⟨a,b,h,hy⟩
    have hi:ltP A i (A.succ i):=lt_self_succ A C0 _
    refine ⟨beta E a b i,⟨a,b,⟨h.1,?_⟩,rfl⟩,?_⟩
    · intro j hj
      exact h.2 j ((lt_succ_cases A C0 _ _).mpr (Or.inl hj))
    · exact hy.trans (h.2 i hi)
  · rintro ⟨x,⟨a,b,h,hx⟩,hy⟩
    obtain ⟨c,d,hprev,hnew⟩:=(B).append a b i ((Q).half (beta E a b i))
    refine ⟨c,d,⟨(hprev _ (zero_le A C0 _)).trans h.1,?_⟩,?_⟩
    · intro j hj
      change beta E c d (A.succ j)=(Q).half (beta E c d j)
      rcases (lt_succ_cases A C0 _ _).mp hj with hj'|rfl
      · rw [hprev _ ((succ_le_lt A C0 _ _).mpr hj'),hprev _ (lt_le A _ _ hj')]
        exact h.2 j hj'
      · change beta E c d (A.succ j)=(Q).half (beta E a b j) at hnew
        rw [hnew,hprev _ (ATG.PAResearch.L2525.le_refl A C0 _)]
    · exact hy.trans (congrArg (Q).half hx) |>.trans hnew.symm

def shiftD : DFormula :=
  .ex (dand (divAt (.var 2) (.succ (.var 1)) (.var 0))
             (divAt (.var 3) (.var 1) (.var 0)))

def shiftEnv (z x:A.α) : A.Env
  | 0=>z
  | _=>x

theorem shiftD_eval (i z x:A.α) :
    feval E (push i (shiftEnv A z x)) shiftD ↔
      ∃y,divRel E Q z (A.succ i) y ∧ divRel E Q x i y := by
  unfold shiftD
  change (∃y,feval E (push y (push i (shiftEnv A z x))) (dand _ _))↔_
  simp only [Arithmetic.dand_eval,divAt_eval A P]
  rfl

theorem half_shift (z i y:A.α) :
    divRel E Q z (A.succ i) y ↔ divRel E Q ((Q).half z) i y := by
  let x:=(Q).half z
  let ρ:=shiftEnv A z x
  have hb:feval E (push A.zero ρ) shiftD := by
    apply (shiftD_eval A P _ _ _).mpr
    exact ⟨x,(div_at_succ A P _ _ _).mpr ⟨z,(div_at_zero A P _ _).mpr rfl,rfl⟩,
      (div_at_zero A P _ _).mpr rfl⟩
  have step (k:A.α) (hk:feval E (push k ρ) shiftD) :
      feval E (push (A.succ k) ρ) shiftD := by
    obtain ⟨v,hz,hx⟩:=(shiftD_eval A P _ _ _).mp hk
    apply (shiftD_eval A P _ _ _).mpr
    exact ⟨(Q).half v,(div_at_succ A P _ _ _).mpr ⟨v,hz,rfl⟩,
      (div_at_succ A P _ _ _).mpr ⟨v,hx,rfl⟩⟩
  obtain ⟨v,hz,hx⟩:=(shiftD_eval A P _ _ _).mp (I shiftD ρ hb step i)
  constructor
  · intro h
    have he:=div_internal_unique E H I Q _ _ _ _ h hz
    exact he.symm ▸ hx
  · intro h
    have he:=div_internal_unique E H I Q _ _ _ _ h hx
    exact he.symm ▸ hz

#print axioms divAt_eval
#print axioms div_at_succ
#print axioms half_shift
end ATG.PAResearch.L2549
