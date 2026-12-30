import PABetaFinal2525
namespace ATG.PAResearch.L2533
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525
open Arithmetic (feval beta push)
variable (A:Arithmetic)

-- A literal formula for collecting witnesses into one internal β-sequence.
-- f has free witness slot 0, index slot 1 and remaining parameters.
def shifted : TS
  | 0=>.var 0
  | 1=>.var 1
  | n+2=>.var (n+6)

def collectD (f:DFormula) : DFormula :=
  .imp (dle (.var 0) (.var 1)) (.ex (.ex
    (dallBelow (.var 2) (.ex
      (dand (dbeta (.var 3) (.var 2) (.var 1) (.var 0))
      (substF shifted f))))))

theorem collectD_eval (H:A.Base) (f:DFormula) (n k:A.α) (ρ:A.Env) :
    feval A (push k (push n ρ)) (collectD f) ↔
      (A.le k n → ∃a b,∀j,A.lt j k →
         feval A (push (beta A a b j) (push j ρ)) f) := by
  unfold collectD
  change (feval A _ (dle (.var 0) (.var 1))→∃a b,
    feval A (push b (push a (push k (push n ρ)))) (dallBelow _ _))↔_
  rw [Arithmetic.dle_eval A H]
  have h (a b:A.α) :
      feval A (push b (push a (push k (push n ρ)))) (dallBelow (.var 2)
        (.ex (dand (dbeta (.var 3) (.var 2) (.var 1) (.var 0)) (substF shifted f)))) ↔
      ∀ j,A.lt j k → feval A (push (beta A a b j) (push j ρ)) f := by
    rw [Arithmetic.dallBelow_eval A H]
    constructor
    · intro h j hj
      obtain ⟨w,hw⟩:=h j hj
      rw [Arithmetic.dand_eval,Arithmetic.dbeta_eval A H,Arithmetic.substF_eval] at hw
      have hw1 : w=beta A a b j:=hw.1
      have he : Arithmetic.envT A (push w (push j (push b (push a (push k (push n ρ)))))) shifted =
        push w (push j ρ) := by
        funext i
        rcases i with _|_|i <;> rfl
      rw [he,hw1] at hw
      exact hw.2
    · intro h j hj
      refine ⟨beta A a b j,?_⟩
      rw [Arithmetic.dand_eval,Arithmetic.dbeta_eval A H,Arithmetic.substF_eval]
      have he : Arithmetic.envT A (push (beta A a b j) (push j (push b (push a (push k (push n ρ)))))) shifted =
        push (beta A a b j) (push j ρ) := by
        funext i; rcases i with _|_|i <;> rfl
      rw [he]
      exact ⟨rfl,h j hj⟩
  simp only [h]
  rfl

-- Actual internal, possibly nonstandard-length simultaneous witness collection.
theorem collect_internal (H:A.Base) (B:A.BetaExtend) (I:A.Induction)
    (pred:∀k,k≠A.zero→∃l,k=A.succ l)
    (f:DFormula) (ρ:A.Env) (n:A.α)
    (total:∀i,A.lt i n→∃w,feval A (push w (push i ρ)) f) :
    ∃a b,∀i,A.lt i n→feval A (push (beta A a b i) (push i ρ)) f := by
  have hb:feval A (push A.zero (push n ρ)) (collectD f) := by
    apply (collectD_eval A H f n _ ρ).mpr
    intro _; exact ⟨A.zero,A.zero,fun j hj=>False.elim (H.notLtZero j hj)⟩
  have step (k:A.α) (hk:feval A (push k (push n ρ)) (collectD f)) :
      feval A (push (A.succ k) (push n ρ)) (collectD f) := by
    apply (collectD_eval A H f n _ ρ).mpr
    intro hkn
    have hlt: A.lt k n := (H.succLe _ _).mp hkn
    obtain ⟨a,b,hab⟩:=(collectD_eval A H f n k ρ).mp hk (H.ltLe _ _ hlt)
    obtain ⟨w,hw⟩:=total k hlt
    -- B.append writes at successor, so use an inclusive sequence index.
    -- For k=0 initialize, otherwise append after its actual predecessor.
    by_cases h0:k=A.zero
    · subst k
      obtain ⟨c,d,hcd⟩:=B.singleton w
      refine ⟨c,d,?_⟩
      intro j hj
      rcases (H.ltSucc _ _).mp hj with hbad|rfl
      · exact False.elim (H.notLtZero _ hbad)
      · rw [hcd]; exact hw
    · obtain ⟨l,hl⟩:=pred k h0
      obtain ⟨c,d,hprev,hnew⟩:=B.append a b l w
      refine ⟨c,d,?_⟩
      intro j hj
      rcases (H.ltSucc _ _).mp hj with hjlt|rfl
      · rw [hl] at hjlt
        have hjle:A.le j l := by
          rcases (H.ltSucc _ _).mp hjlt with h|h
          · exact H.ltLe _ _ h
          · rw [h]; exact H.reflLe _
        rw [hprev _ hjle]
        exact hab _ (hl.symm ▸ hjlt)
      · rw [hl,hnew]; rw [hl] at hw; exact hw
  exact (collectD_eval A H f n n ρ).mp (I (collectD f) (push n ρ) hb step n) (H.reflLe n)

theorem actual_PA_collect (P:ModelsPA A) (f:DFormula) (ρ:A.Env) (n:A.α)
    (total:∀i,ltP A i n→∃w,feval A (push w (push i ρ)) f) :
    ∃a b,∀i,ltP A i n→feval A
      (push (beta (expanded A (core_of_literal_PA A P)) a b i) (push i ρ)) f := by
  let C:=core_of_literal_PA A P
  let E:=expanded A C
  have hT : ∀i,E.lt i n→∃w,feval E (push w (push i ρ)) f := by
    intro i hi
    obtain ⟨w,hw⟩:=total i hi
    exact ⟨w,(feval_expanded A C _ _).mpr hw⟩
  obtain ⟨a,b,h⟩:=collect_internal E (expanded_base A C) (expanded_beta A C)
    (expanded_induction A C) (fun k hk=>(zero_or_succ A C k).resolve_left hk) f ρ n hT
  exact ⟨a,b,fun i hi=>(feval_expanded A C _ _).mp (h i hi)⟩

#print axioms collectD_eval
#print axioms collect_internal
#print axioms actual_PA_collect
end ATG.PAResearch.L2533
