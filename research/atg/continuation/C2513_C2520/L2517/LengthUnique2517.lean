import LengthModel2517
import CanonicalPA2517
namespace ATG.PAResearch.L2517
open PNP.Meta.PA
open Arithmetic (feval teval push beta)
variable (A : Arithmetic)

-- Free i,n,a,b. Zero-origin paid trace remains zero.
def zeroD : DFormula :=
  .imp (dle (.var 0) (.var 1))
    (dbeta (.var 2) (.var 3) (.var 0) .zero)

theorem zeroD_internal (H : A.Base) (ρ : A.Env) :
    feval A ρ zeroD↔
      (A.le (ρ 0) (ρ 1)→beta A (ρ 2) (ρ 3) (ρ 0)=A.zero) := by
  unfold zeroD
  change (feval A ρ (dle _ _)→feval A ρ (dbeta _ _ _ _))↔_
  rw [Arithmetic.dle_eval A H,Arithmetic.dbeta_eval A H]
  exact ⟨fun h hi=>(h hi).symm,fun h hi=>(h hi).symm⟩

theorem div_zero_all (H : A.Base) (I : A.Induction) (Q : Half A) (L : LengthLaws A Q)
    (n a b:A.α) (h:divLocal A Q A.zero n a b) :
    ∀ i,A.le i n→beta A a b i=A.zero := by
  let ρ:=seqEnv A n a b
  have hs:∀i,feval A (push i ρ) zeroD↔
      (A.le i n→beta A a b i=A.zero) := fun i=>zeroD_internal A H _
  have hb:feval A (push A.zero ρ) zeroD :=
    (hs _).mpr (fun _=>h.1)
  have step (i:A.α) (hi:feval A (push i ρ) zeroD):
      feval A (push (A.succ i) ρ) zeroD := by
    apply (hs _).mpr
    intro hn
    have hlt:A.lt i n:=(H.succLe _ _).mp hn
    rw [h.2 _ hlt,(hs _).mp hi (H.ltLe _ _ hlt),L.halfZero]
  intro i hi
  exact (hs _).mp (I zeroD ρ hb step i) hi

-- Free i,n,start,a,b. Any row strictly after a row equal to one is zero.
def zeroAfterD : DFormula :=
  .imp (dle (.var 0) (.var 1))
    (.imp (dlt (.var 2) (.var 0)) (dbeta (.var 3) (.var 4) (.var 0) .zero))

theorem zeroAfterD_internal (H : A.Base) (ρ : A.Env) :
    feval A ρ zeroAfterD↔
      (A.le (ρ 0) (ρ 1)→A.lt (ρ 2) (ρ 0)→beta A (ρ 3) (ρ 4) (ρ 0)=A.zero) := by
  unfold zeroAfterD
  change (feval A ρ (dle _ _)→feval A ρ (dlt _ _)→feval A ρ (dbeta _ _ _ _))↔_
  rw [Arithmetic.dle_eval A H,Arithmetic.dlt_eval A H,Arithmetic.dbeta_eval A H]
  exact ⟨fun h hi hj=>(h hi hj).symm,fun h hi hj=>(h hi hj).symm⟩

def zeroAfterEnv (n start a b:A.α) : A.Env
  | 0=>n
  | 1=>start
  | 2=>a
  | 3=>b
  | _=>A.zero

theorem div_zero_after_one (H : A.Base) (I : A.Induction)
    (Q : Half A) (L : LengthLaws A Q) (z n start a b:A.α)
    (h:divLocal A Q z n a b) (hstart:beta A a b start=oneA A) :
    ∀ i,A.le i n→A.lt start i→beta A a b i=A.zero := by
  let ρ:=zeroAfterEnv A n start a b
  have hs:∀i,feval A (push i ρ) zeroAfterD↔
      (A.le i n→A.lt start i→beta A a b i=A.zero) := fun i=>zeroAfterD_internal A H _
  have hb:feval A (push A.zero ρ) zeroAfterD :=
    (hs _).mpr (fun _ h=>False.elim (H.notLtZero _ h))
  have step (i:A.α) (hi:feval A (push i ρ) zeroAfterD):
      feval A (push (A.succ i) ρ) zeroAfterD := by
    apply (hs _).mpr
    intro hn hsi
    have hlt:A.lt i n:=(H.succLe _ _).mp hn
    rw [h.2 _ hlt]
    rcases (H.ltSucc start i).mp hsi with hlt'|he
    · rw [(hs _).mp hi (H.ltLe _ _ hlt) hlt',L.halfZero]
    · rw [←he,hstart,L.halfOne]
  intro i hi hj
  exact (hs _).mp (I zeroAfterD ρ hb step i) hi hj

theorem highest_internal_no_zero (H : A.Base) (I : A.Induction)
    (Q : Half A) (L : LengthLaws A Q) (i:A.α) :
    ¬divRel A Q A.zero i (oneA A) := by
  rintro ⟨a,b,h,he⟩
  exact H.zeroNeOne (he.trans (div_zero_all A H I Q L i a b h _ (H.reflLe _))).symm

theorem highest_order_impossible (H : A.Base) (I : A.Induction)
    (Q : Half A) (L : LengthLaws A Q) (z i j:A.α) (hij:A.lt i j)
    (hi:divRel A Q z i (oneA A)) (hj:divRel A Q z j (oneA A)) : False := by
  obtain ⟨a,b,ha,hav⟩:=hi
  obtain ⟨c,d,hc,hcv⟩:=hj
  have he := histories_unique A H I i a b c d (fun _ q=>Q.half q)
    (ha.1.trans hc.1.symm) ha.2
    (fun t ht=>hc.2 _ (L.ltTrans ht hij)) i (H.reflLe _)
  have hstart:beta A c d i=oneA A:=he.symm.trans hav.symm
  have hzero:=div_zero_after_one A H I Q L z j i c d hc hstart j (H.reflLe _) hij
  exact H.zeroNeOne (hzero.symm.trans hcv.symm)

theorem highest_internal_unique (H : A.Base) (I : A.Induction)
    (Q : Half A) (L : LengthLaws A Q) (z i j:A.α)
    (hi:divRel A Q z i (oneA A)) (hj:divRel A Q z j (oneA A)) : i=j := by
  rcases L.trichotomy i j with h|h|h
  · exact False.elim (highest_order_impossible A H I Q L z i j h hi hj)
  · exact h
  · exact False.elim (highest_order_impossible A H I Q L z j i h hj hi)

theorem lengthRel_total_unique (H : A.Base) (B : A.BetaExtend) (I : A.Induction)
    (Q : Half A) (L : LengthLaws A Q) (z:A.α) :
    ∃ k,LengthRel A Q z k ∧ ∀ j,LengthRel A Q z j→j=k := by
  classical
  by_cases hz:z=A.zero
  · subst z
    refine ⟨A.zero,Or.inl ⟨rfl,rfl⟩,?_⟩
    intro j hj
    rcases hj with h|⟨i,_,hi⟩
    · exact h.2
    · exact False.elim (highest_internal_no_zero A H I Q L i hi)
  · obtain ⟨i,hi⟩:=highest_internal_exists A H B I Q L z hz
    refine ⟨A.succ i,Or.inr ⟨i,rfl,hi⟩,?_⟩
    intro j hj
    rcases hj with h|⟨k,hj,hk⟩
    · exact False.elim (hz h.1)
    · rw [highest_internal_unique A H I Q L z k i hk hi] at hj
      exact hj

noncomputable def actualWordGraphs (H : A.Base) (B : A.BetaExtend)
    (I : A.Induction) (Q : Half A) (L : LengthLaws A Q) : WordGraphs A Q where
  len:=fun z=>Classical.choose (lengthRel_total_unique A H B I Q L z)
  len_exact:=by
    intro z k
    obtain ⟨hl,hunique⟩:=Classical.choose_spec (lengthRel_total_unique A H B I Q L z)
    exact ⟨hunique k,fun h=>h.symm ▸ hl⟩

-- Full historical two-sort syntax interpretation without a length-graph
-- existence premise. Only local arithmetic laws, actual literal induction
-- and the independently discharged β interface remain.
theorem fullD_model_actual_words (H : A.Base) (B : A.BetaExtend)
    (I : A.Induction) (Q : Half A) (L : LengthLaws A Q)
    (p : ATG.TwoSorted.FullFormula) (n s : TS) (ρ : A.Env) :
    feval A ρ (fullD n s p) ↔
    ATG.TwoSorted.FullFormula.Holds (wordModel A Q (actualWordGraphs A H B I Q L))
      (Arithmetic.envT A ρ n) (Arithmetic.envT A ρ s) p :=
  fullD_model A H Q (actualWordGraphs A H B I Q L) p n s ρ

theorem arithSentence_model (H : A.Base) (B : A.BetaExtend)
    (I : A.Induction) (Q : Half A) (L : LengthLaws A Q)
    (p : ATG.TwoSorted.FullFormula) (ρ : A.Env) :
    feval A ρ (arithSentence p) ↔
    ATG.TwoSorted.FullFormula.Holds (wordModel A Q (actualWordGraphs A H B I Q L))
      (fun _=>A.zero) (fun _=>A.zero) p := by
  unfold arithSentence
  rw [fullD_model_actual_words A H B I Q L]
  rfl

#print axioms div_zero_all
#print axioms div_zero_after_one
#print axioms highest_internal_unique
#print axioms lengthRel_total_unique
#print axioms fullD_model_actual_words
#print axioms arithSentence_model
end ATG.PAResearch.L2517
