import FullModel2517
namespace ATG.PAResearch.L2517
open PNP.Meta.PA
open Arithmetic (feval teval push beta)
variable (A : Arithmetic)

-- Independent local arithmetic laws. In particular no highest-bit,
-- sequence-existence or length graph totality is assumed here.
structure LengthLaws (A : Arithmetic) (Q : Half A) : Prop where
  zeroOrPos : ∀ x,x=A.zero∨A.lt A.zero x
  posNeZero : ∀ x,A.lt A.zero x→x≠A.zero
  zeroAdd : ∀ x,A.add A.zero x=x
  leTrans : ∀ {x y z},A.le x y→A.le y z→A.le x z
  ltLeTrans : ∀ {x y z},A.lt x y→A.le y z→A.lt x z
  ltTrans : ∀ {x y z},A.lt x y→A.lt y z→A.lt x z
  trichotomy : ∀ x y,A.lt x y∨x=y∨A.lt y x
  addLeSelf : ∀ z q,A.le (A.add z q) z→q=A.zero
  halfZero : Q.half A.zero=A.zero
  halfOne : Q.half (oneA A)=A.zero
  halfPositiveExceptOne : ∀ x,A.lt A.zero x→x≠oneA A→A.lt A.zero (Q.half x)
  stepBudget : ∀ i q,A.lt A.zero q→A.le (A.add (A.succ i) (Q.half q)) (A.add i q)

-- Pure arithmetic invariant i≤n → (β_i=0 or i+β_i≤z).
-- Free variables i,n,z,a,b; bound q=0, indices shifted.
def budgetD : DFormula :=
  .imp (dle (.var 0) (.var 1))
    (.ex (dand (dbeta (.var 4) (.var 5) (.var 1) (.var 0))
      (dor (.eq (.var 0) .zero)
           (dle (.add (.var 1) (.var 0)) (.var 3)))))

theorem budgetD_internal (H : A.Base) (ρ : A.Env) :
    feval A ρ budgetD ↔
      (A.le (ρ 0) (ρ 1)→beta A (ρ 3) (ρ 4) (ρ 0)=A.zero ∨
        A.le (A.add (ρ 0) (beta A (ρ 3) (ρ 4) (ρ 0))) (ρ 2)) := by
  unfold budgetD
  change (feval A ρ (dle _ _)→∃ q,feval A (push q ρ) (dand _ _))↔_
  rw [Arithmetic.dle_eval A H]
  constructor
  · intro h hi
    obtain ⟨q,hq⟩:=h hi
    rw [Arithmetic.dand_eval,Arithmetic.dbeta_eval A H,Arithmetic.dor_eval,Arithmetic.dle_eval A H] at hq
    -- hq.1 is already the expected equality by definitional reduction.
    have he' : q=beta A (ρ 3) (ρ 4) (ρ 0):=hq.1
    have hh:q=A.zero∨A.le (A.add (ρ 0) q) (ρ 2):=hq.2
    rwa [he'] at hh
  · intro h hi
    refine ⟨beta A (ρ 3) (ρ 4) (ρ 0),?_⟩
    rw [Arithmetic.dand_eval,Arithmetic.dbeta_eval A H,Arithmetic.dor_eval,Arithmetic.dle_eval A H]
    exact ⟨rfl,h hi⟩

def budgetEnv (n z a b:A.α) : A.Env
  | 0=>n
  | 1=>z
  | 2=>a
  | 3=>b
  | _=>A.zero

theorem div_budget (H : A.Base) (I : A.Induction) (Q : Half A) (L : LengthLaws A Q)
    (z n a b:A.α) (h:divLocal A Q z n a b) :
    ∀ i,A.le i n→beta A a b i=A.zero∨A.le (A.add i (beta A a b i)) z := by
  let ρ:=budgetEnv A n z a b
  have hs:∀ i,feval A (push i ρ) budgetD ↔
      (A.le i n→beta A a b i=A.zero∨A.le (A.add i (beta A a b i)) z) :=
    fun i=>budgetD_internal A H _
  have hb:feval A (push A.zero ρ) budgetD := by
    apply (hs _).mpr
    intro _
    right
    rw [h.1,L.zeroAdd]
    exact H.reflLe _
  have step (i:A.α) (hi:feval A (push i ρ) budgetD):
      feval A (push (A.succ i) ρ) budgetD := by
    apply (hs _).mpr
    intro hn
    have hlt: A.lt i n:=(H.succLe _ _).mp hn
    have hb:beta A a b i=A.zero∨A.le (A.add i (beta A a b i)) z :=
      (hs _).mp hi (H.ltLe _ _ hlt)
    rcases L.zeroOrPos (beta A a b i) with hz|hp
    · left
      rw [h.2 _ hlt,hz,L.halfZero]
    · right
      rw [h.2 _ hlt]
      exact L.leTrans (L.stepBudget _ _ hp) (hb.resolve_left (L.posNeZero _ hp))
  intro i hi
  exact (hs _).mp (I budgetD ρ hb step i) hi

-- Positive-history assertion, free variables i,n,a,b.
def positiveD : DFormula :=
  .imp (dle (.var 0) (.var 1))
    (.ex (dand (dbeta (.var 3) (.var 4) (.var 1) (.var 0))
      (.neg (.eq (.var 0) .zero))))

theorem positiveD_internal (H : A.Base) (ρ : A.Env) :
    feval A ρ positiveD↔
      (A.le (ρ 0) (ρ 1)→beta A (ρ 2) (ρ 3) (ρ 0)≠A.zero) := by
  unfold positiveD
  change (feval A ρ (dle _ _)→∃ q,feval A (push q ρ) (dand _ _))↔_
  rw [Arithmetic.dle_eval A H]
  constructor
  · intro h hi
    obtain ⟨q,hq⟩:=h hi
    rw [Arithmetic.dand_eval,Arithmetic.dbeta_eval A H] at hq
    have he:q=beta A (ρ 2) (ρ 3) (ρ 0):=hq.1
    have hn:q≠A.zero:=hq.2
    rwa [he] at hn
  · intro h hi
    refine ⟨beta A (ρ 2) (ρ 3) (ρ 0),?_⟩
    rw [Arithmetic.dand_eval,Arithmetic.dbeta_eval A H]
    exact ⟨rfl,h hi⟩

def seqEnv (n a b:A.α) : A.Env
  | 0=>n
  | 1=>a
  | 2=>b
  | _=>A.zero

theorem div_no_one_nonzero (H : A.Base) (I : A.Induction) (Q : Half A) (L : LengthLaws A Q)
    (z n a b:A.α) (h:divLocal A Q z n a b) (hz:z≠A.zero)
    (hno:∀ i,A.lt i n→beta A a b i≠oneA A) :
    ∀ i,A.le i n→beta A a b i≠A.zero := by
  let ρ:=seqEnv A n a b
  have hs:∀ i,feval A (push i ρ) positiveD↔
      (A.le i n→beta A a b i≠A.zero) := fun i=>positiveD_internal A H _
  have hb:feval A (push A.zero ρ) positiveD :=
    (hs _).mpr (fun _=>by rw [h.1]; exact hz)
  have step (i:A.α) (hi:feval A (push i ρ) positiveD):
      feval A (push (A.succ i) ρ) positiveD := by
    apply (hs _).mpr
    intro hn
    have hlt: A.lt i n:=(H.succLe _ _).mp hn
    have hne := (hs _).mp hi (H.ltLe _ _ hlt)
    have hp: A.lt A.zero (beta A a b i):=(L.zeroOrPos _).resolve_left hne
    rw [h.2 _ hlt]
    exact L.posNeZero _ (L.halfPositiveExceptOne _ hp (hno i hlt))
  intro i hi
  exact (hs _).mp (I positiveD ρ hb step i) hi

-- Every nonzero internal number has a highest set-bit index. This is
-- obtained by a finite paid halving trace through degree equal to the number.
theorem highest_internal_exists (H : A.Base) (B : A.BetaExtend) (I : A.Induction)
    (Q : Half A) (L : LengthLaws A Q) (z:A.α) (hz:z≠A.zero) :
    ∃ i,divRel A Q z i (oneA A) := by
  obtain ⟨v,a,b,h,hv⟩:=div_internal_total A H B I Q z z
  have hlast:beta A a b z=A.zero := by
    rcases div_budget A H I Q L z z a b h z (H.reflLe _) with h0|h1
    · exact h0
    · exact L.addLeSelf _ _ h1
  classical
  by_cases hh:∃ i,A.lt i z∧beta A a b i=oneA A
  · obtain ⟨i,hi,he⟩:=hh
    refine ⟨i,a,b,⟨h.1,?_⟩,he.symm⟩
    intro j hj
    exact h.2 _ (L.ltTrans hj hi)
  · apply False.elim
    have hno:∀ i,A.lt i z→beta A a b i≠oneA A :=
      fun i hi he=>hh ⟨i,hi,he⟩
    exact (div_no_one_nonzero A H I Q L z z a b h hz hno z (H.reflLe _)) hlast

#print axioms div_budget
#print axioms div_no_one_nonzero
#print axioms highest_internal_exists

end ATG.PAResearch.L2517
