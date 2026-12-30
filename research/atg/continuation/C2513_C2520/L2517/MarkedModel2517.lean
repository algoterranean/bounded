import ModelPA2517
namespace ATG.PAResearch.L2517
open PNP.Meta.PA Arithmetic
variable (A : Arithmetic)

def oneA : A.α := A.succ A.zero
def twoA : A.α := A.succ (oneA A)

structure Half (A : Arithmetic) where
  half : A.α→A.α
  graph : ∀ x y,
    (A.le (A.mul (twoA A) y) x∧A.lt x (A.add (A.mul (twoA A) y) (twoA A)))↔y=half x

theorem halfD_internal (H : A.Base) (Q : Half A) (ρ : A.Env) (x y : PATerm) :
    feval A ρ (halfD x y)↔teval A ρ y=Q.half (teval A ρ x) := by
  unfold halfD
  rw [dand_eval,dle_eval A H,dlt_eval A H]
  exact Q.graph _ _

def divLocal (Q : Half A) (z n a b : A.α) : Prop :=
  beta A a b A.zero=z ∧ ∀ i,A.lt i n→beta A a b (A.succ i)=Q.half (beta A a b i)

theorem divBody_internal (H : A.Base) (Q : Half A) (ρ : A.Env) (a b : A.α) :
    feval A (push b (push a ρ)) divBody ↔ divLocal A Q (ρ 0) (ρ 1) a b := by
  unfold divBody
  rw [dand_eval,dbeta_eval A H,dallBelow_eval A H]
  constructor
  · rintro ⟨h0,hstep⟩
    refine ⟨h0.symm,?_⟩
    intro i hi
    obtain ⟨x,y,hh⟩:=hstep i hi
    rw [dand_eval,dand_eval,dbeta_eval A H,dbeta_eval A H,halfD_internal A H Q] at hh
    obtain ⟨⟨hx,hy⟩,he⟩:=hh
    change x=beta A a b i at hx
    change y=beta A a b (A.succ i) at hy
    change y=Q.half x at he
    rw [←hy,he,hx]
  · rintro ⟨h0,hstep⟩
    refine ⟨h0.symm,?_⟩
    intro i hi
    refine ⟨beta A a b i,beta A a b (A.succ i),?_⟩
    rw [dand_eval,dand_eval,dbeta_eval A H,dbeta_eval A H,halfD_internal A H Q]
    exact ⟨⟨rfl,rfl⟩,hstep i hi⟩

def divRel (Q : Half A) (z n y : A.α) : Prop :=
  ∃ a b,divLocal A Q z n a b ∧ y=beta A a b n

theorem markedLengthD_internal (H : A.Base) (Q : Half A) (ρ : A.Env) :
    feval A ρ markedLengthD↔divRel A Q (ρ 0) (ρ 1) (oneA A) := by
  change (∃ a b, feval A (push b (push a ρ)) (dand divBody _))↔_
  simp only [dand_eval,divBody_internal A H Q,dbeta_eval A H]
  rfl

theorem markedBitD_internal (H : A.Base) (Q : Half A) (ρ : A.Env) :
    feval A ρ markedBitD ↔ ∃ y,divRel A Q (ρ 0) (ρ 1) y ∧
      A.rem y (twoA A)=oneA A := by
  change (∃ a b,feval A (push b (push a ρ)) (dand divBody _))↔_
  constructor
  · rintro ⟨a,b,h⟩
    rw [dand_eval,divBody_internal A H Q] at h
    obtain ⟨hlocal,⟨y,hy⟩⟩:=h
    rw [dand_eval,dbeta_eval A H,drem_eval A H (push y (push b (push a ρ))) (.var 0) twoT (.succ .zero) (H.succPos _)] at hy
    exact ⟨y,⟨a,b,hlocal,hy.1⟩,hy.2.symm⟩
  · rintro ⟨y,⟨a,b,hlocal,hy⟩,hm⟩
    refine ⟨a,b,?_⟩
    rw [dand_eval,divBody_internal A H Q]
    refine ⟨hlocal,y,?_⟩
    rw [dand_eval,dbeta_eval A H,drem_eval A H (push y (push b (push a ρ))) (.var 0) twoT (.succ .zero) (H.succPos _)]
    exact ⟨hy,hm.symm⟩

-- Induction formula for existence of the paid prefix, free n=0,z=1.
def divPrefix : DFormula :=
  substF (args2 (.var 1) (.var 0)) (.ex (.ex divBody))

theorem divPrefix_internal (H : A.Base) (Q : Half A) (ρ : A.Env) :
    feval A ρ divPrefix ↔ ∃ a b,divLocal A Q (ρ 1) (ρ 0) a b := by
  unfold divPrefix
  rw [Arithmetic.substF_eval]
  change (∃ a b,feval A (push b (push a (envT A ρ _))) divBody)↔_
  simp only [divBody_internal A H Q]
  rfl

theorem divLocal_extend (H : A.Base) (B : A.BetaExtend) (Q : Half A)
    (z n a b : A.α) (h:divLocal A Q z n a b) :
    ∃ c d,divLocal A Q z (A.succ n) c d := by
  obtain ⟨c,d,hprev,hnew⟩:=B.append a b n (Q.half (beta A a b n))
  refine ⟨c,d,(hprev _ (H.zeroLe _)).trans h.1,?_⟩
  intro i hi
  rcases (H.ltSucc i n).mp hi with hlt|he
  · rw [hprev _ ((H.succLe _ _).mpr hlt),hprev _ (H.ltLe _ _ hlt)]
    exact h.2 i hlt
  · subst i
    rw [hnew,hprev _ (H.reflLe _)]

theorem div_internal_total (H : A.Base) (B : A.BetaExtend)
    (I : A.Induction) (Q : Half A) (z n : A.α) : ∃ y,divRel A Q z n y := by
  let ρ:A.Env := fun _=>z
  have hs : ∀ i,feval A (push i ρ) divPrefix↔∃ a b,divLocal A Q z i a b :=
    fun i=>divPrefix_internal A H Q _
  obtain ⟨a,b,h0⟩:=B.singleton z
  have hb:feval A (push A.zero ρ) divPrefix :=
    (hs _).mpr ⟨a,b,h0,fun i hi=>False.elim (H.notLtZero _ hi)⟩
  have step (i : A.α) (hi:feval A (push i ρ) divPrefix):
      feval A (push (A.succ i) ρ) divPrefix := by
    obtain ⟨c,d,h⟩:=(hs i).mp hi
    exact (hs _).mpr (divLocal_extend A H B Q z i c d h)
  obtain ⟨c,d,h⟩:=(hs n).mp (I divPrefix ρ hb step n)
  exact ⟨beta A c d n,c,d,h,rfl⟩

def equalPrefixD : DFormula :=
  .imp (dle (.var 0) (.var 1))
    (.ex (dand (dbeta (.var 3) (.var 4) (.var 1) (.var 0))
      (dbeta (.var 5) (.var 6) (.var 1) (.var 0))))

theorem equalPrefixD_internal (H : A.Base) (ρ : A.Env) :
    feval A ρ equalPrefixD↔
      (A.le (ρ 0) (ρ 1)→beta A (ρ 2) (ρ 3) (ρ 0)=beta A (ρ 4) (ρ 5) (ρ 0)) := by
  unfold equalPrefixD
  change (feval A ρ (dle _ _)→∃ x,feval A (push x ρ) (dand _ _))↔_
  rw [dle_eval A H]
  constructor
  · intro h hi
    obtain ⟨x,hx⟩:=h hi
    rw [dand_eval,dbeta_eval A H,dbeta_eval A H] at hx
    exact hx.1.symm.trans hx.2
  · intro h hi
    refine ⟨beta A (ρ 2) (ρ 3) (ρ 0),?_⟩
    rw [dand_eval,dbeta_eval A H,dbeta_eval A H]
    exact ⟨rfl,h hi⟩

def compareEnv (n a b c d : A.α) : A.Env
  | 0=>n
  | 1=>a
  | 2=>b
  | 3=>c
  | 4=>d
  | _=>A.zero

theorem histories_unique (H : A.Base) (I : A.Induction)
    (n a b c d : A.α) (f : A.α→A.α→A.α)
    (h0:beta A a b A.zero=beta A c d A.zero)
    (ha:∀ i,A.lt i n→beta A a b (A.succ i)=f i (beta A a b i))
    (hc:∀ i,A.lt i n→beta A c d (A.succ i)=f i (beta A c d i)) :
    ∀ i,A.le i n→beta A a b i=beta A c d i := by
  let ρ:=compareEnv A n a b c d
  have hs:∀ i,feval A (push i ρ) equalPrefixD ↔
      (A.le i n→beta A a b i=beta A c d i) :=
    fun i=>equalPrefixD_internal A H _
  have hb:feval A (push A.zero ρ) equalPrefixD := (hs _).mpr (fun _=>h0)
  have step (i : A.α) (hi:feval A (push i ρ) equalPrefixD) :
      feval A (push (A.succ i) ρ) equalPrefixD := by
    apply (hs _).mpr
    intro hi'
    have hlt: A.lt i n := (H.succLe _ _).mp hi'
    have he:= (hs _).mp hi (H.ltLe _ _ hlt)
    rw [ha _ hlt,hc _ hlt,he]
  intro i hi
  exact (hs _).mp (I equalPrefixD ρ hb step i) hi

theorem div_internal_unique (H : A.Base) (I : A.Induction)
    (Q : Half A) (z n x y:A.α) (hx:divRel A Q z n x) (hy:divRel A Q z n y) : x=y := by
  obtain ⟨a,b,ha,hx⟩:=hx
  obtain ⟨c,d,hc,hy⟩:=hy
  exact hx.trans ((histories_unique A H I n a b c d (fun _ q=>Q.half q)
    (ha.1.trans hc.1.symm) ha.2 hc.2 n (H.reflLe _)).trans hy.symm)

#print axioms divBody_internal
#print axioms markedLengthD_internal
#print axioms markedBitD_internal
#print axioms div_internal_total
#print axioms div_internal_unique
end ATG.PAResearch.L2517
