import PNP.Meta.PACourse
import PaperIIBinarySATFinal1071
import PureGuard2645
import TwoSortedProof

-- EXACT SOURCE EXCEPT DECLARATIONS ALREADY CHECKED: research/atg/continuation/C2513_C2520/L2517/MarkedPA2517.lean
namespace ATG.PAResearch.L2517
open PNP.Meta.PA

def twoT : PATerm := .succ (.succ .zero)
def halfD (x y : PATerm) : DFormula :=
  dand (dle (.mul twoT y) x) (dlt x (.add (.mul twoT y) twoT))

theorem halfD_eval (x y : PATerm) (ρ : Nat→Nat) :
    (halfD x y).evalE ρ ↔ y.evalE ρ = x.evalE ρ / 2 := by
  unfold halfD
  rw [dand_evalE, dle_evalE, dlt_evalE]
  change (2*y.evalE ρ ≤ x.evalE ρ ∧ x.evalE ρ < 2*y.evalE ρ+2) ↔ _
  omega

def divBody : DFormula :=
  dand (dbeta (.var 1) (.var 0) .zero (.var 2))
    (dallBelow (.var 3)
      (.ex (.ex (dand (dand
        (dbeta (.var 4) (.var 3) (.var 2) (.var 1))
        (dbeta (.var 4) (.var 3) (.succ (.var 2)) (.var 0)))
        (halfD (.var 1) (.var 0))))))

theorem divBody_eval (ρ : Nat→Nat) (a b : Nat) :
    divBody.evalE (pushE b (pushE a ρ)) ↔
      betaFn a b 0=ρ 0 ∧ ∀ j<ρ 1, betaFn a b (j+1)=betaFn a b j/2 := by
  unfold divBody
  rw [dand_evalE,dbeta_evalE,dallBelow_evalE]
  constructor
  · rintro ⟨hs,hstep⟩
    refine ⟨hs.symm,?_⟩
    intro j hj
    obtain ⟨x,y,hh⟩ := hstep j hj
    rw [dand_evalE,dand_evalE,dbeta_evalE,dbeta_evalE,halfD_eval] at hh
    obtain ⟨⟨hx,hy⟩,hhalf⟩:=hh
    change x=betaFn a b j at hx
    change y=betaFn a b (j+1) at hy
    change y=x/2 at hhalf
    omega
  · rintro ⟨hs,hstep⟩
    refine ⟨hs.symm,?_⟩
    intro j hj
    refine ⟨betaFn a b j,betaFn a b (j+1),?_⟩
    rw [dand_evalE,dand_evalE,dbeta_evalE,dbeta_evalE,halfD_eval]
    exact ⟨⟨rfl,rfl⟩,hstep j hj⟩

theorem divBody_exact (ρ : Nat→Nat) (a b : Nat)
    (h : divBody.evalE (pushE b (pushE a ρ))) :
    ∀ j≤ρ 1, betaFn a b j=ρ 0/2^j := by
  obtain ⟨hs,hstep⟩:=(divBody_eval ρ a b).mp h
  intro j
  induction j with
  | zero => intro _; simpa using hs
  | succ j ih =>
    intro hj
    rw [hstep j (by omega),ih (by omega),Nat.div_div_eq_div_mul,Nat.pow_succ]

theorem divBody_exists (ρ : Nat→Nat) :
    ∃ a b, divBody.evalE (pushE b (pushE a ρ)) ∧
      ∀ j≤ρ 1, betaFn a b j=ρ 0/2^j := by
  obtain ⟨a,b,h⟩ := beta_exists_fn (fun j=>ρ 0/2^j) (ρ 1)
  refine ⟨a,b,?_,h⟩
  apply (divBody_eval _ _ _).mpr
  refine ⟨by simpa using h 0 (by omega),?_⟩
  intro j hj
  rw [h _ (by omega),h _ (by omega),Nat.pow_succ,Nat.div_div_eq_div_mul]

def markedLengthD : DFormula :=
  .ex (.ex (dand divBody (dbeta (.var 1) (.var 0) (.var 3) (.succ .zero))))

theorem markedLengthD_exact (ρ : Nat→Nat) :
    markedLengthD.evalE ρ ↔ ρ 0/2^(ρ 1)=1 := by
  change (∃ a b, (dand divBody _).evalE (pushE b (pushE a ρ))) ↔ _
  constructor
  · rintro ⟨a,b,h⟩
    rw [dand_evalE,dbeta_evalE] at h
    have he : 1=betaFn a b (ρ 1) := h.2
    rw [divBody_exact ρ a b h.1 _ (Nat.le_refl _)] at he
    exact he.symm
  · intro h
    obtain ⟨a,b,hbody,hseq⟩:=divBody_exists ρ
    refine ⟨a,b,?_⟩
    rw [dand_evalE,dbeta_evalE]
    exact ⟨hbody,by change 1=betaFn a b (ρ 1); rw [hseq _ (Nat.le_refl _),h]⟩

def markedBitD : DFormula :=
  .ex (.ex (dand divBody (.ex (dand
    (dbeta (.var 2) (.var 1) (.var 4) (.var 0))
    (drem (.var 0) twoT (.succ .zero))))))

theorem markedBitD_exact (ρ : Nat→Nat) :
    markedBitD.evalE ρ ↔ (ρ 0).testBit (ρ 1)=true := by
  rw [Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq]
  change (∃ a b, (dand divBody _).evalE (pushE b (pushE a ρ))) ↔ _
  constructor
  · rintro ⟨a,b,h⟩
    rw [dand_evalE] at h
    obtain ⟨v,hv⟩:=h.2
    rw [dand_evalE,dbeta_evalE,drem_evalE _ _ _ _ (by change 2 ≠ 0; decide)] at hv
    have he : v=betaFn a b (ρ 1) := hv.1
    have hm : 1=v%2 := hv.2
    rw [he,divBody_exact ρ a b h.1 _ (Nat.le_refl _)] at hm
    exact hm.symm
  · intro h
    obtain ⟨a,b,hbody,hseq⟩:=divBody_exists ρ
    refine ⟨a,b,?_⟩
    rw [dand_evalE]
    refine ⟨hbody,ρ 0/2^(ρ 1),?_⟩
    rw [dand_evalE,dbeta_evalE,drem_evalE _ _ _ _ (by change 2 ≠ 0; decide)]
    exact ⟨(hseq _ (Nat.le_refl _)).symm,h.symm⟩

#print axioms markedLengthD_exact
#print axioms markedBitD_exact
end ATG.PAResearch.L2517

-- EXACT SOURCE EXCEPT DECLARATIONS ALREADY CHECKED: research/atg/continuation/C2513_C2520/L2517/SubPA2517.lean
namespace ATG.PAResearch.L2517
open PNP.Meta.PA

def lenNum (z : Nat) : Nat := if z=0 then 0 else z.log2+1

def lenD (z k : PATerm) : DFormula :=
  dor (dand (.eq z .zero) (.eq k .zero))
    (.ex (dand (.eq (liftT k) (.succ (.var 0)))
      (substF (args2 (liftT z) (.var 0)) markedLengthD)))

theorem lenD_eval (z k : PATerm) (ρ : Nat→Nat) :
    (lenD z k).evalE ρ ↔ k.evalE ρ=lenNum (z.evalE ρ) := by
  unfold lenD
  rw [dor_evalE,dand_evalE]
  change ((z.evalE ρ=0 ∧ k.evalE ρ=0) ∨ ∃ i,
      (dand _ _).evalE (pushE i ρ)) ↔ _
  constructor
  · rintro (⟨hz,hk⟩|⟨i,h⟩)
    · simp [lenNum,hz,hk]
    · rw [dand_evalE,substF_eval,markedLengthD_exact] at h
      have hk : k.evalE ρ=i+1 := by
        have := h.1
        change (liftT k).evalE (pushE i ρ)=i+1 at this
        rwa [liftT_evalE] at this
      have hq := h.2
      change (liftT z).evalE (pushE i ρ)/2^i=1 at hq
      rw [liftT_evalE] at hq
      have hn : z.evalE ρ ≠ 0 := by intro he; simp [he] at hq
      have hlo : 2^i ≤ z.evalE ρ := by
        have := (Nat.le_div_iff_mul_le (Nat.two_pow_pos i)).mp (show 1 ≤ z.evalE ρ/2^i by omega)
        simpa using this
      have hhi : z.evalE ρ < 2^(i+1) := by
        rw [Nat.pow_succ]
        simpa [Nat.mul_comm] using (Nat.div_lt_iff_lt_mul (x:=z.evalE ρ) (y:=2) (Nat.two_pow_pos i)).mp (by omega)
      have hi : (z.evalE ρ).log2=i := (Nat.log2_eq_iff hn).mpr ⟨hlo,hhi⟩
      simp [lenNum,hn,hk,hi]
  · intro h
    by_cases hz : z.evalE ρ=0
    · exact Or.inl ⟨hz,by simpa [lenNum,hz] using h⟩
    · right
      refine ⟨(z.evalE ρ).log2,?_⟩
      rw [dand_evalE,substF_eval,markedLengthD_exact]
      constructor
      · change (liftT k).evalE (pushE _ ρ)=_+1
        rw [liftT_evalE]
        simpa [lenNum,hz] using h
      · change (liftT z).evalE (pushE _ ρ)/2^(z.evalE ρ).log2=1
        rw [liftT_evalE]
        obtain ⟨hl,hh⟩ := (Nat.log2_eq_iff hz).mp rfl
        apply Nat.div_eq_of_lt_le
        · simpa using hl
        · simpa [Nat.pow_succ,Nat.mul_comm] using hh

def bitD (z i : PATerm) : DFormula := substF (args2 z i) markedBitD
theorem bitD_eval (z i : PATerm) (ρ : Nat→Nat) :
    (bitD z i).evalE ρ ↔ (z.evalE ρ).testBit (i.evalE ρ)=true := by
  rw [bitD,substF_eval,markedBitD_exact]
  rfl

#print axioms substF_eval
#print axioms lenD_eval
#print axioms bitD_eval
end ATG.PAResearch.L2517

-- EXACT SOURCE EXCEPT DECLARATIONS ALREADY CHECKED: research/atg/continuation/C2513_C2520/L2517/FullPA2517.lean
namespace ATG.PAResearch.L2517
open PNP.Meta.PA ATG.TwoSorted

def numericStrings : Model where
  Num := Nat
  Str := Nat
  zero := 0
  one := 1
  add := Nat.add
  mul := Nat.mul
  length := lenNum
  le := Nat.le
  bit := fun i z=>z.testBit i=true

theorem env_liftMap (ρ : Nat→Nat) (s : TS) (x : Nat) :
    env (pushE x ρ) (liftMap s)=env ρ s := by
  funext i
  exact liftT_evalE x ρ (s i)

theorem env_lift2 (ρ : Nat→Nat) (s : TS) (x y : Nat) :
    env (pushE y (pushE x ρ)) (lift2 s)=env ρ s := by
  rw [lift2,env_liftMap,env_liftMap]

def termD (n s : TS) : NTerm → PATerm → DFormula
  | .var i,z=>.eq z (n i)
  | .zero,z=>.eq z .zero
  | .one,z=>.eq z (.succ .zero)
  | .length j,z=>lenD (s j) z
  | .add a b,z=>.ex (.ex (dand (dand
      (termD (lift2 n) (lift2 s) a (.var 1))
      (termD (lift2 n) (lift2 s) b (.var 0)))
      (.eq (liftT (liftT z)) (.add (.var 1) (.var 0)))))
  | .mul a b,z=>.ex (.ex (dand (dand
      (termD (lift2 n) (lift2 s) a (.var 1))
      (termD (lift2 n) (lift2 s) b (.var 0)))
      (.eq (liftT (liftT z)) (.mul (.var 1) (.var 0)))))

theorem termD_exact (t : NTerm) (n s : TS) (z : PATerm) (ρ : Nat→Nat) :
    (termD n s t z).evalE ρ ↔ z.evalE ρ=evalTerm numericStrings (env ρ n) (env ρ s) t := by
  induction t generalizing n s z ρ with
  | var i => rfl
  | zero => rfl
  | one => rfl
  | length i => exact lenD_eval _ _ _
  | add a b ia ib =>
    change (∃ x y, (dand (dand _ _) _).evalE (pushE y (pushE x ρ))) ↔ _
    constructor
    · rintro ⟨x,y,h⟩
      rw [dand_evalE,dand_evalE,ia,ib,env_lift2,env_lift2] at h
      obtain ⟨⟨hx,hy⟩,hz⟩:=h
      change x=evalTerm numericStrings (env ρ n) (env ρ s) a at hx
      change y=evalTerm numericStrings (env ρ n) (env ρ s) b at hy
      change (liftT (liftT z)).evalE (pushE y (pushE x ρ))=x+y at hz
      rw [liftT_evalE,liftT_evalE,hx,hy] at hz
      exact hz
    · intro hz
      refine ⟨evalTerm numericStrings (env ρ n) (env ρ s) a,
        evalTerm numericStrings (env ρ n) (env ρ s) b,?_⟩
      rw [dand_evalE,dand_evalE,ia,ib,env_lift2,env_lift2]
      refine ⟨⟨rfl,rfl⟩,?_⟩
      change (liftT (liftT z)).evalE (pushE _ (pushE _ ρ))=_+_
      rwa [liftT_evalE,liftT_evalE]
  | mul a b ia ib =>
    change (∃ x y, (dand (dand _ _) _).evalE (pushE y (pushE x ρ))) ↔ _
    constructor
    · rintro ⟨x,y,h⟩
      rw [dand_evalE,dand_evalE,ia,ib,env_lift2,env_lift2] at h
      obtain ⟨⟨hx,hy⟩,hz⟩:=h
      change x=evalTerm numericStrings (env ρ n) (env ρ s) a at hx
      change y=evalTerm numericStrings (env ρ n) (env ρ s) b at hy
      change (liftT (liftT z)).evalE (pushE y (pushE x ρ))=x*y at hz
      rw [liftT_evalE,liftT_evalE,hx,hy] at hz
      exact hz
    · intro hz
      refine ⟨evalTerm numericStrings (env ρ n) (env ρ s) a,
        evalTerm numericStrings (env ρ n) (env ρ s) b,?_⟩
      rw [dand_evalE,dand_evalE,ia,ib,env_lift2,env_lift2]
      refine ⟨⟨rfl,rfl⟩,?_⟩
      change (liftT (liftT z)).evalE (pushE _ (pushE _ ρ))=_*_
      rwa [liftT_evalE,liftT_evalE]

def cmpD (n s : TS) (a b : NTerm) (le : Bool) : DFormula :=
  .ex (.ex (dand (dand (termD (lift2 n) (lift2 s) a (.var 1))
    (termD (lift2 n) (lift2 s) b (.var 0)))
    (if le then dle (.var 1) (.var 0) else .eq (.var 1) (.var 0))))

theorem cmpD_exact (n s : TS) (a b : NTerm) (le : Bool) (ρ : Nat→Nat) :
    (cmpD n s a b le).evalE ρ ↔
      if le then Nat.le (evalTerm numericStrings (env ρ n) (env ρ s) a) (evalTerm numericStrings (env ρ n) (env ρ s) b)
      else evalTerm numericStrings (env ρ n) (env ρ s) a=evalTerm numericStrings (env ρ n) (env ρ s) b := by
  change (∃ x y, (dand (dand _ _) _).evalE (pushE y (pushE x ρ))) ↔ _
  constructor
  · rintro ⟨x,y,h⟩
    rw [dand_evalE,dand_evalE,termD_exact,termD_exact,env_lift2,env_lift2] at h
    obtain ⟨⟨hx,hy⟩,hr⟩:=h
    change x=evalTerm numericStrings (env ρ n) (env ρ s) a at hx
    change y=evalTerm numericStrings (env ρ n) (env ρ s) b at hy
    subst x; subst y
    cases le <;> simp [DFormula.evalE,dle_evalE,PATerm.evalE,pushE] at hr ⊢ <;> exact hr
  · intro h
    refine ⟨evalTerm numericStrings (env ρ n) (env ρ s) a,evalTerm numericStrings (env ρ n) (env ρ s) b,?_⟩
    rw [dand_evalE,dand_evalE,termD_exact,termD_exact,env_lift2,env_lift2]
    refine ⟨⟨rfl,rfl⟩,?_⟩
    cases le <;> simp [DFormula.evalE,dle_evalE,PATerm.evalE,pushE] at h ⊢ <;> exact h

def numBoundD (n s : TS) (t : NTerm) : DFormula :=
  cmpD (under n) (liftMap s) (.var 0) (renameTerm Nat.succ id t) true

theorem numBoundD_exact (n s : TS) (t : NTerm) (ρ : Nat→Nat) (x : Nat) :
    (numBoundD n s t).evalE (pushE x ρ) ↔ Nat.le x (evalTerm numericStrings (env ρ n) (env ρ s) t) := by
  unfold numBoundD
  rw [cmpD_exact,env_under,env_liftMap,eval_renameTerm]
  rfl

def boundedD (n s : TS) : Formula→DFormula
  | .falsum=>.eq .zero (.succ .zero)
  | .truth=>.eq .zero .zero
  | .eq a b=>cmpD n s a b false
  | .strEq i j=>.eq (s i) (s j)
  | .le a b=>cmpD n s a b true
  | .bit t j=>.ex (dand (termD (liftMap n) (liftMap s) t (.var 0))
      (bitD (liftT (s j)) (.var 0)))
  | .not f=>.neg (boundedD n s f)
  | .and f g=>dand (boundedD n s f) (boundedD n s g)
  | .or f g=>dor (boundedD n s f) (boundedD n s g)
  | .implies f g=>.imp (boundedD n s f) (boundedD n s g)
  | .allLE t f=>.all (.imp (numBoundD n s t) (boundedD (under n) (liftMap s) f))
  | .someLE t f=>.ex (dand (numBoundD n s t) (boundedD (under n) (liftMap s) f))

theorem boundedD_exact (p : Formula) (n s : TS) (ρ : Nat→Nat) :
    (boundedD n s p).evalE ρ ↔ Eval numericStrings (env ρ n) (env ρ s) p := by
  induction p generalizing n s ρ with
  | falsum => change (0=(1:Nat)) ↔ False; decide
  | truth => change (0=(0:Nat)) ↔ True; decide
  | eq a b => exact cmpD_exact _ _ _ _ false _
  | le a b => exact cmpD_exact _ _ _ _ true _
  | strEq i j => rfl
  | bit t j =>
    change (∃ x, (dand _ _).evalE (pushE x ρ)) ↔ _
    constructor
    · rintro ⟨x,h⟩
      rw [dand_evalE,termD_exact,env_liftMap,env_liftMap,bitD_eval] at h
      obtain ⟨hx,hb⟩:=h
      change x=evalTerm numericStrings (env ρ n) (env ρ s) t at hx
      change ((liftT (s j)).evalE (pushE x ρ)).testBit x=true at hb
      rw [liftT_evalE,hx] at hb
      exact hb
    · intro h
      refine ⟨evalTerm numericStrings (env ρ n) (env ρ s) t,?_⟩
      rw [dand_evalE,termD_exact,env_liftMap,env_liftMap,bitD_eval]
      refine ⟨rfl,?_⟩
      change ((liftT (s j)).evalE (pushE _ ρ)).testBit _=true
      rwa [liftT_evalE]
  | not p ih => simp [boundedD,DFormula.evalE,Eval,ih]
  | and p q ih jh => simp [boundedD,dand_evalE,Eval,ih,jh]
  | or p q ih jh => simp [boundedD,dor_evalE,Eval,ih,jh]
  | implies p q ih jh => simp [boundedD,DFormula.evalE,Eval,ih,jh]
  | allLE t p ih =>
    simp only [boundedD,DFormula.evalE,numBoundD_exact,ih,env_under,env_liftMap]
    rfl
  | someLE t p ih =>
    change (∃ x, (dand _ _).evalE (pushE x ρ)) ↔ _
    simp only [dand_evalE,numBoundD_exact,ih,env_under,env_liftMap]
    rfl

open FullFormula

def fullD (n s : TS) : FullFormula→DFormula
  | .bounded f=>boundedD n s f
  | .falsum=>.eq .zero (.succ .zero)
  | .truth=>.eq .zero .zero
  | .and f g=>dand (fullD n s f) (fullD n s g)
  | .or f g=>dor (fullD n s f) (fullD n s g)
  | .implies f g=>.imp (fullD n s f) (fullD n s g)
  | .not f=>.neg (fullD n s f)
  | .allN f=>.all (fullD (under n) (liftMap s) f)
  | .someN f=>.ex (fullD (under n) (liftMap s) f)
  | .allS f=>.all (fullD (liftMap n) (under s) f)
  | .someS f=>.ex (fullD (liftMap n) (under s) f)

theorem fullD_exact (p : FullFormula) (n s : TS) (ρ : Nat→Nat) :
    (fullD n s p).evalE ρ ↔ Holds numericStrings (env ρ n) (env ρ s) p := by
  induction p generalizing n s ρ with
  | bounded p => exact boundedD_exact _ _ _ _
  | truth => change (0=(0:Nat)) ↔ True; decide
  | falsum => change (0=(1:Nat)) ↔ False; decide
  | not p ih => simp [fullD,DFormula.evalE,Holds,ih]
  | and p q ih jh => simp [fullD,dand_evalE,Holds,ih,jh]
  | or p q ih jh => simp [fullD,dor_evalE,Holds,ih,jh]
  | implies p q ih jh => simp [fullD,DFormula.evalE,Holds,ih,jh]
  | allN p ih =>
    simp only [fullD,DFormula.evalE,ih,env_under,env_liftMap]
    rfl
  | someN p ih =>
    simp only [fullD,DFormula.evalE,ih,env_under,env_liftMap]
    rfl
  | allS p ih =>
    simp only [fullD,DFormula.evalE,ih,env_under,env_liftMap]
    rfl
  | someS p ih =>
    simp only [fullD,DFormula.evalE,ih,env_under,env_liftMap]
    rfl

#print axioms termD_exact
#print axioms boundedD_exact
#print axioms fullD_exact
end ATG.PAResearch.L2517

-- EXACT SOURCE EXCEPT DECLARATIONS ALREADY CHECKED: research/atg/continuation/C2513_C2520/L2517/MarkedModel2517.lean
namespace ATG.PAResearch.L2517
open PNP.Meta.PA Arithmetic
variable (A : Arithmetic)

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

-- EXACT SOURCE EXCEPT DECLARATIONS ALREADY CHECKED: research/atg/continuation/C2513_C2520/L2517/FullModel2517.lean
namespace ATG.PAResearch.L2517
open PNP.Meta.PA
open ATG.TwoSorted
open Arithmetic (teval feval envT)
variable (A : Arithmetic)

def LengthRel (Q : Half A) (z k : A.α) : Prop :=
  (z=A.zero∧k=A.zero) ∨ ∃ i,k=A.succ i∧divRel A Q z i (oneA A)

def BitRel (Q : Half A) (z i : A.α) : Prop :=
  ∃ y,divRel A Q z i y ∧ A.rem y (twoA A)=oneA A

theorem lenD_internal (H : A.Base) (Q : Half A) (ρ : A.Env) (z k : PATerm) :
    feval A ρ (lenD z k)↔LengthRel A Q (teval A ρ z) (teval A ρ k) := by
  unfold lenD LengthRel
  rw [Arithmetic.dor_eval,Arithmetic.dand_eval]
  change ((teval A ρ z=A.zero∧teval A ρ k=A.zero)∨∃ i,
    feval A (Arithmetic.push i ρ) (dand _ _))↔_
  constructor
  · rintro (h|⟨i,h⟩)
    · exact Or.inl h
    · right
      rw [Arithmetic.dand_eval,Arithmetic.substF_eval,markedLengthD_internal A H Q] at h
      have h1:=h.1
      have h2:=h.2
      change teval A (Arithmetic.push i ρ) (liftT k)=A.succ i at h1
      change divRel A Q (teval A (Arithmetic.push i ρ) (liftT z)) i (oneA A) at h2
      rw [Arithmetic.liftT_eval] at h1 h2
      exact ⟨i,h1,h2⟩
  · rintro (h|⟨i,h1,h2⟩)
    · exact Or.inl h
    · right
      refine ⟨i,?_⟩
      rw [Arithmetic.dand_eval,Arithmetic.substF_eval,markedLengthD_internal A H Q]
      constructor
      · change teval A (Arithmetic.push i ρ) (liftT k)=A.succ i
        rwa [Arithmetic.liftT_eval]
      · change divRel A Q (teval A (Arithmetic.push i ρ) (liftT z)) i (oneA A)
        rwa [Arithmetic.liftT_eval]

theorem bitD_internal (H : A.Base) (Q : Half A) (ρ : A.Env) (z i : PATerm) :
    feval A ρ (bitD z i)↔BitRel A Q (teval A ρ z) (teval A ρ i) := by
  rw [bitD,Arithmetic.substF_eval,markedBitD_internal A H Q]
  rfl

-- Only independently specified length graph existence/functionality
-- remains; bit is literally the paid internal quotient/remainder relation.
structure WordGraphs (A : Arithmetic) (Q : Half A) where
  len : A.α→A.α
  len_exact : ∀ z k,LengthRel A Q z k↔k=len z

def wordModel (Q : Half A) (G : WordGraphs A Q) : Model where
  Num:=A.α
  Str:=A.α
  zero:=A.zero
  one:=A.succ A.zero
  add:=A.add
  mul:=A.mul
  length:=G.len
  le:=A.le
  bit:=fun i z=>BitRel A Q z i

theorem lenD_graph (H : A.Base) (Q : Half A) (G : WordGraphs A Q)
    (ρ : A.Env) (z k : PATerm) :
    feval A ρ (lenD z k) ↔ teval A ρ k=G.len (teval A ρ z) :=
  (lenD_internal A H Q ρ z k).trans (G.len_exact _ _)

theorem termD_model (H : A.Base) (Q : Half A) (G : WordGraphs A Q) (t : NTerm) (n s : TS) (z : PATerm) (ρ : A.Env) :
    feval A ρ (termD n s t z) ↔ teval A ρ z=evalTerm (wordModel A Q G) (envT A ρ n) (envT A ρ s) t := by
  induction t generalizing n s z ρ with
  | var i => rfl
  | zero => rfl
  | one => rfl
  | length i => exact lenD_graph A H Q G _ _ _
  | add a b ia ib =>
    change (∃ x y, feval A (Arithmetic.push y (Arithmetic.push x ρ)) (dand (dand _ _) _)) ↔ _
    constructor
    · rintro ⟨x,y,h⟩
      rw [Arithmetic.dand_eval,Arithmetic.dand_eval,ia,ib,Arithmetic.env_lift2,Arithmetic.env_lift2] at h
      obtain ⟨⟨hx,hy⟩,hz⟩:=h
      change x=evalTerm (wordModel A Q G) (envT A ρ n) (envT A ρ s) a at hx
      change y=evalTerm (wordModel A Q G) (envT A ρ n) (envT A ρ s) b at hy
      change teval A (Arithmetic.push y (Arithmetic.push x ρ)) (liftT (liftT z))=A.add x y at hz
      rw [Arithmetic.liftT_eval,Arithmetic.liftT_eval,hx,hy] at hz
      exact hz
    · intro hz
      refine ⟨evalTerm (wordModel A Q G) (envT A ρ n) (envT A ρ s) a,
        evalTerm (wordModel A Q G) (envT A ρ n) (envT A ρ s) b,?_⟩
      rw [Arithmetic.dand_eval,Arithmetic.dand_eval,ia,ib,Arithmetic.env_lift2,Arithmetic.env_lift2]
      refine ⟨⟨rfl,rfl⟩,?_⟩
      change teval A (Arithmetic.push _ (Arithmetic.push _ ρ)) (liftT (liftT z))=A.add _ _
      rwa [Arithmetic.liftT_eval,Arithmetic.liftT_eval]
  | mul a b ia ib =>
    change (∃ x y, feval A (Arithmetic.push y (Arithmetic.push x ρ)) (dand (dand _ _) _)) ↔ _
    constructor
    · rintro ⟨x,y,h⟩
      rw [Arithmetic.dand_eval,Arithmetic.dand_eval,ia,ib,Arithmetic.env_lift2,Arithmetic.env_lift2] at h
      obtain ⟨⟨hx,hy⟩,hz⟩:=h
      change x=evalTerm (wordModel A Q G) (envT A ρ n) (envT A ρ s) a at hx
      change y=evalTerm (wordModel A Q G) (envT A ρ n) (envT A ρ s) b at hy
      change teval A (Arithmetic.push y (Arithmetic.push x ρ)) (liftT (liftT z))=A.mul x y at hz
      rw [Arithmetic.liftT_eval,Arithmetic.liftT_eval,hx,hy] at hz
      exact hz
    · intro hz
      refine ⟨evalTerm (wordModel A Q G) (envT A ρ n) (envT A ρ s) a,
        evalTerm (wordModel A Q G) (envT A ρ n) (envT A ρ s) b,?_⟩
      rw [Arithmetic.dand_eval,Arithmetic.dand_eval,ia,ib,Arithmetic.env_lift2,Arithmetic.env_lift2]
      refine ⟨⟨rfl,rfl⟩,?_⟩
      change teval A (Arithmetic.push _ (Arithmetic.push _ ρ)) (liftT (liftT z))=A.mul _ _
      rwa [Arithmetic.liftT_eval,Arithmetic.liftT_eval]


theorem cmpD_model (H : A.Base) (Q : Half A) (G : WordGraphs A Q) (n s : TS) (a b : NTerm) (le : Bool) (ρ : A.Env) :
    feval A ρ (cmpD n s a b le) ↔
      if le then A.le (evalTerm (wordModel A Q G) (envT A ρ n) (envT A ρ s) a) (evalTerm (wordModel A Q G) (envT A ρ n) (envT A ρ s) b)
      else evalTerm (wordModel A Q G) (envT A ρ n) (envT A ρ s) a=evalTerm (wordModel A Q G) (envT A ρ n) (envT A ρ s) b := by
  change (∃ x y, feval A (Arithmetic.push y (Arithmetic.push x ρ)) (dand (dand _ _) _)) ↔ _
  constructor
  · rintro ⟨x,y,h⟩
    rw [Arithmetic.dand_eval,Arithmetic.dand_eval,termD_model A H Q G,termD_model A H Q G,Arithmetic.env_lift2,Arithmetic.env_lift2] at h
    obtain ⟨⟨hx,hy⟩,hr⟩:=h
    change x=evalTerm (wordModel A Q G) (envT A ρ n) (envT A ρ s) a at hx
    change y=evalTerm (wordModel A Q G) (envT A ρ n) (envT A ρ s) b at hy
    subst x; subst y
    cases le <;> simp [Arithmetic.feval,Arithmetic.dle_eval A H,Arithmetic.teval,Arithmetic.push] at hr ⊢ <;> exact hr
  · intro h
    refine ⟨evalTerm (wordModel A Q G) (envT A ρ n) (envT A ρ s) a,evalTerm (wordModel A Q G) (envT A ρ n) (envT A ρ s) b,?_⟩
    rw [Arithmetic.dand_eval,Arithmetic.dand_eval,termD_model A H Q G,termD_model A H Q G,Arithmetic.env_lift2,Arithmetic.env_lift2]
    refine ⟨⟨rfl,rfl⟩,?_⟩
    cases le <;> simp [Arithmetic.feval,Arithmetic.dle_eval A H,Arithmetic.teval,Arithmetic.push] at h ⊢ <;> exact h


theorem numBoundD_model (H : A.Base) (Q : Half A) (G : WordGraphs A Q) (n s : TS) (t : NTerm) (ρ : A.Env) (x : A.α) :
    feval A (Arithmetic.push x ρ) (numBoundD n s t) ↔ A.le x (evalTerm (wordModel A Q G) (envT A ρ n) (envT A ρ s) t) := by
  unfold numBoundD
  rw [cmpD_model A H Q G,Arithmetic.env_under,Arithmetic.env_liftMap,eval_renameTerm]
  rfl


theorem boundedD_model (H : A.Base) (Q : Half A) (G : WordGraphs A Q) (p : Formula) (n s : TS) (ρ : A.Env) :
    feval A ρ (boundedD n s p) ↔ Eval (wordModel A Q G) (envT A ρ n) (envT A ρ s) p := by
  induction p generalizing n s ρ with
  | falsum => change (A.zero=A.succ A.zero) ↔ False; exact ⟨fun h=>H.zeroNeOne h,False.elim⟩
  | truth => change (A.zero=A.zero) ↔ True; exact ⟨fun _=>trivial,fun _=>rfl⟩
  | eq a b => exact cmpD_model A H Q G _ _ _ _ false _
  | le a b => exact cmpD_model A H Q G _ _ _ _ true _
  | strEq i j => rfl
  | bit t j =>
    change (∃ x, feval A (Arithmetic.push x ρ) (dand _ _)) ↔ _
    constructor
    · rintro ⟨x,h⟩
      rw [Arithmetic.dand_eval,termD_model A H Q G,Arithmetic.env_liftMap,Arithmetic.env_liftMap,bitD_internal A H Q] at h
      obtain ⟨hx,hb⟩:=h
      change x=evalTerm (wordModel A Q G) (envT A ρ n) (envT A ρ s) t at hx
      change BitRel A Q (teval A (Arithmetic.push x ρ) (liftT (s j))) x at hb
      rw [Arithmetic.liftT_eval,hx] at hb
      exact hb
    · intro h
      refine ⟨evalTerm (wordModel A Q G) (envT A ρ n) (envT A ρ s) t,?_⟩
      rw [Arithmetic.dand_eval,termD_model A H Q G,Arithmetic.env_liftMap,Arithmetic.env_liftMap,bitD_internal A H Q]
      refine ⟨rfl,?_⟩
      change BitRel A Q (teval A (Arithmetic.push _ ρ) (liftT (s j))) _
      rwa [Arithmetic.liftT_eval]
  | not p ih => simp [boundedD,Arithmetic.feval,Eval,ih]
  | and p q ih jh => simp [boundedD,Arithmetic.dand_eval,Eval,ih,jh]
  | or p q ih jh => simp [boundedD,Arithmetic.dor_eval,Eval,ih,jh]
  | implies p q ih jh => simp [boundedD,Arithmetic.feval,Eval,ih,jh]
  | allLE t p ih =>
    simp only [boundedD,Arithmetic.feval,numBoundD_model A H Q G,ih,Arithmetic.env_under,Arithmetic.env_liftMap]
    rfl
  | someLE t p ih =>
    change (∃ x, feval A (Arithmetic.push x ρ) (dand _ _)) ↔ _
    simp only [Arithmetic.dand_eval,numBoundD_model A H Q G,ih,Arithmetic.env_under,Arithmetic.env_liftMap]
    rfl


open FullFormula
theorem fullD_model (H : A.Base) (Q : Half A) (G : WordGraphs A Q) (p : FullFormula) (n s : TS) (ρ : A.Env) :
    feval A ρ (fullD n s p) ↔ Holds (wordModel A Q G) (envT A ρ n) (envT A ρ s) p := by
  induction p generalizing n s ρ with
  | bounded p => exact boundedD_model A H Q G _ _ _ _
  | truth => change (A.zero=A.zero) ↔ True; exact ⟨fun _=>trivial,fun _=>rfl⟩
  | falsum => change (A.zero=A.succ A.zero) ↔ False; exact ⟨fun h=>H.zeroNeOne h,False.elim⟩
  | not p ih => simp [fullD,Arithmetic.feval,Holds,ih]
  | and p q ih jh => simp [fullD,Arithmetic.dand_eval,Holds,ih,jh]
  | or p q ih jh => simp [fullD,Arithmetic.dor_eval,Holds,ih,jh]
  | implies p q ih jh => simp [fullD,Arithmetic.feval,Holds,ih,jh]
  | allN p ih =>
    simp only [fullD,Arithmetic.feval,ih,Arithmetic.env_under,Arithmetic.env_liftMap]
    rfl
  | someN p ih =>
    simp only [fullD,Arithmetic.feval,ih,Arithmetic.env_under,Arithmetic.env_liftMap]
    rfl
  | allS p ih =>
    simp only [fullD,Arithmetic.feval,ih,Arithmetic.env_under,Arithmetic.env_liftMap]
    rfl
  | someS p ih =>
    simp only [fullD,Arithmetic.feval,ih,Arithmetic.env_under,Arithmetic.env_liftMap]
    rfl


#print axioms termD_model
#print axioms boundedD_model
#print axioms fullD_model
end ATG.PAResearch.L2517

-- EXACT SOURCE EXCEPT DECLARATIONS ALREADY CHECKED: research/atg/continuation/C2513_C2520/L2517/CanonicalPA2517.lean
namespace ATG.PAResearch.L2517
open ATG.TwoSorted PNP.Meta.PA

abbrev Word := List Bool
def Canonical (w : Word) : Prop := w=[] ∨ w.getLast?=some true
def decode (w : Word) : Nat :=
  match w with
  | [] => 0
  | b::w => 2*decode w+b.toNat

theorem decode_mod (b : Bool) (w : Word) :
    decode (b::w)%2=b.toNat := by cases b <;> simp [decode] <;> omega

theorem decode_div (b : Bool) (w : Word) :
    decode (b::w)/2=decode w := by cases b <;> simp [decode] <;> omega

theorem decode_bit (w : Word) (i : Nat) :
    (decode w).testBit i=(w[i]?).getD false := by
  induction w generalizing i with
  | nil => simp [decode]
  | cons b w ih =>
    cases i with
    | zero =>
      rw [Nat.testBit_zero,decode_mod]
      cases b <;> rfl
    | succ i => rw [Nat.testBit_succ,decode_div,ih]; rfl

theorem canonical_tail (b : Bool) (w : Word) (h : Canonical (b::w)) :
    Canonical w := by
  cases w with
  | nil => exact Or.inl rfl
  | cons x w => simpa [Canonical] using h

theorem decode_bound (w : Word) : decode w<2^w.length := by
  induction w with
  | nil => decide
  | cons b w ih =>
    simp only [List.length_cons,Nat.pow_succ,decode]
    cases b <;> simp <;> omega

theorem decode_canon_lower (w : Word) (h : Canonical w) (hne : w≠[]) :
    2^(w.length-1)≤decode w := by
  induction w with
  | nil => contradiction
  | cons b w ih =>
    cases w with
    | nil =>
      have hb : b=true := by simpa [Canonical] using h
      subst b
      decide
    | cons c w =>
      have hc := canonical_tail _ _ h
      have hlo := ih hc (by simp)
      simp only [List.length_cons,Nat.add_sub_cancel] at hlo ⊢
      rw [Nat.pow_succ]
      change 2^w.length*2 ≤ 2*decode (c::w)+b.toNat
      omega

theorem decode_len (w : Word) (h : Canonical w) :
    lenNum (decode w)=w.length := by
  cases w with
  | nil => rfl
  | cons b w =>
    have hlo := decode_canon_lower (b::w) h (by simp)
    have hhi := decode_bound (b::w)
    have hp := Nat.two_pow_pos ((b::w).length-1)
    have hn : decode (b::w)≠0 := by omega
    have he : (decode (b::w)).log2=(b::w).length-1 :=
      (Nat.log2_eq_iff hn).mpr ⟨hlo,by simpa using hhi⟩
    simp [lenNum,hn,he]

theorem canonical_decode_inj (w v : Word) (hw : Canonical w) (hv : Canonical v)
    (he : decode w=decode v) : w=v := by
  have hl : w.length=v.length := by rw [←decode_len w hw,←decode_len v hv,he]
  induction w generalizing v with
  | nil => cases v <;> simp_all
  | cons b w ih =>
    cases v with
    | nil => simp at hl
    | cons c v =>
      have hb := congrArg (fun x=>x%2) he
      change decode (b::w)%2=decode (c::v)%2 at hb
      rw [decode_mod,decode_mod] at hb
      have hbc : b=c := by cases b <;> cases c <;> simp_all
      have ht := congrArg (fun x=>x/2) he
      change decode (b::w)/2=decode (c::v)/2 at ht
      rw [decode_div,decode_div] at ht
      simp only [List.length_cons] at hl
      rw [hbc,ih _ (canonical_tail _ _ hw) (canonical_tail _ _ hv) ht (by omega)]

theorem decode_surj (z : Nat) : ∃ w : Word, Canonical w ∧ decode w=z := by
  induction z using Nat.strongRecOn with
  | ind z ih =>
    by_cases hz : z=0
    · exact ⟨[],Or.inl rfl,by simp [decode,hz]⟩
    · have hlt : z/2<z := by omega
      obtain ⟨w,hw,he⟩ := ih (z/2) hlt
      let b:=decide (z%2=1)
      refine ⟨b::w,?_,?_⟩
      · cases w with
        | nil =>
          have hq : z/2=0 := by simpa [decode] using he.symm
          have hz1 : z=1 := by omega
          simp [Canonical,b,hz1]
        | cons a w => simpa [Canonical] using hw
      · change 2*decode w+b.toNat=z
        rw [he]
        by_cases hbit : z%2=1
        · simp [b,hbit]; omega
        · simp [b,hbit]; omega

def canonicalModel : Model where
  Num := Nat
  Str := {w:Word // Canonical w}
  zero:=0
  one:=1
  add:=Nat.add
  mul:=Nat.mul
  le:=Nat.le
  length:=fun w=>w.val.length
  bit:=fun i w=>(w.val[i]?).getD false=true

def canEmbedding : InitialEmbedding canonicalModel numericStrings where
  num:=id
  str:=fun w=>decode w.val
  num_injective:=fun {_ _} h=>h
  str_injective:=fun {w v} h=>Subtype.ext (canonical_decode_inj w.val v.val w.property v.property h)
  map_zero:=rfl
  map_one:=rfl
  map_add:=fun _ _=>rfl
  map_mul:=fun _ _=>rfl
  map_length:=fun w=> (decode_len w.val w.property).symm
  map_le:=fun _ _=>Iff.rfl
  map_bit:=fun i w=>by change ((w.val[(show Nat from i)]?).getD false=true ↔ (decode w.val).testBit i=true); rw [decode_bit]
  num_initial:=fun _ y _=>⟨y,rfl⟩

theorem sImage_push (s : SEnv canonicalModel) (w : canonicalModel.Str) :
    canEmbedding.sImage (push w s)=push (decode w.val) (canEmbedding.sImage s) := by
  funext i
  cases i <;> rfl

theorem full_canonical (p : FullFormula) (n : NEnv canonicalModel) (s : SEnv canonicalModel) :
    FullFormula.Holds canonicalModel n s p ↔
      FullFormula.Holds numericStrings (canEmbedding.nImage n) (canEmbedding.sImage s) p := by
  induction p generalizing n s with
  | bounded f => exact canEmbedding.bounded_absoluteness f n s
  | falsum => rfl
  | truth => rfl
  | and p q ih jh => simp [FullFormula.Holds,ih,jh]
  | or p q ih jh => simp [FullFormula.Holds,ih,jh]
  | implies p q ih jh => simp [FullFormula.Holds,ih,jh]
  | not p ih => simp [FullFormula.Holds,ih]
  | allN p ih =>
    change (∀ x : Nat, FullFormula.Holds canonicalModel (push x n) s p) ↔
      (∀ x : Nat, FullFormula.Holds numericStrings (push x (canEmbedding.nImage n)) (canEmbedding.sImage s) p)
    constructor <;> intro h x
    · exact (ih _ _).mp (h x)
    · exact (ih _ _).mpr (h x)
  | someN p ih =>
    change (∃ x : Nat, FullFormula.Holds canonicalModel (push x n) s p) ↔
      (∃ x : Nat, FullFormula.Holds numericStrings (push x (canEmbedding.nImage n)) (canEmbedding.sImage s) p)
    constructor <;> rintro ⟨x,h⟩
    · exact ⟨x,(ih _ _).mp h⟩
    · exact ⟨x,(ih _ _).mpr h⟩
  | allS p ih =>
    change (∀ w : {w:Word // Canonical w}, FullFormula.Holds canonicalModel n (push w s) p) ↔
      (∀ z : Nat, FullFormula.Holds numericStrings (canEmbedding.nImage n) (push z (canEmbedding.sImage s)) p)
    constructor
    · intro h z
      obtain ⟨w,hw,rfl⟩:=decode_surj z
      simpa [sImage_push] using (ih n (push ⟨w,hw⟩ s)).mp (h ⟨w,hw⟩)
    · intro h w
      apply (ih _ _).mpr
      rw [sImage_push]
      exact h (decode w.val)
  | someS p ih =>
    change (∃ w : {w:Word // Canonical w}, FullFormula.Holds canonicalModel n (push w s) p) ↔
      (∃ z : Nat, FullFormula.Holds numericStrings (canEmbedding.nImage n) (push z (canEmbedding.sImage s)) p)
    constructor
    · rintro ⟨w,h⟩
      refine ⟨decode w.val,?_⟩
      simpa [sImage_push] using (ih n (push w s)).mp h
    · rintro ⟨z,h⟩
      obtain ⟨w,hw,rfl⟩:=decode_surj z
      refine ⟨⟨w,hw⟩,(ih _ _).mpr ?_⟩
      rwa [sImage_push]

def zeroMap : TS := fun _=>.zero
def arithSentence (p : FullFormula) : DFormula := fullD zeroMap zeroMap p
theorem arithSentence_exact (p : FullFormula) (ρ : Nat→Nat) :
    (arithSentence p).evalE ρ ↔
      FullFormula.Holds canonicalModel (fun _=>canonicalModel.zero) (fun _=>⟨[],Or.inl rfl⟩) p := by
  rw [arithSentence,fullD_exact,full_canonical]
  rfl

#print axioms decode_bit
#print axioms decode_len
#print axioms decode_surj
#print axioms full_canonical
#print axioms arithSentence_exact
end ATG.PAResearch.L2517

-- EXACT SOURCE EXCEPT DECLARATIONS ALREADY CHECKED: research/atg/continuation/C2513_C2520/L2517/LengthModel2517.lean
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

-- EXACT SOURCE EXCEPT DECLARATIONS ALREADY CHECKED: research/atg/continuation/C2513_C2520/L2517/LengthUnique2517.lean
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

-- EXACT SOURCE EXCEPT DECLARATIONS ALREADY CHECKED: research/atg/continuation/C2513_C2520/L2517/NamedNativePA2517.lean

namespace ATG.PAResearch.L2517
open PNP.Meta.PA
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATG.StandardV0
open PaperI.OrdinaryVerifier
open ATG.PaperII.OrdinaryTV0Standard1070
open ATG.PaperII.BinarySharpSAT1071
open PNP.Complexity

-- Literally compile the archived original source, not a replacement SAT encoding.
def PA_TDec : DFormula := arithSentence OrdinaryTDecFormula

theorem actual_canonical_same :
    canonicalModel=stdCanonical := rfl

theorem actual_PA_TDec_standard_iff (ρ : Nat→Nat) :
    PA_TDec.evalE ρ ↔ PeqNP := by
  rw [PA_TDec,arithSentence_exact]
  change Holds stdCanonical (fun _=>stdCanonical.zero) (fun _=>⟨[],Or.inl rfl⟩) OrdinaryTDecFormula ↔ _
  exact standard_old_ordinary_iff _ _

theorem actual_PA_BinaryTDec_standard_iff (ρ : Nat→Nat) :
    PA_TDec.evalE ρ ↔
      ATG.BinaryPVFOL.Holds ATG.BinaryPVFOL.standardStructure Fin.elim0 BinaryTDec := by
  exact (actual_PA_TDec_standard_iff ρ).trans binary_standard_iff.symm

-- Literal old historical terminal formula interpreted on arbitrary arithmetic
-- carriers. This checks the old formula itself, not only standard meaning.
theorem actual_named_native_model
    (A : Arithmetic) (H : A.Base) (B : A.BetaExtend) (I : A.Induction)
    (Q : Half A) (L : LengthLaws A Q) (ρ : A.Env) :
    Arithmetic.feval A ρ PA_TDec ↔
      Holds (wordModel A Q (actualWordGraphs A H B I Q L))
        (fun _=>A.zero) (fun _=>A.zero) OrdinaryTDecFormula := by
  unfold PA_TDec arithSentence
  rw [fullD_model_actual_words A H B I Q L]
  rfl

#print axioms actual_canonical_same
#print axioms actual_PA_TDec_standard_iff
#print axioms actual_PA_BinaryTDec_standard_iff
#print axioms actual_named_native_model
end ATG.PAResearch.L2517

-- EXACT SOURCE EXCEPT DECLARATIONS ALREADY CHECKED: research/atg/continuation/C2521_C2528/L2525/PAExpansion2525.lean
namespace ATG.PAResearch.L2525
open PNP.Meta.PA ATG.PAResearch.L2517
open Arithmetic (feval teval push)
variable (A : Arithmetic)

-- Definitional expansion of the bare Peano carrier. The original
-- auxiliary le/lt/rem fields are ignored; order and remainder derived.
noncomputable def expanded_half (C:Core A) : Half (expanded A C) where
  half:=fun x=>intendedDiv A C x (twoA A)
  graph:=fun x y=>quotient_range A C x (twoA A) y (succ_pos A C _)

theorem two_mul (C:Core A) (x:A.α) :
    A.mul (twoA A) x=A.add x x := by
  change A.mul (A.succ (A.succ A.zero)) x=A.add x x
  rw [succ_mul A C,succ_mul A C,zero_mul A C,zero_add A C]

theorem half_zero (C:Core A) :
    (expanded_half A C).half A.zero=A.zero := by
  have hg:=intended_div_graph A C A.zero (twoA A) (succ_pos A C _)
  have h0:DivRel A A.zero (twoA A) A.zero A.zero := by
    exact ⟨by rw [C.mul0,C.add0],succ_pos A C _⟩
  exact (div_unique A C _ _ _ _ _ _ hg h0).1

theorem half_one (C:Core A) :
    (expanded_half A C).half (oneA A)=A.zero := by
  have hg:=intended_div_graph A C (oneA A) (twoA A) (succ_pos A C _)
  have h0:DivRel A (oneA A) (twoA A) A.zero (oneA A) := by
    exact ⟨by rw [C.mul0,zero_add A C],lt_self_succ A C _⟩
  exact (div_unique A C _ _ _ _ _ _ hg h0).1

theorem half_positive_except_one (C:Core A) (x:A.α)
    (hp:ltP A A.zero x) (hne:x≠oneA A) :
    ltP A A.zero ((expanded_half A C).half x) := by
  rcases zero_or_pos A C ((expanded_half A C).half x) with h0|h
  · have hb:=div_bound A C x (twoA A) _ _ (intended_div_graph A C x (twoA A) (succ_pos A C _))
    change intendedDiv A C x (twoA A)=A.zero at h0
    rw [h0,mul_one A C] at hb
    have hx:ltP A x (twoA A):=hb.2
    rcases (lt_succ_cases A C x (oneA A)).mp hx with hlt|he
    · exact False.elim (lt_not_le A C _ _ hp ((lt_succ_le A C _ _).mp hlt))
    · exact False.elim (hne he)
  · exact h

theorem half_succ_le (C:Core A) (x:A.α) (hp:ltP A A.zero x) :
    leP A (A.succ ((expanded_half A C).half x)) x := by
  let q:=intendedDiv A C x (twoA A)
  change leP A (A.succ q) x
  rcases zero_or_pos A C q with hz|hq
  · rw [hz]; exact one_le_of_pos A C x hp
  · have hle:=one_le_of_pos A C q hq
    have ha:=add_mono_left A C (oneA A) q q hle
    rw [add_one A C,←two_mul A C] at ha
    have hb:leP A (A.mul (twoA A) q) x :=
      (div_bound A C x (twoA A) q _ (intended_div_graph A C x (twoA A) (succ_pos A C _))).1
    exact le_trans A C _ _ _ ha hb

theorem half_step_budget (C:Core A) (i q:A.α) (hp:ltP A A.zero q) :
    leP A (A.add (A.succ i) ((expanded_half A C).half q)) (A.add i q) := by
  have h:=add_mono_left A C _ _ i (half_succ_le A C q hp)
  rw [C.addS] at h
  rw [succ_add A C]
  exact h

theorem add_le_self (C:Core A) (z q:A.α) (h:leP A (A.add z q) z) : q=A.zero := by
  rcases zero_or_pos A C q with hz|hp
  · exact hz
  · obtain ⟨d,hd⟩:=h
    rw [add_assoc A C] at hd
    have he:A.add q d=A.zero:=add_cancel_left A C _ _ z (hd.trans (C.add0 _).symm)
    have hle:leP A q A.zero:=⟨d,he⟩
    exact False.elim (lt_not_le A C _ _ hp hle)

theorem expanded_length_laws (C:Core A) : LengthLaws (expanded A C) (expanded_half A C) where
  zeroOrPos:=zero_or_pos A C
  posNeZero:=pos_ne_zero A C
  zeroAdd:=zero_add A C
  leTrans:=fun h1 h2=>le_trans A C _ _ _ h1 h2
  ltLeTrans:=fun h1 h2=>lt_le_trans A C _ _ _ h1 h2
  ltTrans:=fun h1 h2=>lt_trans A C _ _ _ h1 h2
  trichotomy:=trichotomy A C
  addLeSelf:=add_le_self A C
  halfZero:=half_zero A C
  halfOne:=half_one A C
  halfPositiveExceptOne:=half_positive_except_one A C
  stepBudget:=half_step_budget A C

#print axioms feval_expanded
#print axioms expanded_induction
#print axioms expanded_base
#print axioms expanded_half
#print axioms expanded_length_laws
end ATG.PAResearch.L2525

-- EXACT SOURCE EXCEPT DECLARATIONS ALREADY CHECKED: research/atg/continuation/C2521_C2528/L2525/PANative2525.lean
namespace ATG.PAResearch.L2525
open PNP.Meta.PA ATG.PAResearch.L2517
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open PaperI.OrdinaryVerifier
open Arithmetic (feval)
variable (A : Arithmetic)

-- Derived canonical numeric-string model on the actual PA carrier.
-- Every operation and code exists from the six literal Peano axioms
-- and actual first-order induction; no external arithmetic/β hypothesis.
noncomputable def actual_PA_words (P:ModelsPA A) : Model :=
  let C:=core_of_literal_PA A P
  let E:=expanded A C
  wordModel E (expanded_half A C)
    (actualWordGraphs E (expanded_base A C) (expanded_beta A C)
      (expanded_induction A C) (expanded_half A C) (expanded_length_laws A C))

theorem actual_all_fullFormula_PA_model (P:ModelsPA A)
    (p:FullFormula) (ρ:A.Env) :
    feval A ρ (arithSentence p)↔
      Holds (actual_PA_words A P) (fun _=>A.zero) (fun _=>A.zero) p := by
  let C:=core_of_literal_PA A P
  exact (feval_expanded A C ρ (arithSentence p)).symm.trans
    (arithSentence_model (expanded A C) (expanded_base A C) (expanded_beta A C)
      (expanded_induction A C) (expanded_half A C) (expanded_length_laws A C) p ρ)

-- Exact historical ordinary terminal-computation formula, not a new
-- proxy SAT sentence. Pure PA syntax under the genuine PA model axioms.
theorem actual_named_PA_model (P:ModelsPA A) (ρ:A.Env) :
    feval A ρ PA_TDec ↔
      Holds (actual_PA_words A P) (fun _=>A.zero) (fun _=>A.zero) OrdinaryTDecFormula := by
  exact actual_all_fullFormula_PA_model A P OrdinaryTDecFormula ρ

#print axioms actual_all_fullFormula_PA_model
#print axioms actual_named_PA_model
end ATG.PAResearch.L2525

-- EXACT SOURCE EXCEPT DECLARATIONS ALREADY CHECKED: research/atg/continuation/C2529_C2536/L2533/NativePA2533.lean
namespace ATG.PAResearch.L2533
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open PaperI.OrdinaryVerifier PaperI.ActualDecisionSyntax
open PaperI.NativeFormula PaperI.PrefixCNF PaperI.PrefixRecord PaperI.PrefixAcquire PaperI.PrefixAssemble PaperI.PrefixInternal PaperI.PrefixAssignment PaperI.PrefixTokens PaperI.PrefixPopulate PaperI.PrefixReverse PaperI.PrefixVerifier PaperI.PrefixGeneric ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open Arithmetic (feval)
variable (A : Arithmetic)

theorem actual_suc (P:ModelsPA A) (x:A.α) :
    suc (actual_PA_words A P) x=A.succ x := by
  change A.add x (oneA A)=A.succ x
  exact add_one A (core_of_literal_PA A P) x

theorem actual_marker_sem (P:ModelsPA A)
    (n:NEnv (actual_PA_words A P)) (s:SEnv (actual_PA_words A P)) :
    Eval (actual_PA_words A P) n s markedFormula ↔ MarkedI (actual_PA_words A P) (s 0) := by
  simp only [markedFormula,MarkedI,eval_ex,eval_conj,eval_eqE,eval_bitE,mval_lenI,mval_succ,val_boundVar]
  refine ⟨fun ⟨i,_,he,hb⟩=>⟨i,he,hb⟩,?_⟩
  rintro ⟨i,he,hb⟩
  refine ⟨i,?_,he,hb⟩
  change (actual_PA_words A P).le i ((actual_PA_words A P).length (s 0))
  rw [he,actual_suc]
  exact ⟨oneA A,add_one A (core_of_literal_PA A P) _⟩

theorem actual_named_PA_semantics (P:ModelsPA A) (ρ:A.Env) :
    feval A ρ PA_TDec ↔ OrdinaryTDecI (actual_PA_words A P) := by
  rw [actual_named_PA_model A P]
  unfold OrdinaryTDecFormula OrdinaryTDecI
  simp only [Holds,validDecCodeFull_semI,actual_marker_sem A P,clockedTerminalFull_semI,ordinaryRawSatFull_sem,push,Eval,ATG.TwoSorted.evalTerm]

#print axioms actual_marker_sem
#print axioms actual_named_PA_semantics
end ATG.PAResearch.L2533

-- EXACT SOURCE EXCEPT DECLARATIONS ALREADY CHECKED: research/atg/continuation/C2529_C2536/L2533/MarkerPA2533.lean
namespace ATG.PAResearch.L2533
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open PaperI.OrdinaryVerifier PaperI.ActualDecisionSyntax
open ATGPaperIIIV0Arith
variable (A : Arithmetic)
variable (P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "Q" => expanded_half A C
local notation "I" => expanded_induction A C
local notation "L" => expanded_length_laws A C
local notation "B" => expanded_beta A C
local notation "M" => actual_PA_words A P

theorem rem_one_two : (E).rem (oneA A) (twoA A)=oneA A := by
  symm
  apply (remainder_unique A C _ _ _ (succ_pos A C _)).mp
  exact ⟨⟨A.zero,by rw [(C).mul0,zero_add A C]⟩,lt_self_succ A C _⟩

theorem rem_zero_two : (E).rem A.zero (twoA A)=A.zero := by
  symm
  apply (remainder_unique A C _ _ _ (succ_pos A C _)).mp
  exact ⟨⟨A.zero,by rw [(C).mul0,(C).add0]⟩,succ_pos A C _⟩

theorem actual_last_bit (z i:A.α) (he:(M).length z=A.succ i) :
    (M).bit i z := by
  have hl:LengthRel E Q z (A.succ i):=(actualWordGraphs E H B I Q L).len_exact _ _ |>.mpr he.symm
  rcases hl with ⟨_,h⟩|⟨j,h,hj⟩
  · exact False.elim ((C).noZero _ h)
  · have e:=(C).inj _ _ h
    subst j
    exact ⟨oneA A,hj,rem_one_two A P⟩

theorem actual_marked_nonzero (z:A.α) : MarkedI M z ↔ z≠A.zero := by
  constructor
  · rintro ⟨i,he,_⟩ hz
    subst z
    rw [actual_suc] at he
    have h0:LengthRel E Q A.zero (A.succ i):=(actualWordGraphs E H B I Q L).len_exact _ _ |>.mpr he.symm
    rcases h0 with ⟨_,h⟩|⟨j,_,hj⟩
    · exact (C).noZero _ h
    · exact highest_internal_no_zero E H I Q L _ hj
  · intro hz
    obtain ⟨i,hi⟩:=highest_internal_exists E H B I Q L z hz
    have he: A.succ i=(M).length z :=
      (actualWordGraphs E H B I Q L).len_exact _ _ |>.mp (Or.inr ⟨i,rfl,hi⟩)
    refine ⟨i,(actual_suc A P i).symm ▸ he.symm,?_⟩
    exact ⟨oneA A,hi,rem_one_two A P⟩

theorem actual_named_PA_nonzero (ρ:A.Env) :
    Arithmetic.feval A ρ PA_TDec ↔
    ∃ a : A.α,∃ d : A.α,leP A (oneA A) d ∧ ValidDecCodeI M a ∧
      ∀ z : A.α,z≠A.zero →
        (ClockedTerminalI M true a z d ∧ OrdinarySatI M z)∨
        (ClockedTerminalI M false a z d ∧ ¬OrdinarySatI M z) := by
  rw [actual_named_PA_semantics A P]
  unfold OrdinaryTDecI
  simp only [actual_marked_nonzero A P]
  rfl

#print axioms actual_last_bit
#print axioms actual_marked_nonzero
#print axioms actual_named_PA_nonzero
end ATG.PAResearch.L2533

-- EXACT SOURCE EXCEPT DECLARATIONS ALREADY CHECKED: research/atg/continuation/C2529_C2536/L2533/NativeCollection2533.lean
namespace ATG.PAResearch.L2533
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open PaperI.OrdinaryVerifier PaperI.ActualDecisionSyntax PaperI.PrefixVerifier
open Arithmetic (feval beta)
variable (A:Arithmetic) (P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "E" => expanded A C
local notation "M" => actual_PA_words A P

theorem expanded_envT (ρ:A.Env) (s:TS) :
    Arithmetic.envT E ρ s=Arithmetic.envT A ρ s := by
  funext i; exact expanded_teval A P ρ (s i)

theorem actual_full_PA_model (p:FullFormula) (n s:TS) (ρ:A.Env) :
    feval A ρ (fullD n s p) ↔
    Holds M (Arithmetic.envT A ρ n) (Arithmetic.envT A ρ s) p := by
  have h:=fullD_model_actual_words E (expanded_base A C) (expanded_beta A C)
      (expanded_induction A C) (expanded_half A C) (expanded_length_laws A C) p n s ρ
  rw [expanded_envT A P ρ n,expanded_envT A P ρ s] at h
  exact (feval_expanded A C ρ (fullD n s p)).symm.trans h

-- Generic literal old-language family collection, preserving every formula.
theorem actual_native_collect (p:FullFormula) (n s:TS) (ρ:A.Env) (N:A.α)
    (total:∀i,ltP A i N→∃w,Holds M
      (Arithmetic.envT A (Arithmetic.push w (Arithmetic.push i ρ)) n)
      (Arithmetic.envT A (Arithmetic.push w (Arithmetic.push i ρ)) s) p) :
    ∃a b,∀i,ltP A i N→Holds M
      (Arithmetic.envT A (Arithmetic.push (beta E a b i) (Arithmetic.push i ρ)) n)
      (Arithmetic.envT A (Arithmetic.push (beta E a b i) (Arithmetic.push i ρ)) s) p := by
  obtain ⟨a,b,h⟩:=actual_PA_collect A P (fullD n s p) ρ N
    (fun i hi=>by
      obtain ⟨w,hw⟩:=total i hi
      exact ⟨w,(actual_full_PA_model A P p n s _).mpr hw⟩)
  exact ⟨a,b,fun i hi=>(actual_full_PA_model A P p n s _).mp (h i hi)⟩

-- A finite internal (possibly nonstandard) list of SAT assignments on all
-- satisfiable inputs below the given number bound; no assignment is demanded
-- for an internally UNSAT input. This uses exactly ordinaryRawVerifierFormula.
def assignmentP : FullFormula :=
  .implies (.someS (.bounded (subBound (fun _=>.zero) (fun i=>if i=0 then 1 else 0)
      ordinaryRawVerifierFormula)))
    (.bounded (subBound (fun _=>.zero) (fun i=>if i=0 then 0 else 1) ordinaryRawVerifierFormula))

theorem assignmentP_sem (n:NEnv M) (s:SEnv M) :
    Holds M n s assignmentP ↔
      (OrdinarySatI M (s 0) → Eval M (fun _=>(M).zero)
        (rawInputs M (s 0) (s 1)) ordinaryRawVerifierFormula) := by
  unfold assignmentP
  change (Holds M n s ordinaryRawSatFull→
     Eval M n s (subBound (fun _=>.zero) (fun i=>if i=0 then 0 else 1)
         ordinaryRawVerifierFormula))↔_
  rw [ordinaryRawSatFull_sem,eval_subBound]
  have hs : subSEnv M s (fun i=>if i=0 then 0 else 1)=rawInputs M (s 0) (s 1) := by
    funext i; by_cases h:i=0 <;> simp [subSEnv,rawInputs,Function.comp_def,h]
  rw [hs]
  rfl

theorem actual_PA_SAT_assignment_roster (N:A.α) :
    ∃a b,∀i,ltP A i N→OrdinarySatI M i →
      Eval M (fun _=>A.zero) (rawInputs M i (beta E a b i)) ordinaryRawVerifierFormula := by
  let ρ:A.Env := fun _=>A.zero
  let ns:TS := fun _=>.zero
  let ss:TS := fun j=>if j=0 then .var 1 else .var 0
  have htotal : ∀i,ltP A i N→∃w,Holds M
      (Arithmetic.envT A (Arithmetic.push w (Arithmetic.push i ρ)) ns)
      (Arithmetic.envT A (Arithmetic.push w (Arithmetic.push i ρ)) ss) assignmentP := by
    intro i _
    classical
    by_cases hi:OrdinarySatI M i
    · obtain ⟨w,hw⟩:=hi
      refine ⟨w,(assignmentP_sem A P _ _).mpr (fun _=>?_ )⟩
      exact hw
    · refine ⟨A.zero,(assignmentP_sem A P _ _).mpr (fun hs=>False.elim (hi hs))⟩
  obtain ⟨a,b,h⟩:=actual_native_collect A P assignmentP ns ss ρ N htotal
  exact ⟨a,b,fun i hi hs=>(assignmentP_sem A P _ _).mp (h i hi) hs⟩

#print axioms actual_full_PA_model
#print axioms actual_native_collect
#print axioms assignmentP_sem
#print axioms actual_PA_SAT_assignment_roster
end ATG.PAResearch.L2533

-- EXACT SOURCE EXCEPT DECLARATIONS ALREADY CHECKED: research/atg/continuation/C2529_C2536/L2533/ClockRoster2533.lean
namespace ATG.PAResearch.L2533
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open PaperI.OrdinaryVerifier PaperI.ActualDecisionSyntax PaperI.NativeFormula PaperI.PrefixAcquire
open Arithmetic (feval beta)
variable (A:Arithmetic) (P:ModelsPA A)
local notation "C0" => core_of_literal_PA A P
local notation "E" => expanded A C0
local notation "M" => actual_PA_words A P

-- Same native first-record and clock predicates, with the clock witness
-- exposed as the free string index 2 (rather than existentially quantified).
def clockWith (v:Bool) : FullFormula :=
  .someN (.someN (.someN (.someN (.someS (.and
    (.bounded (subBound (fun i=>if i=0 then .var 2 else if i=1 then .var 1 else if i=2 then .var 0 else .var 3)
      (fun i=>if i=0 then 2 else if i=1 then 0 else 1) (PaperI.TerminalFormula.firstRecord v)))
    (.bounded (subBound (fun i=>if i=0 then .add (.var 0) (C 2) else if i=1 then .var 3 else .var 4)
      (fun _=>3) clockFormula)))))))

def ExactClock (v:Bool) (a z d W:A.α) : Prop :=
  ∃t q b n:A.α,∃Z:A.α,
    Eval M (terminalNums M q b n t) (terminalStrings M a z Z) (PaperI.TerminalFormula.firstRecord v) ∧
    Eval M (clockNums M n t d) (fun _=>W) clockFormula

theorem clockWith_sem (v:Bool) (n:NEnv M) (s:SEnv M) :
    Holds M n s (clockWith v) ↔ ExactClock A P v (s 1) (s 0) (n 0) (s 2) := by
  unfold clockWith ExactClock
  simp only [Holds,eval_subBound]
  constructor <;> rintro ⟨t,q,b,m,Z,h,hclock⟩ <;> refine ⟨t,q,b,m,Z,?_,?_⟩
  all_goals
    have hn : subNEnv M (push m (push b (push q (push t n)))) (push Z s)
      (fun i=>if i=0 then .var 2 else if i=1 then .var 1 else if i=2 then .var 0 else .var 3)=terminalNums M q b m t := by
      funext i
      unfold terminalNums
      by_cases h0:i=0
      · simp [subNEnv,evalTerm,push,h0]
      · by_cases h1:i=1
        · simp [subNEnv,evalTerm,push,h0,h1]
        · by_cases h2:i=2 <;> simp [subNEnv,evalTerm,push,h0,h1,h2]
    have hs : subSEnv M (push Z s) (fun i=>if i=0 then 2 else if i=1 then 0 else 1)=terminalStrings M (s 1) (s 0) Z := by
      funext i;unfold terminalStrings
      by_cases h0:i=0
      · simp [subSEnv,Function.comp_def,push,h0]
      · by_cases h1:i=1 <;> simp [subSEnv,Function.comp_def,push,h0,h1]
    have hcn : subNEnv M (push m (push b (push q (push t n)))) (push Z s)
      (fun i=>if i=0 then .add (.var 0) (C 2) else if i=1 then .var 3 else .var 4)=clockNums M m t (n 0) := by
      funext i
      unfold clockNums
      by_cases h0:i=0
      · simp [subNEnv,evalTerm,push,h0,ATGPaperIIIModEntail.evalNatTerm_generic];rfl
      · by_cases h1:i=1 <;> simp [subNEnv,evalTerm,push,h0,h1]
    have hcs : subSEnv M (push Z s) (fun _=>3)=(fun _=>s 2) := by funext i;rfl
    first | simpa [hn,hs] using h | simpa [hcn,hcs] using hclock

def clockTruth : FullFormula :=
  .implies (.bounded markedFormula)
    (.or (.and (clockWith true) ordinaryRawSatFull)
        (.and (clockWith false) (.not ordinaryRawSatFull)))

theorem clockTruth_sem (n:NEnv M) (s:SEnv M) :
    Holds M n s clockTruth ↔ (s 0≠A.zero →
      (ExactClock A P true (s 1) (s 0) (n 0) (s 2) ∧ OrdinarySatI M (s 0))∨
      (ExactClock A P false (s 1) (s 0) (n 0) (s 2) ∧ ¬OrdinarySatI M (s 0))) := by
  unfold clockTruth
  simp only [Holds,actual_marker_sem A P,actual_marked_nonzero A P,clockWith_sem,
    ordinaryRawSatFull_sem]

-- Positive model of literal D therefore contains simultaneous exact native
-- clock witnesses for all nonzero inputs in every internal finite interval.
theorem actual_PA_TDec_clock_rosters (ρ:A.Env) (h:feval A ρ PA_TDec) :
    ∃a d:A.α,leP A (oneA A) d ∧ ValidDecCodeI M a ∧
      ∀N:A.α,∃ r s,∀z,ltP A z N→z≠A.zero →
        (ExactClock A P true a z d (beta E r s z) ∧ OrdinarySatI M z)∨
        (ExactClock A P false a z d (beta E r s z) ∧ ¬OrdinarySatI M z) := by
  obtain ⟨a,d,hd,ha,hD⟩:=(actual_named_PA_nonzero A P ρ).mp h
  refine ⟨a,d,hd,ha,?_⟩
  intro N
  let ρ' : A.Env := fun i=>if i=0 then a else d
  let ns : TS := fun _=>.var 3
  let ss : TS := fun i=>if i=0 then .var 1 else if i=1 then .var 2 else .var 0
  have htot : ∀i,ltP A i N→∃w,Holds M
      (Arithmetic.envT A (Arithmetic.push w (Arithmetic.push i ρ')) ns)
      (Arithmetic.envT A (Arithmetic.push w (Arithmetic.push i ρ')) ss) clockTruth := by
    intro i _
    by_cases hi:i=A.zero
    · refine ⟨A.zero,(clockTruth_sem A P _ _).mpr (fun hn=>False.elim (hn hi))⟩
    · rcases hD i hi with ⟨⟨t,q,b,n,Z,W,hrec,hclock⟩,hsat⟩|⟨⟨t,q,b,n,Z,W,hrec,hclock⟩,huns⟩
      · refine ⟨W,(clockTruth_sem A P _ _).mpr (fun _=>Or.inl ⟨⟨t,q,b,n,Z,hrec,hclock⟩,hsat⟩)⟩
      · refine ⟨W,(clockTruth_sem A P _ _).mpr (fun _=>Or.inr ⟨⟨t,q,b,n,Z,hrec,hclock⟩,huns⟩)⟩
  obtain ⟨r,s,h⟩:=actual_native_collect A P clockTruth ns ss ρ' N htot
  exact ⟨r,s,fun z hz hn=>(clockTruth_sem A P _ _).mp (h z hz) hn⟩

#print axioms clockWith_sem
#print axioms clockTruth_sem
#print axioms actual_PA_TDec_clock_rosters
end ATG.PAResearch.L2533

-- EXACT SOURCE EXCEPT DECLARATIONS ALREADY CHECKED: research/atg/continuation/C2537_C2544/L2541/ClockLocal2541.lean
namespace ATG.PAResearch.L2541
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533
open ATG.TwoSorted
open PaperI.NativeFormula
variable (A:Arithmetic) (P:ModelsPA A)
local notation "C0" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

noncomputable def clip (x τ:A.α) : A.α := by
  classical
  exact if leP A x τ then x else τ

include P in
theorem min_relation (x τ v:A.α) :
    ((leP A x τ ∧ v=x)∨(leP A τ x ∧ v=τ)) ↔ v=clip A x τ := by
  classical
  unfold clip
  by_cases h:leP A x τ
  · simp only [if_pos h]
    constructor
    · rintro (⟨_,rfl⟩|⟨h',rfl⟩)
      exacts [rfl,ATG.PAResearch.L2525.le_antisymm A C0 _ _ h' h]
    · exact fun hv=>Or.inl ⟨h,hv⟩
  · simp only [if_neg h]
    exact ⟨fun hv=>hv.resolve_left (fun hh=>h hh.1) |>.2,fun hv=>Or.inr ⟨(ATG.PAResearch.L2525.le_total A C0 _ _).resolve_left h,hv⟩⟩

-- Exact one-hot rows and transition meaning of actual paid syntax.
def ClockLocalExact (b τ d W:A.α) : Prop :=
  (M).length W=A.succ (A.mul (A.succ d) (A.succ τ)) ∧
  (M).bit (A.mul (A.succ d) (A.succ τ)) W ∧
  leP A (oneA A) τ ∧
  (M).bit (oneA A) W ∧
  (M).bit (A.add (A.mul d (A.succ τ)) τ) W ∧
  (∀ i,leP A i d→∃v,leP A v τ∧∀j,leP A j τ→
    ((M).bit (A.add (A.mul i (A.succ τ)) j) W ↔ j=v)) ∧
  (∀ i,ltP A i d→∀u,leP A u τ→∀v,leP A v τ→
    (M).bit (A.add (A.mul i (A.succ τ)) u) W →
    (M).bit (A.add (A.mul (A.succ i) (A.succ τ)) v) W →
    v=clip A (A.mul b u) τ)

def envClock (b τ d:A.α) : NEnv M := fun i=>if i=0 then b else if i=1 then τ else d

include P in
theorem lt_form (x y:A.α) : (leP A x y ∧ x≠y) ↔ ltP A x y := by
  constructor
  · rintro ⟨⟨z,hz⟩,hne⟩
    rcases zero_or_succ A C0 z with hz0|⟨w,hw⟩
    · rw [hz0,(C0).add0] at hz; exact False.elim (hne hz)
    · exact ⟨w,hw ▸ hz⟩
  · intro h
    exact ⟨lt_le A _ _ h,fun he=>by subst y; exact lt_not_le A C0 _ _ h (ATG.PAResearch.L2525.le_refl A C0 _)⟩

theorem clockFormula_actual_PA (b τ d W:A.α) :
    Eval M (envClock A P b τ d) (fun _=>W) clockFormula ↔ ClockLocalExact A P b τ d W := by
  have ha (x:A.α):A.add x (A.succ A.zero)=A.succ x:=add_one A C0 x
  simp [clockFormula,envClock,ClockLocalExact,Eval,evalTerm,push,all,existsN,rowAddr,free,len,eq,le,lt,bit,PaperI.NativeFormula.and,PaperI.NativeFormula.or,imp,iff,
    add,mul,zero,one,succ,actual_PA_words,wordModel,expanded,ha,(C0).mul0,zero_mul A C0,(C0).add0,zero_add A C0,
    ATG.PAResearch.L2541.min_relation A P,lt_form A P,and_imp,oneA]
  intro _ _ _ _ _
  constructor
  · rintro ⟨hrows,hs⟩
    refine ⟨?_,?_⟩
    · intro i hi
      obtain ⟨v,hv,hj⟩:=hrows i hi
      exact ⟨v,hv,fun j hj' => ⟨(hj j hj').1,(hj j hj').2⟩⟩
    · intro i hi
      exact hs i (lt_le A _ _ hi) hi
  · rintro ⟨hrows,hs⟩
    refine ⟨?_,?_⟩
    · intro i hi
      obtain ⟨v,hv,hj⟩:=hrows i hi
      exact ⟨v,hv,fun j hj' => ⟨(hj j hj').mp,(hj j hj').mpr⟩⟩
    · intro i _ hi
      exact hs i hi

#print axioms clockFormula_actual_PA
end ATG.PAResearch.L2541

-- EXACT SOURCE EXCEPT DECLARATIONS ALREADY CHECKED: research/atg/continuation/C2537_C2544/L2541/ClockExtract2541.lean
namespace ATG.PAResearch.L2541
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open Arithmetic (feval beta)
variable (A:Arithmetic) (P:ModelsPA A)
local notation "C0" => core_of_literal_PA A P
local notation "E" => expanded A C0
local notation "M" => actual_PA_words A P
local notation "H" => expanded_base A C0
local notation "Q" => expanded_half A C0

-- Literal pure arithmetic selection of a native paid clock row.
def rowD : DFormula :=
  dand (dle (.var 0) (.var 2))
    (bitD (.var 3) (.add (.mul (.var 1) (.succ (.var 2))) (.var 0)))

def rowEnv (τ W:A.α) : A.Env := fun i=>if i=0 then τ else W

theorem rowD_actual (i v τ W:A.α) :
    feval A (Arithmetic.push v (Arithmetic.push i (rowEnv A τ W))) rowD ↔
    leP A v τ ∧ (M).bit (A.add (A.mul i (A.succ τ)) v) W := by
  rw [←feval_expanded A C0]
  unfold rowD
  rw [Arithmetic.dand_eval,Arithmetic.dle_eval E H,bitD_internal E H Q]
  rfl

def CapSeq (b τ d a c:A.α) : Prop :=
  beta E a c A.zero=oneA A ∧ beta E a c d=τ ∧
  (∀i,leP A i d→leP A (beta E a c i) τ) ∧
  (∀i,ltP A i d→ beta E a c (A.succ i)=clip A (A.mul b (beta E a c i)) τ)

-- Direct extraction of canonical arithmetic β-clock from the original paid
-- historical bit rectangle, valid in every actual PA model.
theorem extract_cap (b τ d W:A.α) (h:ClockLocalExact A P b τ d W) :
    ∃a c,CapSeq A P b τ d a c := by
  obtain ⟨_,_,hτ,hzero,hlast,hrows,hstep⟩:=h
  have htotal : ∀i,ltP A i (A.succ d)→∃v,feval A
      (Arithmetic.push v (Arithmetic.push i (rowEnv A τ W))) rowD := by
    intro i hi
    have hle:leP A i d := by
      rcases (lt_succ_cases A C0 _ _).mp hi with h|h
      · exact lt_le A _ _ h
      · rw [h]; exact ATG.PAResearch.L2525.le_refl A C0 _
    obtain ⟨v,hv,hbit⟩:=hrows i hle
    exact ⟨v,(rowD_actual A P i v τ W).mpr ⟨hv,(hbit v hv).mpr rfl⟩⟩
  obtain ⟨a,c,hcollect⟩:=actual_PA_collect A P rowD (rowEnv A τ W) (A.succ d) htotal
  have hval : ∀i,leP A i d→ leP A (beta E a c i) τ ∧
      (M).bit (A.add (A.mul i (A.succ τ)) (beta E a c i)) W := by
    intro i hi
    have hlt:ltP A i (A.succ d) := (lt_succ_cases A C0 _ _).mpr
      (by rcases (trichotomy A C0 i d) with hl|he|hg
          · exact Or.inl hl
          · exact Or.inr he
          · exact False.elim (lt_not_le A C0 _ _ hg hi))
    exact (rowD_actual A P _ _ _ _).mp (hcollect _ hlt)
  have hrowEq : ∀i v,leP A i d→leP A v τ→
    (M).bit (A.add (A.mul i (A.succ τ)) v) W→ v=beta E a c i := by
    intro i v hi hv hb
    obtain ⟨r,hr,hbits⟩:=hrows i hi
    have hv1: v=r := (hbits v hv).mp hb
    have hv2: beta E a c i=r := (hbits _ (hval i hi).1).mp (hval i hi).2
    exact hv1.trans hv2.symm
  refine ⟨a,c,?_,?_,fun i hi=>(hval i hi).1,?_⟩
  · symm
    apply hrowEq A.zero (oneA A) (zero_le A C0 _) hτ
    rw [zero_mul A C0,zero_add A C0]
    exact hzero
  · symm
    exact hrowEq d τ (ATG.PAResearch.L2525.le_refl A C0 _) (ATG.PAResearch.L2525.le_refl A C0 _) hlast
  · intro i hi
    exact hstep i hi _ (hval i (lt_le A _ _ hi)).1 _
      (hval _ ((succ_le_lt A C0 _ _).mpr hi)).1
      (hval i (lt_le A _ _ hi)).2 (hval _ ((succ_le_lt A C0 _ _).mpr hi)).2

theorem paid_clock_extract (b τ d W:A.α)
    (h:Eval M (envClock A P b τ d) (fun _=>W) PaperI.NativeFormula.clockFormula) :
    ∃ a c,CapSeq A P b τ d a c :=
  extract_cap A P b τ d W ((clockFormula_actual_PA A P b τ d W).mp h)

#print axioms rowD_actual
#print axioms extract_cap
#print axioms paid_clock_extract
end ATG.PAResearch.L2541

-- EXACT SOURCE EXCEPT DECLARATIONS ALREADY CHECKED: research/atg/continuation/C2537_C2544/L2541/ClipPower2541.lean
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

-- EXACT SOURCE EXCEPT DECLARATIONS ALREADY CHECKED: research/atg/continuation/C2537_C2544/L2541/NamedPower2541.lean
namespace ATG.PAResearch.L2541
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open PaperI.OrdinaryVerifier PaperI.ActualDecisionSyntax
open Arithmetic (feval)
variable (A:Arithmetic) (P:ModelsPA A)
local notation "C0" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

theorem actual_clock_power_bound (b τ d W:A.α) (hb:leP A (oneA A) b)
    (h:Eval M (envClock A P b τ d) (fun _=>W) PaperI.NativeFormula.clockFormula) :
    ∃ y,PowGraph A P b d y ∧ leP A τ y := by
  have hl:ClockLocalExact A P b τ d W:=(clockFormula_actual_PA A P b τ d W).mp h
  obtain ⟨a,c,hcap⟩:=extract_cap A P b τ d W hl
  exact cap_implies_pow_bound A P b τ d a c hb hl.2.2.1 hcap

-- Original native firstRecord, but with the paid bit rectangle erased
-- in favour of the true internal variable-degree power graph.
def PowerTerminal (v:Bool) (a z d:A.α) : Prop :=
  ∃t q b n:A.α,∃Z:A.α,
    Eval M (terminalNums M q b n t) (terminalStrings M a z Z) (PaperI.TerminalFormula.firstRecord v) ∧
    ∃y,PowGraph A P (A.add n (twoA A)) d y ∧ leP A t y

theorem actual_terminal_power (v:Bool) (a z d:A.α)
    (h:ClockedTerminalI M v a z d) : PowerTerminal A P v a z d := by
  obtain ⟨t,q,b,n,Z,W,hrec,hclock⟩:=h
  refine ⟨t,q,b,n,Z,hrec,?_⟩
  have htwo:ATGPaperIIIV0Arith.nv M 2=twoA A:=by
    change A.add (A.add A.zero (oneA A)) (oneA A)=twoA A
    rw [zero_add A C0,add_one A C0]; rfl
  have he : clockNums M n t d=envClock A P (A.add n (twoA A)) t d := by
    funext i
    unfold clockNums envClock
    by_cases hi:i=0 <;> simp [hi,htwo]
    rfl
  rw [he] at hclock
  have hbase:leP A (oneA A) (A.add n (twoA A)) := by
    exact le_trans A C0 _ _ _ (lt_le A _ _ (lt_self_succ A C0 _)) (add_ge_right A C0 _ _)
  exact actual_clock_power_bound A P _ _ _ _ hbase hclock

theorem actual_named_PA_exponent (ρ:A.Env) (h:feval A ρ PA_TDec) :
    ∃a d:A.α,leP A (oneA A) d ∧ ValidDecCodeI M a ∧
      ∀z:A.α,z≠A.zero→
      (PowerTerminal A P true a z d ∧ OrdinarySatI M z)∨
      (PowerTerminal A P false a z d ∧ ¬OrdinarySatI M z) := by
  obtain ⟨a,d,hd,ha,hD⟩:=(actual_named_PA_nonzero A P ρ).mp h
  refine ⟨a,d,hd,ha,?_⟩
  intro z hz
  rcases hD z hz with ⟨h,hs⟩|⟨h,hs⟩
  · exact Or.inl ⟨actual_terminal_power A P _ _ _ _ h,hs⟩
  · exact Or.inr ⟨actual_terminal_power A P _ _ _ _ h,hs⟩

#print axioms actual_clock_power_bound
#print axioms actual_terminal_power
#print axioms actual_named_PA_exponent
end ATG.PAResearch.L2541

-- EXACT SOURCE EXCEPT DECLARATIONS ALREADY CHECKED: research/atg/continuation/C2537_C2544/L2541/CapExists2541.lean
namespace ATG.PAResearch.L2541
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533
open Arithmetic (feval beta push)
variable (A:Arithmetic) (P:ModelsPA A)
local notation "C0" => core_of_literal_PA A P
local notation "E" => expanded A C0
local notation "H" => expanded_base A C0

def capRowD : DFormula :=
  .ex (dand (dbeta (.var 3) (.var 4) (.var 2) (.var 0))
    (dor (dand (dle (.var 0) (.var 5)) (.eq (.var 1) (.var 0)))
         (dand (dle (.var 5) (.var 0)) (.eq (.var 1) (.var 5)))))

def capRowEnv (r s τ:A.α) : A.Env
  | 0=>r
  | 1=>s
  | _=>τ

theorem capRowD_eval (i v r s τ:A.α) :
    feval A (push v (push i (capRowEnv A r s τ))) capRowD ↔
      v=clip A (beta E r s i) τ := by
  rw [←feval_expanded A C0]
  unfold capRowD
  change (∃x,feval E (push x (push v (push i (capRowEnv A r s τ)))) (dand _ _))↔_
  constructor
  · rintro ⟨x,h⟩
    rw [Arithmetic.dand_eval,Arithmetic.dbeta_eval E H,Arithmetic.dor_eval,Arithmetic.dand_eval,
      Arithmetic.dand_eval,Arithmetic.dle_eval E H,Arithmetic.dle_eval E H] at h
    have hx:x=beta E r s i:=h.1
    have hm:(leP A x τ∧v=x)∨(leP A τ x∧v=τ):=h.2
    rw [←hx]
    exact (min_relation A P _ _ _).mp hm
  · intro h
    refine ⟨beta E r s i,?_⟩
    rw [Arithmetic.dand_eval,Arithmetic.dbeta_eval E H,Arithmetic.dor_eval,Arithmetic.dand_eval,
      Arithmetic.dand_eval,Arithmetic.dle_eval E H,Arithmetic.dle_eval E H]
    exact ⟨rfl,(min_relation A P _ _ _).mpr h⟩

include P in
theorem clip_bounded (x τ:A.α) : leP A (clip A x τ) τ := by
  by_cases h:leP A x τ
  · rw [clip_of_le A _ _ h]; exact h
  · rw [clip_of_ge A P _ _ ((ATG.PAResearch.L2525.le_total A C0 _ _).resolve_left h)]
    exact ATG.PAResearch.L2525.le_refl A C0 _

theorem pow_bound_implies_cap (b τ d y:A.α)
    (hb:leP A (oneA A) b) (hτ:leP A (oneA A) τ)
    (hpow:PowGraph A P b d y) (hy:leP A τ y) :
    ∃a c,CapSeq A P b τ d a c := by
  obtain ⟨r,s,hp,hpy⟩:=hpow
  have htot : ∀i,ltP A i (A.succ d)→∃v,feval A
      (push v (push i (capRowEnv A r s τ))) capRowD :=
    fun i _=>⟨clip A (beta E r s i) τ,(capRowD_eval A P _ _ _ _ _).mpr rfl⟩
  obtain ⟨a,c,hcoll⟩:=actual_PA_collect A P capRowD (capRowEnv A r s τ) (A.succ d) htot
  have hc : ∀i,leP A i d→beta E a c i=clip A (beta E r s i) τ := by
    intro i hi
    have hi':ltP A i (A.succ d):=(lt_succ_cases A C0 _ _).mpr
      (by rcases (trichotomy A C0 i d) with h|h|h
          · exact Or.inl h
          · exact Or.inr h
          · exact False.elim (lt_not_le A C0 _ _ h hi))
    exact (capRowD_eval A P _ _ _ _ _).mp (hcoll _ hi')
  refine ⟨a,c,?_,?_,?_,?_⟩
  · rw [hc _ (zero_le A C0 _),hp.1,clip_of_le A _ _ hτ]
  · rw [hc _ (ATG.PAResearch.L2525.le_refl A C0 _),hpy,clip_of_ge A P _ _ hy]
  · intro i hi
    rw [hc i hi]
    exact clip_bounded A P _ _
  · intro i hi
    rw [hc _ ((succ_le_lt A C0 _ _).mpr hi),hc i (lt_le A _ _ hi),hp.2 _ hi,
      clip_mul A P _ _ _ hb]

theorem cap_iff_pow_bound (b τ d:A.α) (hb:leP A (oneA A) b) (hτ:leP A (oneA A) τ) :
    (∃a c,CapSeq A P b τ d a c) ↔ ∃y,PowGraph A P b d y ∧ leP A τ y :=
  ⟨fun ⟨a,c,h⟩=>cap_implies_pow_bound A P b τ d a c hb hτ h,
   fun ⟨y,h,hy⟩=>pow_bound_implies_cap A P b τ d y hb hτ h hy⟩

#print axioms capRowD_eval
#print axioms pow_bound_implies_cap
#print axioms cap_iff_pow_bound
end ATG.PAResearch.L2541

-- EXACT SOURCE EXCEPT DECLARATIONS ALREADY CHECKED: research/atg/continuation/C2545_C2552/L2549/HalfShift2549.lean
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

-- EXACT SOURCE EXCEPT DECLARATIONS ALREADY CHECKED: research/atg/continuation/C2545_C2552/L2549/AppendBit2549.lean
namespace ATG.PAResearch.L2549
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541
open Arithmetic (feval beta push)
variable (A:Arithmetic) (P:ModelsPA A)
local notation "C0" => core_of_literal_PA A P
local notation "E" => expanded A C0
local notation "H" => expanded_base A C0
local notation "Q" => expanded_half A C0
local notation "M" => actual_PA_words A P

def prependBit (x r:A.α) : A.α := A.add (A.mul (twoA A) x) r

include P in
theorem prepend_graph (x r:A.α) (hr:r=A.zero∨r=oneA A) :
    DivRel A (prependBit A x r) (twoA A) x r := by
  refine ⟨rfl,?_⟩
  rcases hr with rfl|rfl
  · exact succ_pos A C0 _
  · exact lt_self_succ A C0 _

theorem prepend_half (x r:A.α) (hr:r=A.zero∨r=oneA A) :
    (Q).half (prependBit A x r)=x :=
  (div_unique A C0 _ _ _ _ _ _
    (intended_div_graph A C0 _ _ (succ_pos A C0 _)) (prepend_graph A P x r hr)).1

theorem prepend_rem (x r:A.α) (hr:r=A.zero∨r=oneA A) :
    (E).rem (prependBit A x r) (twoA A)=r :=
  (div_unique A C0 _ _ _ _ _ _
    (intended_div_graph A C0 _ _ (succ_pos A C0 _)) (prepend_graph A P x r hr)).2

theorem prepend_bit_zero (x r:A.α) (hr:r=A.zero∨r=oneA A) :
    (M).bit A.zero (prependBit A x r) ↔ r=oneA A := by
  change BitRel E Q (prependBit A x r) A.zero↔_
  unfold BitRel
  constructor
  · rintro ⟨y,hy,hrem⟩
    rw [(div_at_zero A P _ _).mp hy] at hrem
    change (E).rem (prependBit A x r) (twoA A)=oneA A at hrem
    rw [prepend_rem A P x r hr] at hrem
    exact hrem
  · intro he
    exact ⟨prependBit A x r,(div_at_zero A P _ _).mpr rfl,(prepend_rem A P x r hr).trans he⟩

theorem prepend_bit_succ (x r i:A.α) (hr:r=A.zero∨r=oneA A) :
    (M).bit (A.succ i) (prependBit A x r) ↔ (M).bit i x := by
  change BitRel E Q (prependBit A x r) (A.succ i) ↔ BitRel E Q x i
  unfold BitRel
  simp only [half_shift A P,prepend_half A P x r hr]

theorem prepend_highest (x r k:A.α) (hr:r=A.zero∨r=oneA A)
    (hk:divRel E Q x k (oneA A)) :
    divRel E Q (prependBit A x r) (A.succ k) (oneA A) := by
  rw [half_shift A P,prepend_half A P _ _ hr]
  exact hk

#print axioms prepend_half
#print axioms prepend_bit_zero
#print axioms prepend_bit_succ
#print axioms prepend_highest
end ATG.PAResearch.L2549

-- EXACT SOURCE EXCEPT DECLARATIONS ALREADY CHECKED: research/atg/continuation/C2545_C2552/L2549/Comprehension2549.lean
namespace ATG.PAResearch.L2549
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541
open Arithmetic (feval beta push)
variable (A:Arithmetic) (P:ModelsPA A)
local notation "C0" => core_of_literal_PA A P
local notation "E" => expanded A C0
local notation "H" => expanded_base A C0
local notation "Q" => expanded_half A C0
local notation "I" => expanded_induction A C0
local notation "M" => actual_PA_words A P

-- Build marked word from high index down, starting at one (marker).
-- Free k,N,parameters; after z,start,j binders, j0,start1,z2,k3,N4.
def indexMap : TS
  | 0=>.add (.var 1) (.var 0)
  | n+1=>.var (n+5)

def iffD (p q:DFormula) : DFormula := dand (.imp p q) (.imp q p)

def prefixD (f:DFormula) : DFormula :=
  .imp (dle (.var 0) (.var 1))
    (.ex (.ex
      (dand (dand (.eq (.add (.var 0) (.var 2)) (.var 3))
                   (divAt (.var 1) (.var 2) (.succ .zero)))
          (dallBelow (.var 2)
            (iffD (bitD (.var 2) (.var 0)) (substF indexMap f))))))

theorem prefixD_eval (f:DFormula) (k N:A.α) (ρ:A.Env) :
    feval E (push k (push N ρ)) (prefixD f) ↔
      (leP A k N→∃z s, A.add s k=N ∧ divRel E Q z k (oneA A) ∧
        ∀j,ltP A j k→ ((M).bit j z ↔ feval E (push (A.add s j) ρ) f)) := by
  unfold prefixD
  change (feval E _ (dle (.var 0) (.var 1))→∃z s,
    feval E (push s (push z (push k (push N ρ)))) (dand _ _))↔_
  rw [Arithmetic.dle_eval E H]
  have h (z s:A.α) :
      feval E (push s (push z (push k (push N ρ))))
        (dand (dand (.eq (.add (.var 0) (.var 2)) (.var 3))
                   (divAt (.var 1) (.var 2) (.succ .zero)))
          (dallBelow (.var 2)
            (iffD (bitD (.var 2) (.var 0)) (substF indexMap f)))) ↔
      A.add s k=N ∧ divRel E Q z k (oneA A) ∧
      ∀j,ltP A j k→((M).bit j z↔feval E (push (A.add s j) ρ) f) := by
    rw [Arithmetic.dand_eval,Arithmetic.dand_eval,divAt_eval A P,Arithmetic.dallBelow_eval E H]
    have h' (j:A.α) :
        feval E (push j (push s (push z (push k (push N ρ)))))
          (iffD (bitD (.var 2) (.var 0)) (substF indexMap f)) ↔
        ((M).bit j z ↔ feval E (push (A.add s j) ρ) f) := by
      unfold iffD
      rw [Arithmetic.dand_eval]
      change ((feval E _ (bitD _ _)→feval E _ (substF _ _))∧
              (feval E _ (substF _ _)→feval E _ (bitD _ _)))↔_
      rw [bitD_internal E H Q,Arithmetic.substF_eval]
      have he : Arithmetic.envT E (push j (push s (push z (push k (push N ρ))))) indexMap =
        push (A.add s j) ρ := by
        funext i; cases i <;> rfl
      rw [he]
      exact ⟨fun h=>⟨h.1,h.2⟩,fun h=>⟨h.mp,h.mpr⟩⟩
    simp only [h',and_assoc]
    rfl
  simp only [h]
  rfl

theorem actual_marked_comprehension (f:DFormula) (N:A.α) (ρ:A.Env) :
    ∃z:A.α, (M).length z=A.succ N ∧
      (∀j,ltP A j N→((M).bit j z↔feval E (push j ρ) f)) ∧
      (M).bit N z := by
  classical
  have h0:feval E (push A.zero (push N ρ)) (prefixD f) := by
    apply (prefixD_eval A P f _ _ _).mpr
    intro _
    exact ⟨oneA A,N,(C0).add0 _, (div_at_zero A P _ _).mpr rfl,
      fun j hj=>False.elim (not_lt_zero A C0 _ hj)⟩
  have step (k:A.α) (hk:feval E (push k (push N ρ)) (prefixD f)) :
      feval E (push (A.succ k) (push N ρ)) (prefixD f) := by
    apply (prefixD_eval A P f _ _ _).mpr
    intro hkn
    have hkl:ltP A k N := (succ_le_lt A C0 _ _).mp hkn
    obtain ⟨z,s,hs,hz,hbits⟩:=(prefixD_eval A P f k N ρ).mp hk (lt_le A _ _ hkl)
    have hsn:s≠A.zero := by
      intro he
      rw [he,zero_add A C0] at hs
      exact lt_not_le A C0 _ _ hkl (hs ▸ ATG.PAResearch.L2525.le_refl A C0 k)
    obtain ⟨s',he⟩:=(zero_or_succ A C0 s).resolve_left hsn
    let r:=if feval E (push s' ρ) f then oneA A else A.zero
    have hr:r=A.zero∨r=oneA A := by by_cases hf:feval E (push s' ρ) f <;> simp [r,hf]
    refine ⟨prependBit A z r,s',?_,prepend_highest A P _ _ _ hr hz,?_⟩
    · rw [he,succ_add A C0] at hs
      rw [(C0).addS]
      exact hs
    · intro j hj
      rcases zero_or_succ A C0 j with rfl|⟨u,rfl⟩
      · rw [prepend_bit_zero A P _ _ hr,(C0).add0]
        by_cases hf:feval E (push s' ρ) f
        · simp [r,hf]
        · simp [r,hf]; exact Ne.symm ((C0).noZero A.zero)
      · have hu:ltP A u k := by
          obtain ⟨w,hw⟩:=hj
          rw [succ_add A C0] at hw
          exact ⟨w,(C0).inj _ _ hw⟩
        rw [prepend_bit_succ A P _ _ _ hr,hbits u hu,he,succ_add A C0,(C0).addS]
  obtain ⟨z,s,hs,hz,hbits⟩:=(prefixD_eval A P f N N ρ).mp
    (I (prefixD f) (push N ρ) h0 step N) (ATG.PAResearch.L2525.le_refl A C0 _)
  have hzero:s=A.zero := by
    rw [add_comm A C0] at hs
    exact add_cancel_left A C0 _ _ N (hs.trans ((C0).add0 N).symm)
  have hlen:A.succ N=(M).length z:=
    (actualWordGraphs E H (expanded_beta A C0) I Q (expanded_length_laws A C0)).len_exact _ _ |>.mp
      (Or.inr ⟨N,rfl,hz⟩)
  refine ⟨z,hlen.symm,?_,actual_last_bit A P z N hlen.symm⟩
  intro j hj
  have hh:=hbits j hj
  rwa [hzero,zero_add A C0] at hh

#print axioms prefixD_eval
#print axioms actual_marked_comprehension
end ATG.PAResearch.L2549

-- EXACT SOURCE EXCEPT DECLARATIONS ALREADY CHECKED: research/atg/continuation/C2545_C2552/L2549/ClockPack2549.lean
namespace ATG.PAResearch.L2549
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541
open Arithmetic (feval beta push)
open ATG.TwoSorted
variable (A:Arithmetic) (P:ModelsPA A)
local notation "C0" => core_of_literal_PA A P
local notation "E" => expanded A C0
local notation "H" => expanded_base A C0
local notation "M" => actual_PA_words A P

def addr (τ i j:A.α) : A.α := A.add (A.mul i (A.succ τ)) j
def area (τ d:A.α) : A.α := A.mul (A.succ d) (A.succ τ)

-- Literal old clock cell predicate derived from an independent numerical
-- history: row=i, column=v=beta(a,c,i), both bounded.
def cellD : DFormula :=
  .ex (.ex (dand (dand (dle (.var 1) (.var 3)) (dle (.var 0) (.var 4)))
    (dand (dbeta (.var 5) (.var 6) (.var 1) (.var 0))
       (.eq (.var 2) (.add (.mul (.var 1) (.succ (.var 4))) (.var 0))))))

def cellEnv (d τ a c:A.α) : A.Env
  | 0=>d
  | 1=>τ
  | 2=>a
  | _=>c

theorem cellD_eval (p d τ a c:A.α) :
    feval E (Arithmetic.push p (cellEnv A d τ a c)) cellD ↔
      ∃i v,leP A i d ∧ leP A v τ ∧ v=beta E a c i ∧ p=addr A τ i v := by
  unfold cellD
  change (∃ i v,feval E (Arithmetic.push v (Arithmetic.push i (Arithmetic.push p (cellEnv A d τ a c)))) (dand _ _))↔_
  simp only [Arithmetic.dand_eval,Arithmetic.dle_eval E H,Arithmetic.dbeta_eval E H,and_assoc]
  rfl

include P in
theorem addr_bounded (τ d i j:A.α) (hi:leP A i d) (hj:leP A j τ) :
    ltP A (addr A τ i j) (area A τ d) := by
  unfold addr area
  have hj':ltP A j (A.succ τ):=(lt_succ_le A C0 _ _).mpr hj
  have h:=add_lt_mono_left A C0 _ _ (A.mul i (A.succ τ)) hj'
  rw [←succ_mul A C0] at h
  have hsucc:leP A (A.succ i) (A.succ d):=(succ_le_lt A C0 _ _).mpr ((lt_succ_le A C0 _ _).mpr hi)
  have hm:=mul_mono_left A C0 _ _ (A.succ τ) hsucc
  rw [mul_comm A C0 (A.succ τ) (A.succ i),mul_comm A C0 (A.succ τ) (A.succ d)] at hm
  exact lt_le_trans A C0 _ _ _ h hm

include P in
theorem addr_unique (τ i j r v:A.α) (hj:leP A j τ) (hv:leP A v τ)
    (he:addr A τ i j=addr A τ r v) : i=r∧j=v := by
  have h1:DivRel A (addr A τ i j) (A.succ τ) i j := by
    refine ⟨?_,(lt_succ_le A C0 _ _).mpr hj⟩
    unfold addr
    rw [mul_comm A C0 i (A.succ τ)]
  have h2:DivRel A (addr A τ i j) (A.succ τ) r v := by
    refine ⟨?_,(lt_succ_le A C0 _ _).mpr hv⟩
    rw [he]
    unfold addr
    rw [mul_comm A C0 r (A.succ τ)]
  exact div_unique A C0 _ _ _ _ _ _ h1 h2

theorem pack_cap (b τ d a c:A.α) (hτ:leP A (oneA A) τ)
    (hc:CapSeq A P b τ d a c) : ∃W,ClockLocalExact A P b τ d W := by
  obtain ⟨W,hl,hbits,hm⟩:=actual_marked_comprehension A P cellD (area A τ d) (cellEnv A d τ a c)
  have cell (i j:A.α) (hi:leP A i d) (hj:leP A j τ) :
      (M).bit (addr A τ i j) W ↔ j=beta E a c i := by
    rw [hbits _ (addr_bounded A P _ _ _ _ hi hj),cellD_eval A P]
    constructor
    · rintro ⟨r,v,hr,hv,he,haddr⟩
      obtain ⟨hir,hjv⟩:=addr_unique A P _ _ _ _ _ hj hv haddr
      subst r; subst v
      exact he
    · intro he
      exact ⟨i,j,hi,hj,he,rfl⟩
  refine ⟨W,hl,hm,hτ,?_,?_,?_,?_⟩
  · have h:= (cell A.zero (oneA A) (zero_le A C0 _) hτ).mpr hc.1.symm
    unfold addr at h
    rw [zero_mul A C0,zero_add A C0] at h
    exact h
  · exact (cell d τ (ATG.PAResearch.L2525.le_refl A C0 _) (ATG.PAResearch.L2525.le_refl A C0 _)).mpr hc.2.1.symm
  · intro i hi
    exact ⟨beta E a c i,hc.2.2.1 _ hi,fun j hj=>cell i j hi hj⟩
  · intro i hi u hu v hv h1 h2
    have hu':u=beta E a c i:=(cell i u (lt_le A _ _ hi) hu).mp h1
    have hv':v=beta E a c (A.succ i):=(cell _ v ((succ_le_lt A C0 _ _).mpr hi) hv).mp h2
    rw [hv',hu']
    exact hc.2.2.2 _ hi

theorem paid_clock_iff_power (b τ d:A.α) (hb:leP A (oneA A) b) :
    (∃W,Eval M (envClock A P b τ d) (fun _=>W) PaperI.NativeFormula.clockFormula) ↔
      leP A (oneA A) τ ∧ ∃y,PowGraph A P b d y ∧ leP A τ y := by
  constructor
  · rintro ⟨W,hW⟩
    have h:ClockLocalExact A P b τ d W:=(clockFormula_actual_PA A P _ _ _ _).mp hW
    obtain ⟨a,c,hc⟩:=extract_cap A P _ _ _ _ h
    exact ⟨h.2.2.1,cap_implies_pow_bound A P _ _ _ _ _ hb h.2.2.1 hc⟩
  · rintro ⟨hτ,y,h,hbound⟩
    obtain ⟨a,c,hc⟩:=pow_bound_implies_cap A P _ _ _ _ hb hτ h hbound
    obtain ⟨W,hW⟩:=pack_cap A P _ _ _ _ _ hτ hc
    exact ⟨W,(clockFormula_actual_PA A P _ _ _ _).mpr hW⟩

#print axioms cellD_eval
#print axioms addr_unique
#print axioms pack_cap
#print axioms paid_clock_iff_power
end ATG.PAResearch.L2549

-- EXACT SOURCE EXCEPT DECLARATIONS ALREADY CHECKED: research/atg/continuation/C2545_C2552/L2549/NamedEquiv2549.lean
namespace ATG.PAResearch.L2549
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541
open ATG.TwoSorted
open PaperI.OrdinaryVerifier PaperI.ActualDecisionSyntax PaperI.NativeFormula PaperI.RankFormula
open Arithmetic (feval)
variable (A:Arithmetic) (P:ModelsPA A)
local notation "C0" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

-- Original firstRecord contains literal 0<t, so no additional clock
-- lower-bound premise is needed when re-packing.
theorem actual_record_pos (v:Bool) (a z t q b n Z:A.α)
    (h:Eval M (terminalNums M q b n t) (terminalStrings M a z Z)
      (PaperI.TerminalFormula.firstRecord v)) : leP A (oneA A) t := by
  have hp:leP A A.zero t∧A.zero≠t:=h.2.1.1
  exact (succ_le_lt A C0 _ _).mpr ((lt_form A P _ _).mp hp)

theorem actual_power_terminal (v:Bool) (a z d:A.α)
    (h:PowerTerminal A P v a z d) : ClockedTerminalI M v a z d := by
  obtain ⟨t,q,b,n,Z,hrec,y,hpow,hbound⟩:=h
  have htwo:ATGPaperIIIV0Arith.nv M 2=twoA A:=by
    change A.add (A.add A.zero (oneA A)) (oneA A)=twoA A
    rw [zero_add A C0,add_one A C0]; rfl
  have he : clockNums M n t d=envClock A P (A.add n (twoA A)) t d := by
    funext i
    unfold clockNums envClock
    by_cases hi:i=0 <;> simp [hi,htwo]
    rfl
  have hbase:leP A (oneA A) (A.add n (twoA A)) := by
    exact le_trans A C0 _ _ _ (lt_le A _ _ (lt_self_succ A C0 _)) (add_ge_right A C0 _ _)
  obtain ⟨W,hW⟩:=(paid_clock_iff_power A P _ _ _ hbase).mpr
    ⟨actual_record_pos A P v a z t q b n Z hrec,y,hpow,hbound⟩
  rw [←he] at hW
  exact ⟨t,q,b,n,Z,W,hrec,hW⟩

theorem actual_terminal_iff_power (v:Bool) (a z d:A.α) :
    ClockedTerminalI M v a z d ↔ PowerTerminal A P v a z d :=
  ⟨actual_terminal_power A P v a z d,actual_power_terminal A P v a z d⟩

-- Exact same original historical input/code/terminal/SAT semantics, with
-- independently encoded primitive-recursive polynomial time bound.
theorem actual_named_PA_exponent_iff (ρ:A.Env) :
    feval A ρ PA_TDec ↔
    ∃a d:A.α,leP A (oneA A) d ∧ ValidDecCodeI M a ∧
      ∀z:A.α,z≠A.zero→
      (PowerTerminal A P true a z d ∧ OrdinarySatI M z)∨
      (PowerTerminal A P false a z d ∧ ¬OrdinarySatI M z) := by
  constructor
  · exact actual_named_PA_exponent A P ρ
  · rintro ⟨a,d,hd,ha,hD⟩
    apply (actual_named_PA_nonzero A P ρ).mpr
    refine ⟨a,d,hd,ha,?_⟩
    intro z hz
    rcases hD z hz with ⟨h,hs⟩|⟨h,hs⟩
    · exact Or.inl ⟨actual_power_terminal A P _ _ _ _ h,hs⟩
    · exact Or.inr ⟨actual_power_terminal A P _ _ _ _ h,hs⟩

#print axioms actual_record_pos
#print axioms actual_power_terminal
#print axioms actual_named_PA_exponent_iff
end ATG.PAResearch.L2549

-- EXACT SOURCE EXCEPT DECLARATIONS ALREADY CHECKED: research/atg/continuation/C2545_C2552/L2549/AlternativeD2549.lean
namespace ATG.PAResearch.L2549
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open PaperI.OrdinaryVerifier PaperI.ActualDecisionSyntax
open Arithmetic (feval beta)
variable (A:Arithmetic) (P:ModelsPA A)
local notation "C0" => core_of_literal_PA A P
local notation "E" => expanded A C0
local notation "H" => expanded_base A C0
local notation "M" => actual_PA_words A P

-- Literal independent arithmetic exponent graph, free variables d,b,y.
-- Context free z0,a1,d2, then bind t,q,b,n,Z as actual old firstRecord.
def recordNum : TS
  | 0=>.var 3
  | 1=>.var 2
  | 2=>.var 1
  | _=>.var 4

def recordStr : TS
  | 0=>.var 6
  | 1=>.var 0
  | _=>.var 5

def altTerminalD (v:Bool) : DFormula :=
  .ex (.ex (.ex (.ex (.ex
    (dand (fullD recordNum recordStr (.bounded (PaperI.TerminalFormula.firstRecord v)))
      (.ex (dand (powAt (.add (.var 2) twoT) (.var 8) (.var 0))
                  (dle (.var 5) (.var 0)))))))))

theorem altTerminalD_eval (ρ:A.Env) (v:Bool) :
    feval A ρ (altTerminalD v) ↔ PowerTerminal A P v (ρ 1) (ρ 0) (ρ 2) := by
  unfold altTerminalD PowerTerminal
  change (∃t q b n Z,feval A
    (Arithmetic.push Z (Arithmetic.push n (Arithmetic.push b (Arithmetic.push q (Arithmetic.push t ρ))))) (dand _ _))↔_
  constructor <;> rintro ⟨t,q,b,n,Z,h⟩ <;> refine ⟨t,q,b,n,Z,?_⟩
  all_goals
    let σ:=Arithmetic.push Z (Arithmetic.push n (Arithmetic.push b (Arithmetic.push q (Arithmetic.push t ρ))))
    have hn:Arithmetic.envT A σ recordNum=terminalNums M q b n t := by
      funext i; rcases i with _|_|_|i <;> rfl
    have hs:Arithmetic.envT A σ recordStr=terminalStrings M (ρ 1) (ρ 0) Z := by
      funext i; rcases i with _|_|i <;> rfl
    have he:feval A σ
      (fullD recordNum recordStr (.bounded (PaperI.TerminalFormula.firstRecord v))) ↔
      Eval M (terminalNums M q b n t) (terminalStrings M (ρ 1) (ρ 0) Z) (PaperI.TerminalFormula.firstRecord v) := by
      rw [actual_full_PA_model A P,hn,hs]; rfl
    have hp:feval A σ (.ex (dand (powAt (.add (.var 2) twoT) (.var 8) (.var 0))
                  (dle (.var 5) (.var 0)))) ↔ ∃y,PowGraph A P (A.add n (twoA A)) (ρ 2) y ∧ leP A t y := by
      change (∃y,feval A (Arithmetic.push y σ) (dand _ _))↔_
      simp only [Arithmetic.dand_eval,powAt_eval A P,dle_eval_pure]
      rfl
    first | rw [Arithmetic.dand_eval,he,hp] at h; exact h | rw [Arithmetic.dand_eval,he,hp]; exact h

def altSatD : DFormula := fullD (fun _=>.zero) (fun _=>.var 0) ordinaryRawSatFull
def altValidD : DFormula := fullD (fun _=>.zero) (fun _=>.var 1) validDecCodeFull

theorem altSatD_eval (ρ:A.Env) :
    feval A ρ altSatD ↔ OrdinarySatI M (ρ 0) := by
  unfold altSatD
  rw [actual_full_PA_model A P,ordinaryRawSatFull_sem]
  rfl

theorem altValidD_eval (ρ:A.Env) :
    feval A ρ altValidD ↔ ValidDecCodeI M (ρ 1) := by
  unfold altValidD
  rw [actual_full_PA_model A P,validDecCodeFull_semI]
  rfl

-- Pure PA alternative of actual PA_TDec, with independently expressed
-- primitive recursive clock bound; no packed historical clock witness.
def swapAD : TS
  | 0=>.var 0
  | 1=>.var 2
  | 2=>.var 1
  | i=>.var i

def PA_PowerTDec : DFormula :=
  .ex (.ex (dand (dand (dle (.succ .zero) (.var 0)) altValidD)
    (.all (.imp (.neg (.eq (.var 0) .zero))
      (dor (dand (substF swapAD (altTerminalD true)) altSatD)
           (dand (substF swapAD (altTerminalD false)) (.neg altSatD)))))))

include P in
theorem actual_PA_power_sentence_iff (ρ:A.Env) :
    feval A ρ PA_TDec ↔ feval A ρ PA_PowerTDec := by
  rw [actual_named_PA_exponent_iff A P]
  unfold PA_PowerTDec
  change _↔(∃a d,feval A (Arithmetic.push d (Arithmetic.push a ρ)) (dand _ _))
  simp only [Arithmetic.dand_eval,dle_eval_pure,altValidD_eval A P]
  constructor
  · rintro ⟨a,d,hd,ha,hD⟩
    refine ⟨a,d,⟨hd,ha⟩,?_⟩
    intro z hz
    rw [Arithmetic.dor_eval,Arithmetic.dand_eval,Arithmetic.dand_eval,
      Arithmetic.substF_eval,Arithmetic.substF_eval,altTerminalD_eval A P,altTerminalD_eval A P,
      altSatD_eval A P]
    change _∨(_∧¬feval A (Arithmetic.push z (Arithmetic.push d (Arithmetic.push a ρ))) altSatD)
    rw [altSatD_eval A P]
    exact hD z hz
  · rintro ⟨a,d,⟨hd,ha⟩,h⟩
    refine ⟨a,d,hd,ha,?_⟩
    intro z hz
    have h' := h z hz
    rw [Arithmetic.dor_eval,Arithmetic.dand_eval,Arithmetic.dand_eval,
      Arithmetic.substF_eval,Arithmetic.substF_eval,altTerminalD_eval A P,altTerminalD_eval A P,
      altSatD_eval A P] at h'
    change _∨(_∧¬feval A (Arithmetic.push z (Arithmetic.push d (Arithmetic.push a ρ))) altSatD) at h'
    rw [altSatD_eval A P] at h'
    exact h'

#print axioms powGraphD_eval
#print axioms powAt_eval
#print axioms altTerminalD_eval
#print axioms actual_PA_power_sentence_iff
end ATG.PAResearch.L2549

-- EXACT SOURCE EXCEPT DECLARATIONS ALREADY CHECKED: research/atg/continuation/C2569_C2576/L2573/BoolScan2573.lean
namespace ATG.PAResearch.L2573
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525
open Arithmetic (feval beta push)
variable (A:Arithmetic) (P:ModelsPA A)
local notation "C0" => core_of_literal_PA A P
local notation "E" => expanded A C0
local notation "H" => expanded_base A C0
local notation "B" => expanded_beta A C0
local notation "I" => expanded_induction A C0

-- The child graph f has output slot 0, scan-index slot 1, outer parameters
-- thereafter. The scan is a deterministic numeric primitive recursion.
def BoolOutput (v:A.α):Prop := v=A.zero∨v=oneA A

noncomputable def orRun (a b:A.α):A.α := by
  classical exact if a=oneA A∨b=oneA A then oneA A else A.zero

def orD (a b o:PATerm):DFormula :=
  dor (dand (dor (.eq a (.succ .zero)) (.eq b (.succ .zero))) (.eq o (.succ .zero)))
      (dand (.neg (dor (.eq a (.succ .zero)) (.eq b (.succ .zero)))) (.eq o .zero))

include P in
theorem orD_eval (ρ:A.Env) (a b o:PATerm) :
    feval E ρ (orD a b o) ↔ Arithmetic.teval E ρ o=orRun A (Arithmetic.teval E ρ a) (Arithmetic.teval E ρ b) := by
  classical
  unfold orD orRun
  rw [Arithmetic.dor_eval,Arithmetic.dand_eval,Arithmetic.dand_eval,Arithmetic.dor_eval]
  have hneg:feval E ρ (.neg (dor (.eq a (.succ .zero)) (.eq b (.succ .zero)))) ↔
      ¬feval E ρ (dor (.eq a (.succ .zero)) (.eq b (.succ .zero))) := Iff.rfl
  rw [hneg,Arithmetic.dor_eval]
  change (((Arithmetic.teval E ρ a=oneA A∨Arithmetic.teval E ρ b=oneA A)∧Arithmetic.teval E ρ o=oneA A)∨
    (¬(Arithmetic.teval E ρ a=oneA A∨Arithmetic.teval E ρ b=oneA A)∧Arithmetic.teval E ρ o=A.zero))↔_
  by_cases h:Arithmetic.teval E ρ a=oneA A∨Arithmetic.teval E ρ b=oneA A <;> simp [h]

-- Literal paid prefix for linear Boolean recursion.
-- Free k0, parameters from 1 onward. Introduce a,c; universal i<k
-- then existential child value v, previous accumulator p, next accumulator w.
def childMap : TS
  | 0=>.var 2
  | 1=>.var 3
  | j+2=>.var (j+7)

def scanBody (f:DFormula) : DFormula :=
  dand (dbeta (.var 1) (.var 0) .zero .zero)
    (dallBelow (.var 2) (.ex (.ex (.ex
      (dand (dand (substF childMap f)
        (dand (dbeta (.var 5) (.var 4) (.var 3) (.var 1))
              (dbeta (.var 5) (.var 4) (.succ (.var 3)) (.var 0))))
        (orD (.var 1) (.var 2) (.var 0)))))))

def scanPrefixD (f:DFormula):DFormula:=.ex (.ex (scanBody f))

def ScanHist (f:DFormula) (ρ:A.Env) (k a c:A.α):Prop :=
  beta E a c A.zero=A.zero ∧
  ∀i,ltP A i k→∃v,feval E (push v (push i ρ)) f ∧
    beta E a c (A.succ i)=orRun A (beta E a c i) v

theorem scanBody_eval (f:DFormula) (ρ:A.Env) (k a c:A.α) :
    feval E (push c (push a (push k ρ))) (scanBody f) ↔ ScanHist A P f ρ k a c := by
  unfold scanBody ScanHist
  rw [Arithmetic.dand_eval,Arithmetic.dbeta_eval E H,Arithmetic.dallBelow_eval E H]
  constructor
  · rintro ⟨h0,h⟩
    refine ⟨h0.symm,?_⟩
    intro i hi
    obtain ⟨v,p,w,hh⟩:=h i hi
    rw [Arithmetic.dand_eval,Arithmetic.dand_eval,Arithmetic.dand_eval,
      Arithmetic.substF_eval,Arithmetic.dbeta_eval E H,Arithmetic.dbeta_eval E H,orD_eval A P] at hh
    have hm:Arithmetic.envT E (push w (push p (push v (push i (push c (push a (push k ρ))))))) childMap=push v (push i ρ):=by
      funext j;rcases j with _|_|j <;> rfl
    rw [hm] at hh
    have hp:p=beta E a c i:=hh.1.2.1
    have hw:w=beta E a c (A.succ i):=hh.1.2.2
    have hstep:w=orRun A p v:=hh.2
    exact ⟨v,hh.1.1,hw.symm.trans (hstep.trans (congrArg (fun x=>orRun A x v) hp))⟩
  · rintro ⟨h0,h⟩
    refine ⟨h0.symm,?_⟩
    intro i hi
    obtain ⟨v,hv,hstep⟩:=h i hi
    refine ⟨v,beta E a c i,beta E a c (A.succ i),?_⟩
    rw [Arithmetic.dand_eval,Arithmetic.dand_eval,Arithmetic.dand_eval,
      Arithmetic.substF_eval,Arithmetic.dbeta_eval E H,Arithmetic.dbeta_eval E H,orD_eval A P]
    have hm:Arithmetic.envT E (push (beta E a c (A.succ i)) (push (beta E a c i) (push v (push i (push c (push a (push k ρ))))))) childMap=push v (push i ρ):=by
      funext j;rcases j with _|_|j <;> rfl
    rw [hm]
    exact ⟨⟨hv,⟨rfl,rfl⟩⟩,hstep⟩

theorem scanPrefix_eval (f:DFormula) (ρ:A.Env) (k:A.α) :
    feval E (push k ρ) (scanPrefixD f) ↔ ∃a c,ScanHist A P f ρ k a c := by
  unfold scanPrefixD
  change (∃a c,feval E (push c (push a (push k ρ))) (scanBody f))↔_
  simp only [scanBody_eval A P]
  rfl

theorem scan_exists (f:DFormula) (ρ:A.Env)
    (total:∀i:A.α,∃v,feval E (push v (push i ρ)) f) (k:A.α):
    ∃a c,ScanHist A P f ρ k a c := by
  obtain ⟨a,c,hzero⟩:=(B).singleton A.zero
  have hb:feval E (push A.zero ρ) (scanPrefixD f):=(scanPrefix_eval A P f _ _).mpr
    ⟨a,c,hzero,fun i hi=>False.elim (not_lt_zero A C0 _ hi)⟩
  have step (k:A.α) (hk:feval E (push k ρ) (scanPrefixD f)):
      feval E (push (A.succ k) ρ) (scanPrefixD f) := by
    obtain ⟨a,c,h0,hstep⟩:=(scanPrefix_eval A P f _ _).mp hk
    obtain ⟨v,hv⟩:=total k
    obtain ⟨r,s,hprev,hnew⟩:=(B).append a c k (orRun A (beta E a c k) v)
    apply (scanPrefix_eval A P f _ _).mpr
    refine ⟨r,s,(hprev _ (zero_le A C0 _)).trans h0,?_⟩
    intro i hi
    rcases (lt_succ_cases A C0 _ _).mp hi with h|rfl
    · obtain ⟨w,hw,he⟩:=hstep i h
      refine ⟨w,hw,?_⟩
      rw [hprev _ ((succ_le_lt A C0 _ _).mpr h),hprev _ (lt_le A _ _ h)]
      exact he
    · refine ⟨v,hv,?_⟩
      change beta E r s (A.succ i)=orRun A (beta E a c i) v at hnew
      rw [hnew,hprev _ (ATG.PAResearch.L2525.le_refl A C0 _)]
  exact (scanPrefix_eval A P f _ _).mp (I (scanPrefixD f) ρ hb step k)

theorem scan_unique (f:DFormula) (ρ:A.Env) (k a c r s:A.α)
    (funct:∀ i v w,feval E (push v (push i ρ)) f→feval E (push w (push i ρ)) f→v=w)
    (ha:ScanHist A P f ρ k a c) (hr:ScanHist A P f ρ k r s) :
    beta E a c k=beta E r s k := by
  let σ:=compareEnv E k a c r s
  have hb:feval E (push A.zero σ) equalPrefixD:=(equalPrefixD_internal E H _).mpr (fun _=>ha.1.trans hr.1.symm)
  have step(i:A.α)(hi:feval E (push i σ) equalPrefixD):feval E (push (A.succ i) σ) equalPrefixD:=by
    apply (equalPrefixD_internal E H _).mpr
    intro hn
    have hlt:ltP A i k:=(succ_le_lt A C0 _ _).mp hn
    obtain ⟨v,hv,he⟩:=ha.2 i hlt
    obtain ⟨w,hw,hf⟩:=hr.2 i hlt
    have hvw:=funct i v w hv hw
    have heq:beta E a c i=beta E r s i:=(equalPrefixD_internal E H _).mp hi (lt_le A _ _ hlt)
    change beta E a c (A.succ i)=beta E r s (A.succ i)
    rw [he,hf,heq,hvw]
  exact (equalPrefixD_internal E H _).mp (I equalPrefixD σ hb step k) (ATG.PAResearch.L2525.le_refl A C0 _)

#print axioms scanBody_eval
#print axioms scan_exists
#print axioms scan_unique
end ATG.PAResearch.L2573

-- EXACT SOURCE EXCEPT DECLARATIONS ALREADY CHECKED: research/atg/continuation/C2569_C2576/L2573/ScanMeaning2573.lean
namespace ATG.PAResearch.L2573
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525
open Arithmetic (feval beta push)
variable (A:Arithmetic) (P:ModelsPA A)
local notation "C0" => core_of_literal_PA A P
local notation "E" => expanded A C0
local notation "H" => expanded_base A C0
local notation "I" => expanded_induction A C0

def scanShift : TS
  | 0=>.var 0
  | 1=>.var 1
  | j+2=>.var (j+3)

def scanGraphD (f:DFormula):DFormula :=
  .ex (.ex (dand (substF scanShift (scanBody f))
    (dbeta (.var 1) (.var 0) (.var 3) (.var 2))))

def ScanGraph (f:DFormula) (ρ:A.Env) (k y:A.α):Prop :=
  ∃a c,ScanHist A P f ρ k a c ∧ y=beta E a c k

theorem scanGraphD_eval (f:DFormula) (ρ:A.Env) (k y:A.α) :
    feval E (push y (push k ρ)) (scanGraphD f) ↔ ScanGraph A P f ρ k y := by
  unfold scanGraphD ScanGraph
  change (∃a c,feval E (push c (push a (push y (push k ρ)))) (dand _ _))↔_
  simp only [Arithmetic.dand_eval,Arithmetic.substF_eval,Arithmetic.dbeta_eval E H]
  have h (a c:A.α): Arithmetic.envT E (push c (push a (push y (push k ρ)))) scanShift=push c (push a (push k ρ)):=by
    funext j;rcases j with _|_|j <;> rfl
  simp only [h]
  constructor
  · rintro ⟨a,c,hh,he⟩
    exact ⟨a,c,(scanBody_eval A P f ρ k a c).mp hh,he⟩
  · rintro ⟨a,c,hh,he⟩
    exact ⟨a,c,(scanBody_eval A P f ρ k a c).mpr hh,he⟩

theorem scan_graph_total_unique (f:DFormula) (ρ:A.Env)
    (total:∀i:A.α,∃v,feval E (push v (push i ρ)) f)
    (funct:∀ i v w,feval E (push v (push i ρ)) f→feval E (push w (push i ρ)) f→v=w)
    (k:A.α) :
    ∃y,ScanGraph A P f ρ k y ∧ ∀z,ScanGraph A P f ρ k z→z=y := by
  obtain ⟨a,c,h⟩:=scan_exists A P f ρ total k
  refine ⟨beta E a c k,⟨a,c,h,rfl⟩,?_⟩
  rintro z ⟨r,s,hr,hz⟩
  rw [hz]
  exact scan_unique A P f ρ k r s a c funct hr h

include P in
theorem orRun_one (a b:A.α):orRun A a b=oneA A ↔ a=oneA A∨b=oneA A := by
  classical
  unfold orRun
  by_cases h:a=oneA A∨b=oneA A
  · simp [h]
  · simp [h]
    exact Ne.symm ((C0).noZero A.zero)

theorem orRun_bool (a b:A.α):BoolOutput A (orRun A a b) := by
  classical
  unfold BoolOutput orRun
  split
  · exact Or.inr rfl
  · exact Or.inl rfl

def iffD (p q:DFormula):DFormula:=dand (.imp p q) (.imp q p)

def seenMap : TS
  | 0=>.succ .zero
  | 1=>.var 0
  | i+2=>.var (i+5)

-- free i,k,a,c,params. Literal invariant for prefix OR.
def seenD (f:DFormula):DFormula :=
  .imp (dle (.var 0) (.var 1))
    (iffD (dbeta (.var 2) (.var 3) (.var 0) (.succ .zero))
      (dexBelow (.var 0) (substF seenMap f)))

def seenEnv (k a c:A.α) (ρ:A.Env):A.Env
  | 0=>k
  | 1=>a
  | 2=>c
  | i+3=>ρ i

theorem seen_eval (f:DFormula) (ρ:A.Env) (i k a c:A.α):
    feval E (push i (seenEnv A k a c ρ)) (seenD f) ↔
      (leP A i k→(beta E a c i=oneA A↔∃j,ltP A j i∧feval E (push (oneA A) (push j ρ)) f)) := by
  unfold seenD iffD
  change (feval E _ (dle (.var 0) (.var 1))→feval E _ (dand _ _))↔_
  rw [Arithmetic.dle_eval E H,Arithmetic.dand_eval]
  have hterm:feval E (push i (seenEnv A k a c ρ)) (dbeta (.var 2) (.var 3) (.var 0) (.succ .zero))↔
    beta E a c i=oneA A:= by
      rw [Arithmetic.dbeta_eval E H]
      exact eq_comm
  have hseen:feval E (push i (seenEnv A k a c ρ)) (dexBelow (.var 0) (substF seenMap f)) ↔
    ∃j,ltP A j i∧feval E (push (oneA A) (push j ρ)) f := by
    rw [Arithmetic.dexBelow_eval E H]
    have he(j:A.α):Arithmetic.envT E (push j (push i (seenEnv A k a c ρ))) seenMap=
      push (oneA A) (push j ρ):=by funext l;rcases l with _|_|l <;> rfl
    simp only [Arithmetic.substF_eval,he]
    rfl
  change (leP A i k→(_→_)∧(_→_))↔_
  rw [hterm,hseen]
  exact ⟨fun h hi=>⟨(h hi).1,(h hi).2⟩,fun h hi=>⟨(h hi).mp,(h hi).mpr⟩⟩

theorem scan_meaning (f:DFormula) (ρ:A.Env)
    (funct:∀i v w,feval E (push v (push i ρ)) f→feval E (push w (push i ρ)) f→v=w)
    (k a c:A.α) (hist:ScanHist A P f ρ k a c):
    beta E a c k=oneA A ↔ ∃j,ltP A j k∧feval E (push (oneA A) (push j ρ)) f := by
  let σ:=seenEnv A k a c ρ
  have hb:feval E (push A.zero σ) (seenD f):=by
    apply (seen_eval A P f ρ _ _ _ _).mpr
    intro _
    rw [hist.1]
    refine ⟨fun h=>False.elim ((C0).noZero A.zero h.symm),?_⟩
    rintro ⟨j,h,_⟩
    exact False.elim (not_lt_zero A C0 _ h)
  have step(i:A.α)(hi:feval E (push i σ) (seenD f)):feval E (push (A.succ i) σ) (seenD f):=by
    apply (seen_eval A P f ρ _ _ _ _).mpr
    intro hn
    have hlt:ltP A i k:=(succ_le_lt A C0 _ _).mp hn
    obtain ⟨v,hv,he⟩:=hist.2 i hlt
    rw [he,orRun_one A P]
    have hprev:beta E a c i=oneA A↔∃j,ltP A j i∧feval E (push (oneA A) (push j ρ)) f:=
      (seen_eval A P f ρ _ _ _ _).mp hi (lt_le A _ _ hlt)
    rw [hprev]
    have hcur:v=oneA A↔feval E (push (oneA A) (push i ρ)) f:=
      ⟨fun h=>h ▸ hv,fun h=>funct _ _ _ hv h⟩
    rw [hcur]
    constructor
    · rintro (⟨j,hj,hf⟩|hf)
      · exact ⟨j,(lt_succ_cases A C0 _ _).mpr (Or.inl hj),hf⟩
      · exact ⟨i,lt_self_succ A C0 _,hf⟩
    · rintro ⟨j,hj,hf⟩
      rcases (lt_succ_cases A C0 _ _).mp hj with hj|rfl
      · exact Or.inl ⟨j,hj,hf⟩
      · exact Or.inr hf
  exact (seen_eval A P f ρ _ _ _ _).mp (I (seenD f) σ hb step k) (ATG.PAResearch.L2525.le_refl A C0 _)

theorem scan_boolean (f:DFormula) (ρ:A.Env) (k a c:A.α) (h:ScanHist A P f ρ k a c) :
    BoolOutput A (beta E a c k) := by
  rcases zero_or_succ A C0 k with rfl|⟨i,rfl⟩
  · exact Or.inl h.1
  · obtain ⟨v,_,he⟩:=h.2 i (lt_self_succ A C0 _)
    rw [he];exact orRun_bool A _ _

#print axioms scanGraphD_eval
#print axioms scan_graph_total_unique
#print axioms scan_meaning
#print axioms scan_boolean
end ATG.PAResearch.L2573

-- EXACT SOURCE EXCEPT DECLARATIONS ALREADY CHECKED: research/atg/continuation/C2569_C2576/L2573/BoolGraph2573.lean
namespace ATG.PAResearch.L2573
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525
open Arithmetic (feval beta push)
variable (A:Arithmetic) (P:ModelsPA A)
local notation "C0" => core_of_literal_PA A P
local notation "E" => expanded A C0
local notation "H" => expanded_base A C0

def BoolRel (y:A.α) (p:Prop):Prop := (p∧y=oneA A)∨(¬p∧y=A.zero)

theorem boolRel_total (p:Prop):∃y,BoolRel A y p := by
  classical
  by_cases h:p
  · exact ⟨oneA A,Or.inl ⟨h,rfl⟩⟩
  · exact ⟨A.zero,Or.inr ⟨h,rfl⟩⟩

theorem boolRel_unique (y z:A.α) (p:Prop) (h:BoolRel A y p) (h':BoolRel A z p):y=z:=by
  rcases h with ⟨h,rfl⟩|⟨h,rfl⟩ <;> rcases h' with ⟨h',rfl⟩|⟨h',rfl⟩
  · rfl
  · exact False.elim (h' h)
  · exact False.elim (h h')
  · rfl

include P in
theorem boolRel_one (y:A.α) (p:Prop) (h:BoolRel A y p):y=oneA A↔p:=by
  rcases h with ⟨hp,rfl⟩|⟨hn,rfl⟩
  · exact ⟨fun _=>hp,fun _=>rfl⟩
  · exact ⟨fun h=>False.elim ((C0).noZero A.zero h.symm),fun h=>False.elim (hn h)⟩

theorem boolRel_congr (y:A.α) {p q:Prop} (h:p↔q):BoolRel A y p↔BoolRel A y q:=by rw [propext h]

def boolD (o:PATerm) (p:DFormula):DFormula :=
  dor (dand p (.eq o (.succ .zero))) (dand (.neg p) (.eq o .zero))

include P in
theorem boolD_eval (ρ:A.Env) (o:PATerm) (p:DFormula):
    feval E ρ (boolD o p)↔BoolRel A (Arithmetic.teval E ρ o) (feval E ρ p) := by
  unfold boolD BoolRel
  simp only [Arithmetic.dor_eval,Arithmetic.dand_eval]
  rfl

-- A certified deterministic scan of an arbitrary child Boolean graph;
-- exact mathematical meaning proved from independent numerical recurrence.
theorem scan_bool_eval (f:DFormula) (ρ:A.Env) (k y:A.α) (p:A.α→Prop)
    (spec:∀i v,feval E (push v (push i ρ)) f↔BoolRel A v (p i)):
    feval E (push y (push k ρ)) (scanGraphD f) ↔
      BoolRel A y (∃j,ltP A j k∧p j) := by
  have ht:∀i:A.α,∃v,feval E (push v (push i ρ)) f:=by
    intro i;obtain ⟨v,hv⟩:=boolRel_total A (p i)
    exact ⟨v,(spec i v).mpr hv⟩
  have hu:∀i v w,feval E (push v (push i ρ)) f→feval E (push w (push i ρ)) f→v=w:=
    fun i v w hv hw=>boolRel_unique A v w _ ((spec i v).mp hv) ((spec i w).mp hw)
  have hmeaning (a c:A.α) (h:ScanHist A P f ρ k a c):
      BoolRel A (beta E a c k) (∃j,ltP A j k∧p j) := by
    have hm:=scan_meaning A P f ρ hu k a c h
    have he (j:A.α):feval E (push (oneA A) (push j ρ)) f↔p j:=by
      rw [spec]
      constructor
      · intro h;exact (boolRel_one A P _ _ h).mp rfl
      · exact fun h=>Or.inl ⟨h,rfl⟩
    simp only [he] at hm
    rcases scan_boolean A P f ρ k a c h with h0|h1
    · exact Or.inr ⟨fun hp=>(C0).noZero A.zero ((hm.mpr hp).symm.trans h0),h0⟩
    · exact Or.inl ⟨hm.mp h1,h1⟩
  rw [scanGraphD_eval A P]
  constructor
  · rintro ⟨a,c,h,hy⟩
    rw [hy]; exact hmeaning a c h
  · intro hb
    obtain ⟨a,c,h⟩:=scan_exists A P f ρ ht k
    exact ⟨a,c,h,boolRel_unique A _ _ _ hb (hmeaning a c h)⟩

#print axioms scan_bool_eval
end ATG.PAResearch.L2573

-- EXACT SOURCE EXCEPT DECLARATIONS ALREADY CHECKED: research/atg/continuation/C2569_C2576/L2573/BoundedChecker2573.lean
namespace ATG.PAResearch.L2573
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525
open ATG.TwoSorted
open Arithmetic (feval teval)
variable (A:Arithmetic) (P:ModelsPA A)
local notation "C0" => core_of_literal_PA A P
local notation "E" => expanded A C0
local notation "H" => expanded_base A C0
local notation "Q" => expanded_half A C0
local notation "M" => actual_PA_words A P
local notation "I0" => expanded_induction A C0
local notation "G" => actualWordGraphs E H (expanded_beta A C0) I0 Q (expanded_length_laws A C0)

inductive BoolOp | and | or | imp

def opD (op:BoolOp) (p q:DFormula):DFormula :=
  match op with
  | .and=>dand p q
  | .or=>dor p q
  | .imp=>.imp p q

def opP (op:BoolOp) (p q:Prop):Prop :=
  match op with
  | .and=>p∧q
  | .or=>p∨q
  | .imp=>p→q

def negChildMap : TS
  | 0=>.var 0
  | j+1=>.var (j+2)

-- A Boolean child's output complemented, other parameters untouched.
def negChild (f:DFormula):DFormula :=
  .ex (dand (substF negChildMap f) (boolD (.var 1) (.neg (.eq (.var 0) (.succ .zero)))))

theorem negChild_eval (f:DFormula) (ρ:A.Env) (v:A.α) (p:Prop)
    (spec:∀x,feval E (Arithmetic.push x ρ) f↔BoolRel A x p):
    feval E (Arithmetic.push v ρ) (negChild f)↔BoolRel A v (¬p) := by
  unfold negChild
  change (∃x,feval E (Arithmetic.push x (Arithmetic.push v ρ)) (dand _ _))↔_
  have h (x:A.α):Arithmetic.envT E (Arithmetic.push x (Arithmetic.push v ρ)) negChildMap=Arithmetic.push x ρ:=by
    funext i;cases i <;> rfl
  simp only [Arithmetic.dand_eval,Arithmetic.substF_eval,h,spec,boolD_eval A P]
  constructor
  · rintro ⟨x,hx,hv⟩
    have he:x=oneA A↔p:=boolRel_one A P _ _ ((spec x).mp hx)
    exact (boolRel_congr A v (not_congr he)).mp hv
  · intro hv
    obtain ⟨x,hx⟩:=boolRel_total A p
    exact ⟨x,(spec x).mpr hx,(boolRel_congr A v (not_congr (boolRel_one A P _ _ hx))).mpr hv⟩

def childNum (n:TS):TS
  | 0=>.var 1
  | j+1=>liftT (liftT (n j))

def countMap : TS
  | 0=>.var 0
  | 1=>.succ (.var 1)
  | j+2=>.var (j+2)

def quantD (all:Bool) (n s:TS) (t:NTerm) (o:PATerm) (child:DFormula):DFormula :=
  .ex (.ex (dand (dand (termD (lift2 n) (lift2 s) t (.var 1))
      (substF countMap (scanGraphD (if all then negChild child else child))))
    (boolD (liftT (liftT o)) (if all then .neg (.eq (.var 0) (.succ .zero)) else .eq (.var 0) (.succ .zero)))))

def binaryOpD (op:BoolOp) (o:PATerm) (a b:DFormula):DFormula :=
  .ex (.ex (dand (dand a b) (boolD (liftT (liftT o))
    (opD op (.eq (.var 1) (.succ .zero)) (.eq (.var 0) (.succ .zero))))))

-- Independent checker compiler. Leaves use arithmetic term/bit/comparison
-- graphs, Boolean connectives evaluate their children, quantifiers execute
-- the actual linear numeric scan of the child's Boolean graph.
def checkD (n s:TS) : Formula→PATerm→DFormula
  | .falsum,o=>boolD o (.neg (.eq .zero .zero))
  | .truth,o=>boolD o (.eq .zero .zero)
  | .eq a b,o=>boolD o (cmpD n s a b false)
  | .le a b,o=>boolD o (cmpD n s a b true)
  | .strEq i j,o=>boolD o (.eq (s i) (s j))
  | .bit t j,o=>boolD o (.ex (dand (termD (liftMap n) (liftMap s) t (.var 0)) (bitD (liftT (s j)) (.var 0))))
  | .not p,o=>.ex (dand (checkD (liftMap n) (liftMap s) p (.var 0)) (boolD (liftT o) (.neg (.eq (.var 0) (.succ .zero)))))
  | .and p q,o=>binaryOpD .and o (checkD (lift2 n) (lift2 s) p (.var 1)) (checkD (lift2 n) (lift2 s) q (.var 0))
  | .or p q,o=>binaryOpD .or o (checkD (lift2 n) (lift2 s) p (.var 1)) (checkD (lift2 n) (lift2 s) q (.var 0))
  | .implies p q,o=>binaryOpD .imp o (checkD (lift2 n) (lift2 s) p (.var 1)) (checkD (lift2 n) (lift2 s) q (.var 0))
  | .someLE t p,o=>quantD false n s t o (checkD (childNum n) (lift2 s) p (.var 0))
  | .allLE t p,o=>quantD true n s t o (checkD (childNum n) (lift2 s) p (.var 0))

theorem local_pow_term (ρ:A.Env) (n s:TS) (t:NTerm) (o:PATerm):
    feval E ρ (termD n s t o)↔teval E ρ o=evalTerm M (Arithmetic.envT E ρ n) (Arithmetic.envT E ρ s) t :=
  termD_model E H Q G t n s o ρ

theorem opD_eval (ρ:A.Env) (op:BoolOp) (p q:DFormula):
    feval E ρ (opD op p q)↔opP op (feval E ρ p) (feval E ρ q) := by
  cases op <;> simp [opD,opP,Arithmetic.dand_eval,Arithmetic.dor_eval,Arithmetic.feval]

theorem binaryOpD_eval (ρ:A.Env) (o:PATerm) (op:BoolOp) (a b:DFormula) (p q:Prop)
    (ha:∀x y,feval E (Arithmetic.push y (Arithmetic.push x ρ)) a↔BoolRel A x p)
    (hb:∀x y,feval E (Arithmetic.push y (Arithmetic.push x ρ)) b↔BoolRel A y q):
    feval E ρ (binaryOpD op o a b) ↔ BoolRel A (teval E ρ o) (opP op p q) := by
  unfold binaryOpD
  change (∃x y,feval E (Arithmetic.push y (Arithmetic.push x ρ)) (dand _ _))↔_
  simp only [Arithmetic.dand_eval,ha,hb,boolD_eval A P,Arithmetic.liftT_eval,opD_eval A P]
  change (∃x y,(BoolRel A x p∧BoolRel A y q)∧ BoolRel A (teval E ρ o) (opP op (x=oneA A) (y=oneA A)))↔_
  constructor
  · rintro ⟨x,y,⟨hx,hy⟩,ho⟩
    rwa [propext (boolRel_one A P _ _ hx),propext (boolRel_one A P _ _ hy)] at ho
  · intro ho
    obtain ⟨x,hx⟩:=boolRel_total A p
    obtain ⟨y,hy⟩:=boolRel_total A q
    refine ⟨x,y,⟨hx,hy⟩,?_⟩
    rwa [propext (boolRel_one A P _ _ hx),propext (boolRel_one A P _ _ hy)]

theorem quantD_eval (ρ:A.Env) (o:PATerm) (all:Bool) (n s:TS) (t:NTerm) (child:DFormula) (p:A.α→Prop)
    (spec:∀i v,feval E (Arithmetic.push v (Arithmetic.push i ρ)) child↔BoolRel A v (p i)):
    feval E ρ (quantD all n s t o child)↔
      BoolRel A (teval E ρ o) (if all then ∀i,leP A i (evalTerm M (Arithmetic.envT E ρ n) (Arithmetic.envT E ρ s) t)→p i
        else ∃i,leP A i (evalTerm M (Arithmetic.envT E ρ n) (Arithmetic.envT E ρ s) t)∧p i) := by
  classical
  let k:=evalTerm M (Arithmetic.envT E ρ n) (Arithmetic.envT E ρ s) t
  unfold quantD
  change (∃N y,feval E (Arithmetic.push y (Arithmetic.push N ρ)) (dand _ _))↔_
  have he (N y:A.α):Arithmetic.envT E (Arithmetic.push y (Arithmetic.push N ρ)) countMap=Arithmetic.push y (Arithmetic.push (A.succ N) ρ):=by
    funext i;rcases i with _|_|i <;> rfl
  simp only [Arithmetic.dand_eval,local_pow_term A P,Arithmetic.env_lift2,
    Arithmetic.substF_eval,he,boolD_eval A P,Arithmetic.liftT_eval]
  change (∃N y,(N=k∧feval E (Arithmetic.push y (Arithmetic.push (A.succ N) ρ)) (scanGraphD (if all then negChild child else child)))∧_)↔_
  cases all
  · simp only [Bool.false_eq_true,if_false]
    constructor
    · rintro ⟨N,y,⟨rfl,hscan⟩,ho⟩
      have hx:BoolRel A y (∃j,ltP A j (A.succ k)∧p j):=(scan_bool_eval A P child ρ _ _ p spec).mp hscan
      change BoolRel A (teval E ρ o) (y=oneA A) at ho
      rw [propext (boolRel_one A P _ _ hx)] at ho
      simpa only [lt_succ_le A C0] using ho
    · intro h
      have he:BoolRel A (teval E ρ o) (∃j,ltP A j (A.succ k)∧p j):=by simpa only [lt_succ_le A C0] using h
      obtain ⟨y,hy⟩:=boolRel_total A (∃j,ltP A j (A.succ k)∧p j)
      refine ⟨k,y,⟨rfl,(scan_bool_eval A P child ρ _ _ p spec).mpr hy⟩,?_⟩
      change BoolRel A (teval E ρ o) (y=oneA A)
      rwa [propext (boolRel_one A P _ _ hy)]
  · simp only [if_true]
    have spec' (i v:A.α):feval E (Arithmetic.push v (Arithmetic.push i ρ)) (negChild child)↔BoolRel A v (¬p i):=
      negChild_eval A P child _ _ _ (spec i)
    have hforall:(¬∃j,ltP A j (A.succ k)∧¬p j)↔∀i,leP A i k→p i := by
      simp only [lt_succ_le A C0,not_exists,not_and,Classical.not_not]
    constructor
    · rintro ⟨N,y,⟨rfl,hscan⟩,ho⟩
      have hx:BoolRel A y (∃j,ltP A j (A.succ k)∧¬p j):=(scan_bool_eval A P (negChild child) ρ _ _ (fun i=>¬p i) spec').mp hscan
      change BoolRel A (teval E ρ o) (¬y=oneA A) at ho
      rw [propext (boolRel_one A P _ _ hx),propext hforall] at ho
      exact ho
    · intro h
      obtain ⟨y,hy⟩:=boolRel_total A (∃j,ltP A j (A.succ k)∧¬p j)
      refine ⟨k,y,⟨rfl,(scan_bool_eval A P (negChild child) ρ _ _ (fun i=>¬p i) spec').mpr hy⟩,?_⟩
      change BoolRel A (teval E ρ o) (¬y=oneA A)
      rwa [propext (boolRel_one A P _ _ hy),propext hforall]

#print axioms negChild_eval
#print axioms quantD_eval
end ATG.PAResearch.L2573

-- EXACT SOURCE EXCEPT DECLARATIONS ALREADY CHECKED: research/atg/continuation/C2569_C2576/L2573/CheckExact2573.lean
namespace ATG.PAResearch.L2573
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525
open ATG.TwoSorted
open Arithmetic (feval teval)
variable (A:Arithmetic) (P:ModelsPA A)
local notation "C0" => core_of_literal_PA A P
local notation "E" => expanded A C0
local notation "H" => expanded_base A C0
local notation "Q" => expanded_half A C0
local notation "M" => actual_PA_words A P
local notation "I0" => expanded_induction A C0
local notation "G" => actualWordGraphs E H (expanded_beta A C0) I0 Q (expanded_length_laws A C0)

theorem child_env (ρ:A.Env) (n:TS) (v i:A.α):
    Arithmetic.envT E (Arithmetic.push v (Arithmetic.push i ρ)) (childNum n)=
      ATG.TwoSorted.push i (Arithmetic.envT E ρ n) := by
  funext j
  cases j with
  | zero=>rfl
  | succ j=>
    change teval E (Arithmetic.push v (Arithmetic.push i ρ)) (liftT (liftT (n j)))=_
    rw [Arithmetic.liftT_eval,Arithmetic.liftT_eval]
    rfl

theorem checker_exact (p:Formula) (n s:TS) (o:PATerm) (ρ:A.Env):
    feval E ρ (checkD n s p o) ↔
      BoolRel A (teval E ρ o) (Eval M (Arithmetic.envT E ρ n) (Arithmetic.envT E ρ s) p) := by
  induction p generalizing n s o ρ with
  | falsum=>
    rw [checkD,boolD_eval A P]
    exact boolRel_congr A _ (by simp [Arithmetic.feval,Arithmetic.teval,Eval])
  | truth=>
    rw [checkD,boolD_eval A P]
    exact boolRel_congr A _ (by simp [Arithmetic.feval,Arithmetic.teval,Eval])
  | eq a b=>
    rw [checkD,boolD_eval A P]
    exact boolRel_congr A _ (boundedD_model E H Q G (.eq a b) n s ρ)
  | le a b=>
    rw [checkD,boolD_eval A P]
    exact boolRel_congr A _ (boundedD_model E H Q G (.le a b) n s ρ)
  | strEq i j=>
    rw [checkD,boolD_eval A P]
    exact boolRel_congr A _ (boundedD_model E H Q G (.strEq i j) n s ρ)
  | bit t j=>
    rw [checkD,boolD_eval A P]
    exact boolRel_congr A _ (boundedD_model E H Q G (.bit t j) n s ρ)
  | not p ih=>
    rw [checkD]
    change (∃x,feval E (Arithmetic.push x ρ) (dand _ _))↔_
    simp only [Arithmetic.dand_eval,ih,boolD_eval A P,Arithmetic.env_liftMap,Arithmetic.liftT_eval]
    change (∃x,BoolRel A x (Eval M (Arithmetic.envT E ρ n) (Arithmetic.envT E ρ s) p)∧
      BoolRel A (teval E ρ o) (¬x=oneA A))↔BoolRel A (teval E ρ o) (¬Eval M (Arithmetic.envT E ρ n) (Arithmetic.envT E ρ s) p)
    constructor
    · rintro ⟨x,hx,h⟩
      exact (boolRel_congr A _ (not_congr (boolRel_one A P _ _ hx))).mp h
    · intro h
      obtain ⟨x,hx⟩:=boolRel_total A (Eval M (Arithmetic.envT E ρ n) (Arithmetic.envT E ρ s) p)
      exact ⟨x,hx,(boolRel_congr A _ (not_congr (boolRel_one A P _ _ hx))).mpr h⟩
  | and p q hp hq=>
    rw [checkD]
    apply binaryOpD_eval A P
    · intro x y
      rw [hp,Arithmetic.env_lift2,Arithmetic.env_lift2]
      rfl
    · intro x y
      rw [hq,Arithmetic.env_lift2,Arithmetic.env_lift2]
      rfl
  | or p q hp hq=>
    rw [checkD]
    apply binaryOpD_eval A P
    · intro x y
      rw [hp,Arithmetic.env_lift2,Arithmetic.env_lift2]
      rfl
    · intro x y
      rw [hq,Arithmetic.env_lift2,Arithmetic.env_lift2]
      rfl
  | implies p q hp hq=>
    rw [checkD]
    apply binaryOpD_eval A P
    · intro x y
      rw [hp,Arithmetic.env_lift2,Arithmetic.env_lift2]
      rfl
    · intro x y
      rw [hq,Arithmetic.env_lift2,Arithmetic.env_lift2]
      rfl
  | allLE t p hp=>
    rw [checkD]
    apply quantD_eval A P ρ o true n s t _
      (fun i=>Eval M (ATG.TwoSorted.push i (Arithmetic.envT E ρ n)) (Arithmetic.envT E ρ s) p)
    intro i v
    rw [hp,child_env A P,Arithmetic.env_lift2]
    rfl
  | someLE t p hp=>
    rw [checkD]
    apply quantD_eval A P ρ o false n s t _
      (fun i=>Eval M (ATG.TwoSorted.push i (Arithmetic.envT E ρ n)) (Arithmetic.envT E ρ s) p)
    intro i v
    rw [hp,child_env A P,Arithmetic.env_lift2]
    rfl

-- Total unique numeric graph, with output slot 0 and all former free
-- inputs represented by literal terms in the outer environment.
def checkerGraph (p:Formula) (n s:TS):DFormula :=
  checkD (liftMap n) (liftMap s) p (.var 0)

theorem checker_graph_eval (p:Formula) (n s:TS) (ρ:A.Env) (y:A.α):
    feval E (Arithmetic.push y ρ) (checkerGraph p n s)↔
      BoolRel A y (Eval M (Arithmetic.envT E ρ n) (Arithmetic.envT E ρ s) p) := by
  unfold checkerGraph
  rw [checker_exact A P,Arithmetic.env_liftMap,Arithmetic.env_liftMap]
  rfl

theorem checker_total_unique (p:Formula) (n s:TS) (ρ:A.Env):
    ∃ y,feval E (Arithmetic.push y ρ) (checkerGraph p n s) ∧
      ∀z,feval E (Arithmetic.push z ρ) (checkerGraph p n s)→z=y := by
  obtain ⟨y,h⟩:=boolRel_total A (Eval M (Arithmetic.envT E ρ n) (Arithmetic.envT E ρ s) p)
  exact ⟨y,(checker_graph_eval A P _ _ _ _ _).mpr h,
    fun z hz=>boolRel_unique A _ _ _ ((checker_graph_eval A P _ _ _ _ _).mp hz) h⟩

#print axioms checker_exact
#print axioms checker_total_unique
end ATG.PAResearch.L2573

-- EXACT SOURCE EXCEPT DECLARATIONS ALREADY CHECKED: research/atg/continuation/C2569_C2576/L2573/NativeChecks2573.lean
namespace ATG.PAResearch.L2573
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open Arithmetic (feval)
open PaperI.OrdinaryVerifier PaperI.ActualDecisionSyntax PaperI.PrefixVerifier
variable (A:Arithmetic) (P:ModelsPA A)
local notation "C0" => core_of_literal_PA A P
local notation "E" => expanded A C0
local notation "M" => actual_PA_words A P

-- Explicit literal numeric calling conventions. Each checker graph is
-- computed by independently compiled Boolean operations and paid scans.
def rawCheckD : DFormula :=
  checkerGraph ordinaryRawVerifierFormula (fun _=>.zero) (fun i=>if i=0 then .var 0 else .var 1)

def staticCheckD : DFormula :=
  checkerGraph (PaperI.RankFormula.staticFormula .decision)
    (fun i=>if i=0 then .var 0 else .var 1) (fun i=>if i=0 then .var 2 else .var 3)

def terminalCheckD (v:Bool):DFormula :=
  checkerGraph (PaperI.TerminalFormula.firstRecord v)
    (fun i=>if i=0 then .var 0 else if i=1 then .var 1 else if i=2 then .var 2 else .var 3)
    (fun i=>if i=0 then .var 4 else if i=1 then .var 5 else .var 6)

def clockCheckD : DFormula :=
  checkerGraph PaperI.NativeFormula.clockFormula
    (fun i=>if i=0 then .add (.var 0) twoT else if i=1 then .var 1 else .var 2) (fun _=>.var 3)

def markCheckD : DFormula :=
  checkerGraph markedFormula (fun _=>.zero) (fun _=>.var 0)

def rawEnv (z w:A.α):A.Env
  | 0=>z
  | _=>w

def staticEnv (q b e R:A.α):A.Env
  | 0=>q
  | 1=>b
  | 2=>e
  | _=>R

def recordEnv (q b n t e Z z:A.α):A.Env
  | 0=>q
  | 1=>b
  | 2=>n
  | 3=>t
  | 4=>e
  | 5=>Z
  | _=>z

def clockEnv (n t d W:A.α):A.Env
  | 0=>n
  | 1=>t
  | 2=>d
  | _=>W

def Check (f:DFormula) (ρ:A.Env):Prop := feval E (Arithmetic.push (oneA A) ρ) f

theorem rawCheck_exact (z w:A.α):
    Check A P rawCheckD (rawEnv A z w) ↔
      Eval M (fun _=>A.zero) (rawInputs M z w) ordinaryRawVerifierFormula := by
  unfold Check rawCheckD
  rw [checker_graph_eval A P]
  have hn : Arithmetic.envT E (rawEnv A z w) (fun _=>.zero)=(fun _=>A.zero):=rfl
  have hs : Arithmetic.envT E (rawEnv A z w) (fun i=>if i=0 then .var 0 else .var 1)=rawInputs M z w:=by
    funext i; cases i <;> rfl
  rw [hn,hs]
  constructor
  · intro h;exact (boolRel_one A P _ _ h).mp rfl
  · intro h;exact Or.inl ⟨h,rfl⟩

theorem staticCheck_exact (q b e R:A.α):
    Check A P staticCheckD (staticEnv A q b e R) ↔
      Eval M (fun i=>if i=0 then q else b) (fun i=>if i=0 then e else R) (PaperI.RankFormula.staticFormula .decision) := by
  unfold Check staticCheckD
  rw [checker_graph_eval A P]
  have hn : Arithmetic.envT E (staticEnv A q b e R) (fun i=>if i=0 then .var 0 else .var 1)=(fun i=>if i=0 then q else b):=by funext i;cases i <;> rfl
  have hs : Arithmetic.envT E (staticEnv A q b e R) (fun i=>if i=0 then .var 2 else .var 3)=(fun i=>if i=0 then e else R):=by funext i;cases i <;> rfl
  rw [hn,hs]
  exact ⟨fun h=>(boolRel_one A P _ _ h).mp rfl,fun h=>Or.inl ⟨h,rfl⟩⟩

theorem terminalCheck_exact (v:Bool) (q b n t e Z z:A.α):
    Check A P (terminalCheckD v) (recordEnv A q b n t e Z z) ↔
      Eval M (terminalNums M q b n t) (terminalStrings M e z Z) (PaperI.TerminalFormula.firstRecord v) := by
  unfold Check terminalCheckD
  rw [checker_graph_eval A P]
  have hn:Arithmetic.envT E (recordEnv A q b n t e Z z)
      (fun i=>if i=0 then .var 0 else if i=1 then .var 1 else if i=2 then .var 2 else .var 3)=terminalNums M q b n t:=by
    funext i;rcases i with _|_|_|i <;> rfl
  have hs:Arithmetic.envT E (recordEnv A q b n t e Z z)
      (fun i=>if i=0 then .var 4 else if i=1 then .var 5 else .var 6)=terminalStrings M e z Z:=by
    funext i;rcases i with _|_|i <;> rfl
  rw [hn,hs]
  exact ⟨fun h=>(boolRel_one A P _ _ h).mp rfl,fun h=>Or.inl ⟨h,rfl⟩⟩

theorem clockCheck_exact (n t d W:A.α):
    Check A P clockCheckD (clockEnv A n t d W) ↔
      Eval M (clockNums M n t d) (fun _=>W) PaperI.NativeFormula.clockFormula := by
  unfold Check clockCheckD
  rw [checker_graph_eval A P]
  have hn:Arithmetic.envT E (clockEnv A n t d W)
      (fun i=>if i=0 then .add (.var 0) twoT else if i=1 then .var 1 else .var 2)=clockNums M n t d:=by
    funext i
    rcases i with _|_|i
    · change A.add n (twoA A)=A.add n (ATGPaperIIIV0Arith.nv M 2)
      congr 1
      change twoA A=A.add (A.add A.zero (oneA A)) (oneA A)
      rw [zero_add A C0,add_one A C0]; rfl
    · rfl
    · rfl
  have hs:Arithmetic.envT E (clockEnv A n t d W) (fun _=>.var 3)=(fun _=>W):=rfl
  rw [hn,hs]
  exact ⟨fun h=>(boolRel_one A P _ _ h).mp rfl,fun h=>Or.inl ⟨h,rfl⟩⟩

theorem markCheck_exact (z:A.α):
    Check A P markCheckD (fun _=>z) ↔ Eval M (fun _=>A.zero) (fun _=>z) markedFormula := by
  unfold Check markCheckD
  rw [checker_graph_eval A P]
  change BoolRel A (oneA A) (Eval M (fun _=>A.zero) (fun _=>z) markedFormula)↔_
  exact ⟨fun h=>(boolRel_one A P _ _ h).mp rfl,fun h=>Or.inl ⟨h,rfl⟩⟩

def NumericSat (z:A.α):Prop:=∃w,Check A P rawCheckD (rawEnv A z w)
def NumericValid (e:A.α):Prop:=∃q b R,Check A P staticCheckD (staticEnv A q b e R)
def NumericTerminal (v:Bool) (e z d:A.α):Prop:=
  ∃t q b n Z W,Check A P (terminalCheckD v) (recordEnv A q b n t e Z z)∧
                  Check A P clockCheckD (clockEnv A n t d W)

theorem numeric_sat_exact (z:A.α):NumericSat A P z↔OrdinarySatI M z:=by
  unfold NumericSat OrdinarySatI
  simp only [rawCheck_exact A P]
  rfl

theorem numeric_valid_exact (e:A.α):NumericValid A P e↔ValidDecCodeI M e:=by
  unfold NumericValid ValidDecCodeI
  simp only [staticCheck_exact A P]
  rfl

theorem numeric_terminal_exact (v:Bool) (e z d:A.α):NumericTerminal A P v e z d↔ClockedTerminalI M v e z d:=by
  unfold NumericTerminal ClockedTerminalI
  simp only [terminalCheck_exact A P,clockCheck_exact A P]
  rfl

-- This failure predicate uses independently compiled arithmetic scan
-- checks for the historical native fields. It is *not* claimed itself PR:
-- existential unbounded witnesses still need a verified finite bound.
def NumericBad (e d z:A.α):Prop :=
  Check A P markCheckD (fun _=>z) ∧
  ¬((NumericTerminal A P true e z d∧NumericSat A P z)∨
    (NumericTerminal A P false e z d∧¬NumericSat A P z))

def NumericD : Prop :=
  ∃e d,leP A (oneA A) d∧NumericValid A P e∧∀z,¬NumericBad A P e d z

theorem numericD_exact (ρ:A.Env):feval A ρ PA_TDec ↔ NumericD A P := by
  classical
  rw [ATG.PAResearch.L2533.actual_named_PA_semantics A P]
  unfold OrdinaryTDecI NumericD NumericBad
  simp only [numeric_valid_exact A P,numeric_terminal_exact A P,numeric_sat_exact A P,
    markCheck_exact A P,ATG.PAResearch.L2533.actual_marker_sem A P]
  constructor
  · rintro ⟨e,d,hd,he,h⟩
    exact ⟨e,d,hd,he,fun z hn=>hn.2 (h z hn.1)⟩
  · rintro ⟨e,d,hd,he,h⟩
    refine ⟨e,d,hd,he,?_⟩
    intro z hz
    exact Classical.byContradiction (fun hn=>h z ⟨hz,hn⟩)

#print axioms rawCheck_exact
#print axioms staticCheck_exact
#print axioms terminalCheck_exact
#print axioms clockCheck_exact
#print axioms numericD_exact
end ATG.PAResearch.L2573

-- EXACT SOURCE EXCEPT DECLARATIONS ALREADY CHECKED: research/atg/continuation/C2569_C2576/L2573/RawBound2573.lean
namespace ATG.PAResearch.L2573
set_option maxHeartbeats 1500000
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525
open ATG.TwoSorted
open PaperI.OrdinaryVerifier PaperI.ActualDecisionSyntax PaperI.PrefixVerifier
open PaperI.NativeFormula
variable (A:Arithmetic) (P:ModelsPA A)
local notation "C0" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

-- Direct extraction from the literal bounded verifier: assignment length
-- is cap+2 with cap≤token count≤marked input length. No parser soundness
-- or pre-assumed V0 model is used.
theorem global_assignment_bound (ν:NEnv M) (s:SEnv M)
    (h:Eval M ν s globalVerifierNFormula):
    leP A ((M).length (s 1)) (A.succ (A.succ (ν 0))) := by
  obtain ⟨cap,hcap,hrest⟩:=h.2.2.2
  have he: (M).length (s 1)=A.add (A.add cap (oneA A)) (oneA A):=hrest.1
  rw [add_one A C0,add_one A C0] at he
  rw [he]
  have hstep:leP A (A.succ cap) (A.succ (ν 0)):=
    (succ_le_lt A C0 _ _).mpr ((lt_succ_le A C0 _ _).mpr hcap)
  exact (succ_le_lt A C0 _ _).mpr ((lt_succ_le A C0 _ _).mpr hstep)

theorem raw_assignment_bound (ν:NEnv M) (z w:A.α)
    (h:Eval M ν (rawInputs M z w) actualRawVerifierFormula) :
    leP A ((M).length w) (A.succ (A.succ ((M).length z))) := by
  obtain ⟨N,hN,h⟩:=h
  rw [eval_appP] at h
  have hh:=global_assignment_bound A P _ _ h
  change leP A ((M).length w) (A.succ (A.succ N)) at hh
  have hstep:leP A (A.succ N) (A.succ ((M).length z)):=
    (succ_le_lt A C0 _ _).mpr ((lt_succ_le A C0 _ _).mpr hN)
  exact le_trans A C0 _ _ _ hh ((succ_le_lt A C0 _ _).mpr ((lt_succ_le A C0 _ _).mpr hstep))

theorem ordinary_assignment_bound (z w:A.α)
    (h:Eval M (fun _=>A.zero) (rawInputs M z w) ordinaryRawVerifierFormula):
    leP A ((M).length w) (A.succ (A.succ ((M).length z))) := by
  rcases h with h|h
  · exact raw_assignment_bound A P _ _ _ h
  · have h1:(M).length w=oneA A:=h.2.2.1
    rw [h1]
    exact (succ_le_lt A C0 _ _).mpr (succ_pos A C0 _)

theorem numeric_sat_bounded (z:A.α):NumericSat A P z ↔
    ∃ w,leP A ((M).length w) (A.succ (A.succ ((M).length z)))∧Check A P rawCheckD (rawEnv A z w) := by
  unfold NumericSat
  constructor
  · rintro ⟨w,h⟩
    have hr:Eval M (fun _=>A.zero) (rawInputs M z w) ordinaryRawVerifierFormula:=
      (rawCheck_exact A P z w).mp h
    exact ⟨w,ordinary_assignment_bound A P z w hr,h⟩
  · rintro ⟨w,_,h⟩;exact ⟨w,h⟩

#print axioms ordinary_assignment_bound
#print axioms numeric_sat_bounded
end ATG.PAResearch.L2573

-- EXACT SOURCE EXCEPT DECLARATIONS ALREADY CHECKED: research/atg/continuation/C2577_C2584/L2581/NumericLength2581.lean
namespace ATG.PAResearch.L2581
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549 ATG.PAResearch.L2573
open Arithmetic (feval beta push)
variable (A:Arithmetic) (P:ModelsPA A)
local notation "C0" => core_of_literal_PA A P
local notation "E" => expanded A C0
local notation "H" => expanded_base A C0
local notation "Q" => expanded_half A C0
local notation "I" => expanded_induction A C0
local notation "B" => expanded_beta A C0
local notation "L" => expanded_length_laws A C0
local notation "M" => actual_PA_words A P

theorem half_lt_double (x y:A.α):
    ltP A x (A.mul (twoA A) y)↔ltP A ((Q).half x) y := by
  have hg:=intended_div_graph A C0 x (twoA A) (succ_pos A C0 _)
  have he:x=A.add (A.mul (twoA A) ((Q).half x)) ((E).rem x (twoA A)):=hg.1
  have hr:ltP A ((E).rem x (twoA A)) (twoA A):=hg.2
  constructor
  · intro hx
    by_contra hn
    have hle:=not_lt_le A C0 _ _ hn
    have hm:=mul_mono_left A C0 _ _ (twoA A) hle
    have hx':leP A (A.mul (twoA A) ((Q).half x)) x:=by
      have hh:=add_ge_left A (A.mul (twoA A) ((Q).half x)) ((E).rem x (twoA A))
      exact (congrArg (leP A (A.mul (twoA A) ((Q).half x))) he.symm) ▸ hh
    exact lt_not_le A C0 _ _ hx (le_trans A C0 _ _ _ hm hx')
  · intro hq
    have hle:leP A (A.succ ((Q).half x)) y:=(succ_le_lt A C0 _ _).mpr hq
    have hm:=mul_mono_left A C0 _ _ (twoA A) hle
    have ht:=add_lt_mono_left A C0 _ _ (A.mul (twoA A) ((Q).half x)) hr
    rw [←he,←(C0).mulS] at ht
    exact lt_le_trans A C0 _ _ _ ht hm

-- Literal PA invariant quantifies all numerical x and exponent outputs y.
def powLenD : DFormula :=
  .all (.all (.imp (powAt twoT (.var 2) (.var 0))
    (ATG.PAResearch.L2549.iffD (dlt (.var 1) (.var 0)) (divAt (.var 1) (.var 2) .zero))))

theorem powLenD_eval (k:A.α) (ρ:A.Env):
    feval E (push k ρ) powLenD ↔
      ∀x y,PowGraph A P (twoA A) k y→(ltP A x y↔divRel E Q x k A.zero) := by
  unfold powLenD
  change (∀x y,feval E (push y (push x (push k ρ))) (powAt _ _ _)→
    feval E (push y (push x (push k ρ))) (ATG.PAResearch.L2549.iffD _ _))↔_
  have hpow (x y:A.α):feval E (push y (push x (push k ρ))) (powAt twoT (.var 2) (.var 0))↔
      PowGraph A P (twoA A) k y:=by
    rw [feval_expanded A C0,powAt_eval A P]
    rfl
  have hiff (x y:A.α):feval E (push y (push x (push k ρ))) (ATG.PAResearch.L2549.iffD (dlt (.var 1) (.var 0)) (divAt (.var 1) (.var 2) .zero))↔
      (ltP A x y↔divRel E Q x k A.zero):=by
    unfold ATG.PAResearch.L2549.iffD
    rw [Arithmetic.dand_eval]
    change ((feval E _ (dlt _ _)→feval E _ (divAt _ _ _))∧
      (feval E _ (divAt _ _ _)→feval E _ (dlt _ _)))↔_
    rw [Arithmetic.dlt_eval E H,divAt_eval A P]
    exact ⟨fun h=>⟨h.1,h.2⟩,fun h=>⟨h.mp,h.mpr⟩⟩
  simp only [hpow,hiff]
  rfl

theorem numeric_lt_power_iff (x k y:A.α) (hp:PowGraph A P (twoA A) k y):
    ltP A x y↔divRel E Q x k A.zero := by
  let ρ:A.Env:=fun _=>A.zero
  have hb:feval E (push A.zero ρ) powLenD := by
    apply (powLenD_eval A P _ _).mpr
    intro x y hp
    rw [power_zero_graph A P _ _ hp,div_at_zero A P]
    change ltP A x (A.succ A.zero)↔A.zero=x
    constructor
    · intro h
      rcases (lt_succ_cases A C0 _ _).mp h with hh|hh
      · exact False.elim (not_lt_zero A C0 _ hh)
      · exact hh.symm
    · intro h
      rw [←h]
      exact succ_pos A C0 _
  have hs (k:A.α) (hk:feval E (push k ρ) powLenD):feval E (push (A.succ k) ρ) powLenD:=by
    apply (powLenD_eval A P _ _).mpr
    intro x y hp
    obtain ⟨u,hu,he⟩:=power_next_graph A P _ _ _ hp
    rw [he,half_lt_double A P,half_shift A P]
    exact (powLenD_eval A P _ _).mp hk _ _ hu
  exact (powLenD_eval A P _ _).mp (I powLenD ρ hb hs k) x y hp

theorem length_le_div_zero (x k:A.α) (h:leP A ((M).length x) k):
    divRel E Q x k A.zero := by
  by_cases hx:x=A.zero
  · subst x
    obtain ⟨y,a,c,ha,hy⟩:=div_internal_total E H B I Q A.zero k
    exact ⟨a,c,ha,(div_zero_all E H I Q L k a c ha k (ATG.PAResearch.L2525.le_refl A C0 _)).symm⟩
  · obtain ⟨i,hi⟩:=highest_internal_exists E H B I Q L x hx
    have hlen:A.succ i=(M).length x:=(actualWordGraphs E H B I Q L).len_exact _ _ |>.mp (Or.inr ⟨i,rfl,hi⟩)
    have hik:ltP A i k:=(succ_le_lt A C0 _ _).mp (hlen.symm ▸ h)
    obtain ⟨a,c,ha,hend⟩:=hi
    obtain ⟨y,r,s,hr,hy⟩:=div_internal_total E H B I Q x k
    have hsame:=histories_unique E H I i a c r s (fun _ q=>(Q).half q)
      (ha.1.trans hr.1.symm) ha.2 (fun j hj=>hr.2 j (lt_trans A C0 _ _ _ hj hik)) i
      (ATG.PAResearch.L2525.le_refl A C0 _)
    have hone:beta E r s i=oneA A:=hsame.symm.trans hend.symm
    exact ⟨r,s,hr,(div_zero_after_one E H I Q L x k i r s hr hone k (ATG.PAResearch.L2525.le_refl A C0 _) hik).symm⟩

theorem length_numeric_bound (x k y:A.α) (hp:PowGraph A P (twoA A) k y)
    (h:leP A ((M).length x) k):ltP A x y :=
  (numeric_lt_power_iff A P _ _ _ hp).mpr (length_le_div_zero A P _ _ h)

-- Complete finite numerical bound on the actual assignment search.
theorem numeric_sat_finite (z:A.α):
    NumericSat A P z ↔ ∃y,PowGraph A P (twoA A) (A.succ (A.succ ((M).length z))) y ∧
      ∃w,ltP A w y∧Check A P rawCheckD (rawEnv A z w) := by
  constructor
  · intro hs
    obtain ⟨w,hlen,hw⟩:=(numeric_sat_bounded A P z).mp hs
    obtain ⟨y,hg,_⟩:=pow_graph_total_unique A P (twoA A) (A.succ (A.succ ((M).length z)))
    exact ⟨y,hg,w,length_numeric_bound A P _ _ _ hg hlen,hw⟩
  · rintro ⟨_,_,w,_,h⟩
    exact ⟨w,h⟩

#print axioms half_lt_double
#print axioms numeric_lt_power_iff
#print axioms length_numeric_bound
#print axioms numeric_sat_finite
end ATG.PAResearch.L2581

-- EXACT SOURCE EXCEPT DECLARATIONS ALREADY CHECKED: research/atg/continuation/C2577_C2584/L2581/RecordBounds2581.lean
namespace ATG.PAResearch.L2581
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525
open ATG.TwoSorted
open PaperI.OrdinaryVerifier PaperI.ActualDecisionSyntax
open PaperI.RankFormula PaperI.NativeFormula PaperI.Native
open ATGPaperIIIV0Arith
variable (A:Arithmetic) (P:ModelsPA A)
local notation "C0" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

-- Standard numeral interpreted by the actual PA operations.
noncomputable def num (k:Nat):A.α := nv M k

theorem num_succ (k:Nat):num A P (k+1)=A.succ (num A P k) := by
  change A.add (num A P k) (oneA A)=_
  exact add_one A C0 _

theorem num_two : num A P 2=twoA A := by
  rw [num_succ,num_succ]
  rfl

theorem num_positive (k:Nat) (hk:0<k):leP A (oneA A) (num A P k) := by
  cases k with
  | zero=>omega
  | succ k=>rw [num_succ];exact (succ_le_lt A C0 _ _).mpr (succ_pos A C0 _)

include P in
theorem add_mono₂ (a b c d:A.α) (h:leP A a b) (h':leP A c d):
    leP A (A.add a c) (A.add b d) := by
  have h1:=add_mono_left A C0 _ _ c h
  rw [add_comm A C0 c a,add_comm A C0 c b] at h1
  exact le_trans A C0 _ _ _ h1 (add_mono_left A C0 _ _ b h')

include P in
theorem mul_mono₂ (a b c d:A.α) (h:leP A a b) (h':leP A c d):
    leP A (A.mul a c) (A.mul b d) := by
  have h1:=mul_mono_left A C0 _ _ c h
  rw [mul_comm A C0 c a,mul_comm A C0 c b] at h1
  exact le_trans A C0 _ _ _ h1 (mul_mono_left A C0 _ _ b h')

include P in
theorem succ_mono (a b:A.α) (h:leP A a b):leP A (A.succ a) (A.succ b):=
  (succ_le_lt A C0 _ _).mpr ((lt_succ_le A C0 _ _).mpr h)

-- Explicit numerical sizes of the actual native decision format.
noncomputable def codeSize (q b:A.α):A.α :=
  A.succ (A.add (A.succ q) (A.mul (A.mul q (num A P (scans .decision)))
    (A.add b (num A P (2*fields .decision)))))

noncomputable def traceRowSize (q n t:A.α):A.α :=
  A.add (A.add (A.add (A.add q (num A P 2)) (A.add n (num A P 2)))
    (A.mul (num A P (tapes .decision)) (A.succ t))) (A.mul (num A P (2*tapes .decision)) (A.succ t))

noncomputable def traceSize (q b n t:A.α):A.α :=
  A.succ (A.add (A.mul (A.add q (num A P 2)) b) (A.mul (A.succ t) (traceRowSize A P q n t)))

theorem actual_static_dimensions (q b e Z:A.α)
    (h:Eval M (fun i=>if i=0 then q else b) (fun i=>if i=0 then e else Z) (staticFormula .decision)):
    leP A (oneA A) q ∧ (M).length e=codeSize A P q b := by
  have hq:leP A (oneA A) q:=h.2.1
  have hlen:=h.2.2.1
  refine ⟨hq,?_⟩
  -- Literal fullCodeFormula includes exact marked unary header + row stride.
  change (M).length e=A.add (A.add (A.add q (oneA A))
    (A.mul (A.mul q (num A P (scans .decision))) (A.add b (num A P (2*fields .decision))))) (oneA A) at hlen
  unfold codeSize
  rwa [add_one A C0,add_one A C0] at hlen

theorem actual_code_parameter_bounds (q b e Z:A.α)
    (h:Eval M (fun i=>if i=0 then q else b) (fun i=>if i=0 then e else Z) (staticFormula .decision)):
    leP A q ((M).length e)∧leP A b ((M).length e) := by
  obtain ⟨hq,hlen⟩:=actual_static_dimensions A P _ _ _ _ h
  rw [hlen]
  let c:=A.mul q (num A P (scans .decision))
  let stride:=A.add b (num A P (2*fields .decision))
  let area:=A.add (A.succ q) (A.mul c stride)
  have hlast:leP A area (A.succ area):=lt_le A _ _ (lt_self_succ A C0 _)
  have hq0:leP A q (A.succ q):=lt_le A _ _ (lt_self_succ A C0 _)
  refine ⟨le_trans A C0 _ _ _ hq0 (le_trans A C0 _ _ _ (add_ge_left A _ _) hlast),?_⟩
  have hc:leP A (oneA A) c:=by
    have hm:=mul_mono₂ A P _ _ _ _ hq (num_positive A P _ (by decide : 0<scans .decision))
    change leP A (A.mul (oneA A) (oneA A)) c at hm
    rw [one_mul A C0] at hm
    exact hm
  have hs:leP A b stride:=add_ge_left A _ _
  have hmul:leP A stride (A.mul c stride):=by
    have h:=mul_mono₂ A P _ _ _ _ hc (ATG.PAResearch.L2525.le_refl A C0 stride)
    rw [one_mul A C0] at h;exact h
  exact le_trans A C0 _ _ _ hs (le_trans A C0 _ _ _ hmul (le_trans A C0 _ _ _ (add_ge_right A C0 _ _) hlast))

theorem actual_terminal_dimensions (v:Bool) (q b n t e Z z:A.α)
    (h:Eval M (terminalNums M q b n t) (terminalStrings M e z Z) (PaperI.TerminalFormula.firstRecord v)):
    leP A q ((M).length e)∧leP A b ((M).length e)∧
      (M).length z=A.succ n∧(M).length Z=traceSize A P q b n t := by
  have hstatic:Eval M (fun i=>if i=0 then q else b)
      (fun i=>if i=0 then e else Z) (staticFormula .decision) := by
    -- staticFormula has no free numeric variables beyond 0,1.
    apply (formula_local (staticFormula .decision) (staticFormula_scoped .decision)
      (n:=terminalNums M q b n t) (n':=fun i=>if i=0 then q else b)
      (s:=terminalStrings M e z Z) (s':=fun i=>if i=0 then e else Z) ?_ ?_).mp h.1.1
    · intro i hi;rcases i with _|_|i <;> first | rfl | omega
    · intro i hi;rcases i with _|_|i <;> first | rfl | omega
  obtain ⟨hq,hb⟩:=actual_code_parameter_bounds A P _ _ _ _ hstatic
  have hin: (M).length z=A.add n (oneA A):=h.1.2.1
  have htrace:=h.1.2.2.2.1
  refine ⟨hq,hb,by rwa [add_one A C0] at hin,?_⟩
  change (M).length Z=A.add (A.add (A.mul (A.add q (num A P 2)) b)
      (A.mul (A.add t (oneA A)) (A.add
        (A.add (A.add (A.add (A.add q (num A P 2)) (A.add n (num A P 2)))
          (A.mul (num A P (tapes .decision)) (A.add t (oneA A))))
          (A.mul (num A P (2*tapes .decision)) (A.add t (oneA A))))
        A.zero))) (oneA A) at htrace
  unfold traceSize traceRowSize
  rwa [(C0).add0,add_one A C0,add_one A C0] at htrace

theorem traceSize_mono (q Q b B n N t T:A.α)
    (hq:leP A q Q)(hb:leP A b B)(hn:leP A n N)(ht:leP A t T):
    leP A (traceSize A P q b n t) (traceSize A P Q B N T) := by
  unfold traceSize traceRowSize
  apply succ_mono A P
  apply add_mono₂ A P
  · apply mul_mono₂ A P
    · exact add_mono₂ A P _ _ _ _ hq (ATG.PAResearch.L2525.le_refl A C0 _)
    · exact hb
  · apply mul_mono₂ A P
    · exact succ_mono A P _ _ ht
    · apply add_mono₂ A P
      · apply add_mono₂ A P
        · exact add_mono₂ A P _ _ _ _
            (add_mono₂ A P _ _ _ _ hq (ATG.PAResearch.L2525.le_refl A C0 _))
            (add_mono₂ A P _ _ _ _ hn (ATG.PAResearch.L2525.le_refl A C0 _))
        · exact mul_mono₂ A P _ _ _ _ (ATG.PAResearch.L2525.le_refl A C0 _) (succ_mono A P _ _ ht)
      · exact mul_mono₂ A P _ _ _ _ (ATG.PAResearch.L2525.le_refl A C0 _) (succ_mono A P _ _ ht)

#print axioms actual_code_parameter_bounds
#print axioms actual_terminal_dimensions
#print axioms traceSize_mono
end ATG.PAResearch.L2581

-- EXACT SOURCE EXCEPT DECLARATIONS ALREADY CHECKED: research/atg/continuation/C2577_C2584/L2581/TerminalFinite2581.lean
namespace ATG.PAResearch.L2581
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549 ATG.PAResearch.L2573
open ATG.TwoSorted
open PaperI.OrdinaryVerifier PaperI.ActualDecisionSyntax
open Arithmetic (feval)
variable (A:Arithmetic) (P:ModelsPA A)
local notation "C0" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C0

-- All remaining actual native decision witnesses are numerically bounded.
-- Fixed n is the actual marked input's length minus one; T is the
-- independently encoded time bound (n+2)^d; Y bounds all trace integers.
def TerminalFinite (v:Bool) (e z d:A.α):Prop :=
  ∃n T Y:A.α,(M).length z=A.succ n∧
    PowGraph A P (A.add n (twoA A)) d T∧
    PowGraph A P (twoA A) (traceSize A P ((M).length e) ((M).length e) n T) Y∧
    ∃q b t Z:A.α,leP A q ((M).length e)∧leP A b ((M).length e)∧
      leP A t T∧ltP A Z Y∧Check A P (terminalCheckD v) (recordEnv A q b n t e Z z)

theorem terminal_finite_exact (v:Bool) (e z d:A.α):
    NumericTerminal A P v e z d↔TerminalFinite A P v e z d := by
  rw [numeric_terminal_exact A P,actual_terminal_iff_power A P]
  constructor
  · rintro ⟨t,q,b,n,Z,hrec,T,hpow,ht⟩
    obtain ⟨hq,hb,hn,hz⟩:=actual_terminal_dimensions A P v q b n t e Z z hrec
    let U:=traceSize A P ((M).length e) ((M).length e) n T
    obtain ⟨Y,hY,_⟩:=pow_graph_total_unique A P (twoA A) U
    have hlen:leP A ((M).length Z) U:=by
      rw [hz]
      exact traceSize_mono A P _ _ _ _ _ _ _ _ hq hb (ATG.PAResearch.L2525.le_refl A C0 _) ht
    exact ⟨n,T,Y,hn,hpow,hY,q,b,t,Z,hq,hb,ht,
      length_numeric_bound A P _ _ _ hY hlen,(terminalCheck_exact A P _ _ _ _ _ _ _ _).mpr hrec⟩
  · rintro ⟨n,T,Y,_,hpow,_,q,b,t,Z,_,_,ht,_,hcheck⟩
    exact ⟨t,q,b,n,Z,(terminalCheck_exact A P _ _ _ _ _ _ _ _).mp hcheck,T,hpow,ht⟩

theorem numeric_terminal_invalid_input (v:Bool) (e z d:A.α) (hz:z=A.zero): ¬NumericTerminal A P v e z d := by
  intro h
  obtain ⟨n,T,Y,hzn,_,_,_⟩:=(terminal_finite_exact A P _ _ _ _).mp h
  subst z
  have hlen:(M).length A.zero=A.zero:=
    ((actualWordGraphs E (expanded_base A C0) (expanded_beta A C0) (expanded_induction A C0) (expanded_half A C0)
      (expanded_length_laws A C0)).len_exact _ _ |>.mp (Or.inl ⟨rfl,rfl⟩)).symm
  rw [hlen] at hzn
  exact (C0).noZero n hzn.symm

theorem numeric_terminal_implies_valid (v:Bool) (e z d:A.α) (h:NumericTerminal A P v e z d):
    NumericValid A P e := by
  obtain ⟨t,q,b,n,Z,W,hrec,_⟩:=(numeric_terminal_exact A P _ _ _ _).mp h
  apply (numeric_valid_exact A P _).mpr
  refine ⟨q,b,Z,?_⟩
  apply (formula_local (PaperI.RankFormula.staticFormula .decision)
      (PaperI.RankFormula.staticFormula_scoped .decision)
      (n:=terminalNums M q b n t) (n':=fun i=>if i=0 then q else b)
      (s:=terminalStrings M e z Z) (s':=fun i=>if i=0 then e else Z) ?_ ?_).mp hrec.1.1
  · intro i hi;rcases i with _|_|i <;> first | rfl | omega
  · intro i hi;rcases i with _|_|i <;> first | rfl | omega

-- A decider total on every actual marked input automatically supplies a
-- static code witness. Thus no extra unbounded static rank search is
-- needed in the universal no-Bad formulation.
theorem numericD_no_separate_valid :
    NumericD A P ↔ ∃e d:A.α,leP A (oneA A) d∧∀z,¬NumericBad A P e d z := by
  unfold NumericD
  constructor
  · rintro ⟨e,d,hd,_,h⟩;exact ⟨e,d,hd,h⟩
  · rintro ⟨e,d,hd,h⟩
    refine ⟨e,d,hd,?_,h⟩
    have hz:Check A P markCheckD (fun _=>oneA A) := by
      rw [markCheck_exact A P,actual_marker_sem A P,actual_marked_nonzero A P]
      exact (C0).noZero A.zero
    have hgood:(NumericTerminal A P true e (oneA A) d∧NumericSat A P (oneA A))∨
        (NumericTerminal A P false e (oneA A) d∧¬NumericSat A P (oneA A)) :=
      Classical.byContradiction (fun hn=>h (oneA A) ⟨hz,hn⟩)
    rcases hgood with ⟨ht,_⟩|⟨ht,_⟩ <;> exact numeric_terminal_implies_valid A P _ _ _ _ ht

#print axioms terminal_finite_exact
#print axioms numeric_terminal_invalid_input
#print axioms numericD_no_separate_valid
end ATG.PAResearch.L2581

-- EXACT SOURCE EXCEPT DECLARATIONS ALREADY CHECKED: research/atg/continuation/C2577_C2584/L2581/SatScan2581.lean
namespace ATG.PAResearch.L2581
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549 ATG.PAResearch.L2573
open Arithmetic (feval push)
variable (A:Arithmetic) (P:ModelsPA A)
local notation "C0" => core_of_literal_PA A P
local notation "E" => expanded A C0
local notation "H" => expanded_base A C0
local notation "Q" => expanded_half A C0
local notation "M" => actual_PA_words A P
local notation "G" => actualWordGraphs E H (expanded_beta A C0) (expanded_induction A C0) Q (expanded_length_laws A C0)

-- Output, candidate assignment, marked input. The actual compiled raw
-- verifier used to check that candidate, not an abstract SAT oracle.
def rawScanMap : TS
  | 0=>.var 0
  | 1=>.var 2
  | _=>.var 1

def rawScanChild : DFormula := substF rawScanMap rawCheckD

theorem raw_graph_bool (z w v:A.α):
    feval E (push v (rawEnv A z w)) rawCheckD ↔ BoolRel A v (Check A P rawCheckD (rawEnv A z w)) := by
  unfold Check rawCheckD
  rw [checker_graph_eval A P,checker_graph_eval A P]
  exact boolRel_congr A _ (by
    constructor
    · intro h;exact Or.inl ⟨h,rfl⟩
    · rintro (⟨h,_⟩|⟨_,h⟩)
      · exact h
      · exact False.elim ((C0).noZero A.zero h))

theorem rawScanChild_eval (z w v:A.α):
    feval E (push v (push w (fun _=>z))) rawScanChild ↔ BoolRel A v (Check A P rawCheckD (rawEnv A z w)) := by
  unfold rawScanChild
  rw [Arithmetic.substF_eval]
  have he:Arithmetic.envT E (push v (push w (fun _=>z))) rawScanMap=push v (rawEnv A z w):=by
    funext i;rcases i with _|_|i <;> rfl
  rw [he]
  exact raw_graph_bool A P _ _ _

-- Free output0,input1. Bind length L and numerical bound y=2^(L+2).
-- After L,y: y0,L1,out2,z3. Scan child at every w<y.
def satScanMap : TS
  | 0=>.var 2
  | 1=>.var 0
  | _=>.var 3

def satScanD : DFormula :=
  .ex (.ex (dand (dand (lenD (.var 3) (.var 1))
    (powAt twoT (.succ (.succ (.var 1))) (.var 0)))
    (substF satScanMap (scanGraphD rawScanChild))))

theorem satScanD_eval (z v:A.α):
    feval E (push v (fun _=>z)) satScanD↔BoolRel A v (NumericSat A P z) := by
  unfold satScanD
  change (∃l y,feval E (push y (push l (push v (fun _=>z)))) (dand _ _))↔_
  have he (l y:A.α):Arithmetic.envT E (push y (push l (push v (fun _=>z)))) satScanMap=push v (push y (fun _=>z)) := by
    funext i;rcases i with _|_|i <;> rfl
  have hp (l y:A.α):feval E (push y (push l (push v (fun _=>z))))
      (powAt twoT (.succ (.succ (.var 1))) (.var 0))↔
      PowGraph A P (twoA A) (A.succ (A.succ l)) y:=by
    rw [feval_expanded A C0,powAt_eval A P];rfl
  simp only [Arithmetic.dand_eval,lenD_graph E H Q G,hp,Arithmetic.substF_eval,he]
  have hs (y:A.α):feval E (push v (push y (fun _=>z))) (scanGraphD rawScanChild)↔
      BoolRel A v (∃w,ltP A w y∧Check A P rawCheckD (rawEnv A z w)):=
    scan_bool_eval A P _ _ _ _ _ (rawScanChild_eval A P z)
  constructor
  · rintro ⟨l,y,⟨hl,hpow⟩,hb⟩
    have hl':l=(M).length z:=hl
    subst l
    have hp:PowGraph A P (twoA A) (A.succ (A.succ ((M).length z))) y:=hpow
    have hbool:BoolRel A v (∃w,ltP A w y∧Check A P rawCheckD (rawEnv A z w)):=(hs y).mp hb
    apply (boolRel_congr A _ _).mp hbool
    rw [numeric_sat_finite A P]
    constructor
    · intro h;exact ⟨y,hp,h⟩
    · rintro ⟨u,hu,h⟩
      obtain ⟨w,hw,huniq⟩:=pow_graph_total_unique A P (twoA A) (A.succ (A.succ ((M).length z)))
      have hye:= (huniq _ hp).trans (huniq _ hu).symm
      rwa [←hye] at h
  · intro hb
    obtain ⟨y,hp,hu⟩:=pow_graph_total_unique A P (twoA A) (A.succ (A.succ ((M).length z)))
    refine ⟨(M).length z,y,⟨rfl,hp⟩,?_⟩
    apply (hs y).mpr
    apply (boolRel_congr A _ _).mp hb
    rw [numeric_sat_finite A P]
    constructor
    · rintro ⟨u,hu',h⟩
      rwa [hu u hu'] at h
    · intro h;exact ⟨y,hp,h⟩

theorem satScan_total_unique (z:A.α):
    ∃v,feval E (push v (fun _=>z)) satScanD ∧
      ∀w,feval E (push w (fun _=>z)) satScanD→w=v := by
  obtain ⟨v,hv⟩:=boolRel_total A (NumericSat A P z)
  exact ⟨v,(satScanD_eval A P _ _).mpr hv,fun w hw=>boolRel_unique A _ _ _ ((satScanD_eval A P _ _).mp hw) hv⟩

#print axioms satScanD_eval
#print axioms satScan_total_unique
end ATG.PAResearch.L2581

-- EXACT SOURCE EXCEPT DECLARATIONS ALREADY CHECKED: research/atg/continuation/C2577_C2584/L2581/TerminalScan2581.lean
namespace ATG.PAResearch.L2581
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549 ATG.PAResearch.L2573
open Arithmetic (feval push teval)
open ATG.TwoSorted
open PaperI.Native
variable (A:Arithmetic) (P:ModelsPA A)
local notation "C0" => core_of_literal_PA A P
local notation "E" => expanded A C0
local notation "H" => expanded_base A C0
local notation "M" => actual_PA_words A P

def scanAtMap (o count:PATerm) (params:TS):TS
  | 0=>o
  | 1=>count
  | j+2=>params j

def scanAt (f:DFormula) (o count:PATerm) (params:TS):DFormula:=
  substF (scanAtMap o count params) (scanGraphD f)

theorem scanAt_eval (ρ:A.Env) (f:DFormula) (o count:PATerm) (params:TS) (p:A.α→Prop)
    (spec:∀i v,feval E (Arithmetic.push v (Arithmetic.push i (Arithmetic.envT E ρ params))) f↔BoolRel A v (p i)):
    feval E ρ (scanAt f o count params)↔BoolRel A (teval E ρ o) (∃i,ltP A i (teval E ρ count)∧p i) := by
  unfold scanAt
  rw [Arithmetic.substF_eval]
  have he:Arithmetic.envT E ρ (scanAtMap o count params)=Arithmetic.push (teval E ρ o) (Arithmetic.push (teval E ρ count) (Arithmetic.envT E ρ params)):=by
    funext i;rcases i with _|_|i <;> rfl
  rw [he]
  exact scan_bool_eval A P f _ _ _ p spec

def termScanPerm : TS
  | 0=>.var 0
  | 1=>.var 4
  | 2=>.var 3
  | 3=>.var 5
  | 4=>.var 2
  | 5=>.var 6
  | 6=>.var 1
  | _=>.var 7

def termScanChild (v:Bool):DFormula:=substF termScanPerm (terminalCheckD v)

def terminalCell (v:Bool) (e z n q b t Z:A.α):Prop :=
  Check A P (terminalCheckD v) (recordEnv A q b n t e Z z)

theorem terminal_graph_bool (v:Bool) (o q b n t e Z z:A.α):
    feval E (Arithmetic.push o (recordEnv A q b n t e Z z)) (terminalCheckD v) ↔
      BoolRel A o (terminalCell A P v e z n q b t Z) := by
  unfold terminalCell Check terminalCheckD
  rw [checker_graph_eval A P,checker_graph_eval A P]
  exact boolRel_congr A _ (by
    constructor
    · intro h;exact Or.inl ⟨h,rfl⟩
    · rintro (⟨h,_⟩|⟨_,h⟩)
      · exact h
      · exact False.elim ((C0).noZero A.zero h))

theorem termScanChild_eval (v:Bool) (ρ:A.Env):
    feval E ρ (termScanChild v) ↔BoolRel A (ρ 0) (terminalCell A P v (ρ 6) (ρ 7) (ρ 5) (ρ 4) (ρ 3) (ρ 2) (ρ 1)) := by
  unfold termScanChild
  rw [Arithmetic.substF_eval]
  have he:Arithmetic.envT E ρ termScanPerm=Arithmetic.push (ρ 0) (recordEnv A (ρ 4) (ρ 3) (ρ 5) (ρ 2) (ρ 6) (ρ 1) (ρ 7)):=by
    funext i;rcases i with _|_|_|_|_|_|_|i <;> rfl
  rw [he]
  exact terminal_graph_bool A P _ _ _ _ _ _ _ _ _

def retainParams : TS := fun i=>.var (i+1)

def scanZ (v:Bool):DFormula:=scanAt (termScanChild v) (.var 0) (.var 9) retainParams
def scanT (v:Bool):DFormula:=scanAt (scanZ v) (.var 0) (.succ (.var 7)) retainParams
def scanB (v:Bool):DFormula:=scanAt (scanT v) (.var 0) (.succ (.var 5)) retainParams
def scanQ (v:Bool):DFormula:=scanAt (scanB v) (.var 0) (.succ (.var 4)) retainParams

theorem scanZ_eval (v:Bool) (ρ:A.Env):
    feval E ρ (scanZ v) ↔
      BoolRel A (ρ 0) (∃Z,ltP A Z (ρ 9)∧terminalCell A P v (ρ 5) (ρ 6) (ρ 4) (ρ 3) (ρ 2) (ρ 1) Z) := by
  unfold scanZ
  exact scanAt_eval A P ρ _ _ _ _ _ (fun i w=>termScanChild_eval A P v _)

theorem scanT_eval (v:Bool) (ρ:A.Env):
    feval E ρ (scanT v) ↔
      BoolRel A (ρ 0) (∃t,leP A t (ρ 7)∧∃Z,ltP A Z (ρ 8)∧terminalCell A P v (ρ 4) (ρ 5) (ρ 3) (ρ 2) (ρ 1) t Z) := by
  unfold scanT
  have he:=scanAt_eval A P ρ (scanZ v) (.var 0) (.succ (.var 7)) retainParams
    (fun t=>∃Z,ltP A Z (ρ 8)∧terminalCell A P v (ρ 4) (ρ 5) (ρ 3) (ρ 2) (ρ 1) t Z)
    (fun i w=>scanZ_eval A P v _)
  change (feval E ρ _↔BoolRel A (ρ 0) (∃t,ltP A t (A.succ (ρ 7))∧_)) at he
  simpa only [lt_succ_le A C0] using he

theorem scanB_eval (v:Bool) (ρ:A.Env):
    feval E ρ (scanB v) ↔
      BoolRel A (ρ 0) (∃b,leP A b (ρ 5)∧∃t,leP A t (ρ 6)∧∃Z,ltP A Z (ρ 7)∧terminalCell A P v (ρ 3) (ρ 4) (ρ 2) (ρ 1) b t Z) := by
  unfold scanB
  have he:=scanAt_eval A P ρ (scanT v) (.var 0) (.succ (.var 5)) retainParams
    (fun b=>∃t,leP A t (ρ 6)∧∃Z,ltP A Z (ρ 7)∧terminalCell A P v (ρ 3) (ρ 4) (ρ 2) (ρ 1) b t Z)
    (fun i w=>scanT_eval A P v _)
  change (feval E ρ _↔BoolRel A (ρ 0) (∃b,ltP A b (A.succ (ρ 5))∧_)) at he
  simpa only [lt_succ_le A C0] using he

theorem scanQ_eval (v:Bool) (ρ:A.Env):
    feval E ρ (scanQ v) ↔
      BoolRel A (ρ 0) (∃q,leP A q (ρ 4)∧∃b,leP A b (ρ 4)∧∃t,leP A t (ρ 5)∧∃Z,ltP A Z (ρ 6)∧terminalCell A P v (ρ 2) (ρ 3) (ρ 1) q b t Z) := by
  unfold scanQ
  have he:=scanAt_eval A P ρ (scanB v) (.var 0) (.succ (.var 4)) retainParams
    (fun q=>∃b,leP A b (ρ 4)∧∃t,leP A t (ρ 5)∧∃Z,ltP A Z (ρ 6)∧terminalCell A P v (ρ 2) (ρ 3) (ρ 1) q b t Z)
    (fun i w=>scanB_eval A P v _)
  change (feval E ρ _↔BoolRel A (ρ 0) (∃q,ltP A q (A.succ (ρ 4))∧_)) at he
  simpa only [lt_succ_le A C0] using he

#print axioms scanAt_eval
#print axioms termScanChild_eval
#print axioms scanQ_eval
end ATG.PAResearch.L2581

-- EXACT SOURCE EXCEPT DECLARATIONS ALREADY CHECKED: research/atg/continuation/C2577_C2584/L2581/TerminalTotal2581.lean
namespace ATG.PAResearch.L2581
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549 ATG.PAResearch.L2573
open Arithmetic (feval push teval)
open PaperI.Native
variable (A:Arithmetic) (P:ModelsPA A)
local notation "C0" => core_of_literal_PA A P
local notation "E" => expanded A C0
local notation "H" => expanded_base A C0
local notation "Q" => expanded_half A C0
local notation "M" => actual_PA_words A P
local notation "G" => actualWordGraphs E H (expanded_beta A C0) (expanded_induction A C0) Q (expanded_length_laws A C0)

def numT : Nat→PATerm
  | 0=>.zero
  | k+1=>.succ (numT k)

theorem numT_eval (ρ:A.Env) (k:Nat):teval E ρ (numT k)=num A P k:=by
  induction k with
  | zero=>rfl
  | succ k ih=>
    change A.succ (teval E ρ (numT k))=num A P (k+1)
    rw [ih,num_succ A P]

def traceSizeT (q b n t:PATerm):PATerm :=
  .succ (.add (.mul (.add q (numT 2)) b)
    (.mul (.succ t)
      (.add (.add (.add (.add q (numT 2)) (.add n (numT 2)))
        (.mul (numT (tapes .decision)) (.succ t))) (.mul (numT (2*tapes .decision)) (.succ t)))))

theorem traceSizeT_eval (ρ:A.Env) (q b n t:PATerm):
    teval E ρ (traceSizeT q b n t)=traceSize A P (teval E ρ q) (teval E ρ b) (teval E ρ n) (teval E ρ t):=by
  unfold traceSizeT traceSize traceRowSize
  simp only [Arithmetic.teval,numT_eval A P]
  rfl

-- If all metadata have their actual uniquely determined values, finite
-- existential scanner is exactly the old terminal predicate.
theorem fixed_scan_terminal (v:Bool) (e z d n l T Y:A.α)
    (hn:(M).length z=A.succ n) (hl:l=(M).length e)
    (hT:PowGraph A P (A.add n (twoA A)) d T)
    (hY:PowGraph A P (twoA A) (traceSize A P l l n T) Y):
    (∃q,leP A q l∧∃b,leP A b l∧∃t,leP A t T∧∃Z,ltP A Z Y∧terminalCell A P v e z n q b t Z)
    ↔ NumericTerminal A P v e z d := by
  rw [terminal_finite_exact A P]
  constructor
  · rintro ⟨q,hq,b,hb,t,ht,Z,hZ,hcell⟩
    subst l
    exact ⟨n,T,Y,hn,hT,hY,q,b,t,Z,hq,hb,ht,hZ,hcell⟩
  · rintro ⟨n',T',Y',hn',hT',hY',q,b,t,Z,hq,hb,ht,hZ,hcell⟩
    have hnn:n'=n :=(C0).inj _ _ (hn'.symm.trans hn)
    subst n'
    obtain ⟨u,hu,huq⟩:=pow_graph_total_unique A P (A.add n (twoA A)) d
    have hTT:T'=T:=(huq _ hT').trans (huq _ hT).symm
    subst T'
    subst l
    obtain ⟨w,hw,hwq⟩:=pow_graph_total_unique A P (twoA A) (traceSize A P ((M).length e) ((M).length e) n T)
    have hYY:Y'=Y:=(hwq _ hY').trans (hwq _ hY).symm
    subst Y'
    exact ⟨q,hq,b,hb,t,ht,Z,hZ,hcell⟩

-- Context output0,e1,z2,d3. Bind n,L,T,U,Y; final context
-- Y0,U1,T2,L3,n4,out5,e6,z7,d8.
def topMap : TS
  | 0=>.var 5
  | 1=>.var 4
  | 2=>.var 6
  | 3=>.var 7
  | 4=>.var 3
  | 5=>.var 2
  | _=>.var 0

def nonzeroTerminalD (v:Bool):DFormula:=
  .ex (.ex (.ex (.ex (.ex (dand
      (dand (dand (lenD (.var 7) (.succ (.var 4))) (lenD (.var 6) (.var 3)))
        (dand (powAt (.add (.var 4) twoT) (.var 8) (.var 2))
          (dand (.eq (.var 1) (traceSizeT (.var 3) (.var 3) (.var 4) (.var 2)))
            (powAt twoT (.var 1) (.var 0)))))
      (substF topMap (scanQ v)))))))

def terminalScanD (v:Bool):DFormula:=
  dor (dand (.eq (.var 2) .zero) (.eq (.var 0) .zero))
      (dand (.neg (.eq (.var 2) .zero)) (nonzeroTerminalD v))

def termInputEnv (o e z d:A.α):A.Env
  | 0=>o
  | 1=>e
  | 2=>z
  | _=>d

theorem nonzeroTerminalD_eval (v:Bool) (o e z d:A.α) (hz:z≠A.zero):
    feval E (termInputEnv A o e z d) (nonzeroTerminalD v)↔BoolRel A o (NumericTerminal A P v e z d) := by
  let ρ:=termInputEnv A o e z d
  unfold nonzeroTerminalD
  change (∃n l T U Y,feval E (push Y (push U (push T (push l (push n ρ))))) (dand _ _))↔_
  have hp (n l T U Y:A.α):feval E (push Y (push U (push T (push l (push n ρ)))))
      (powAt (.add (.var 4) twoT) (.var 8) (.var 2))↔PowGraph A P (A.add n (twoA A)) d T:=by
    rw [feval_expanded A C0,powAt_eval A P];rfl
  have hp' (n l T U Y:A.α):feval E (push Y (push U (push T (push l (push n ρ)))))
      (powAt twoT (.var 1) (.var 0))↔PowGraph A P (twoA A) U Y:=by
    rw [feval_expanded A C0,powAt_eval A P];rfl
  have hscan (n l T U Y:A.α):feval E (push Y (push U (push T (push l (push n ρ)))))
      (substF topMap (scanQ v))↔BoolRel A o
      (∃q,leP A q l∧∃b,leP A b l∧∃t,leP A t T∧∃Z,ltP A Z Y∧terminalCell A P v e z n q b t Z):=by
    rw [Arithmetic.substF_eval,scanQ_eval A P];rfl
  simp only [Arithmetic.dand_eval,lenD_graph E H Q G,hp,hp',hscan]
  change (∃n l T U Y,((A.succ n=(M).length z∧l=(M).length e)∧
    PowGraph A P (A.add n (twoA A)) d T∧_∧PowGraph A P (twoA A) U Y)∧_)↔_
  constructor
  · rintro ⟨n,l,T,U,Y,⟨⟨hn,hl⟩,ht,hu,hy⟩,hb⟩
    change U=teval E (push Y (push U (push T (push l (push n ρ))))) (traceSizeT (.var 3) (.var 3) (.var 4) (.var 2)) at hu
    rw [traceSizeT_eval A P] at hu
    change U=traceSize A P l l n T at hu
    rw [hu] at hy
    exact (boolRel_congr A _ (fixed_scan_terminal A P v e z d n l T Y hn.symm hl ht hy)).mp hb
  · intro hb
    obtain ⟨n,hn⟩:=highest_internal_exists E H (expanded_beta A C0) (expanded_induction A C0) Q (expanded_length_laws A C0) z hz
    have hn':A.succ n=(M).length z:=(G).len_exact _ _ |>.mp (Or.inr ⟨n,rfl,hn⟩)
    obtain ⟨T,hT,_⟩:=pow_graph_total_unique A P (A.add n (twoA A)) d
    let l:=(M).length e
    let U:=traceSize A P l l n T
    obtain ⟨Y,hY,_⟩:=pow_graph_total_unique A P (twoA A) U
    refine ⟨n,l,T,U,Y,⟨⟨hn',rfl⟩,hT,?_,hY⟩,?_⟩
    · change U=teval E (push Y (push U (push T (push l (push n ρ))))) (traceSizeT (.var 3) (.var 3) (.var 4) (.var 2))
      rw [traceSizeT_eval A P]
      rfl
    · exact (boolRel_congr A _ (fixed_scan_terminal A P v e z d n l T Y hn'.symm rfl hT hY)).mpr hb

theorem terminalScanD_eval (v:Bool) (o e z d:A.α):
    feval E (termInputEnv A o e z d) (terminalScanD v)↔BoolRel A o (NumericTerminal A P v e z d) := by
  classical
  unfold terminalScanD
  rw [Arithmetic.dor_eval,Arithmetic.dand_eval,Arithmetic.dand_eval]
  change ((z=A.zero∧o=A.zero)∨(z≠A.zero∧feval E (termInputEnv A o e z d) (nonzeroTerminalD v)))↔_
  by_cases hz:z=A.zero
  · have hn:=numeric_terminal_invalid_input A P v e z d hz
    subst z
    simp [BoolRel,hn]
  · simp only [hz,false_and,ne_eq,not_false_eq_true,true_and,false_or]
    exact nonzeroTerminalD_eval A P _ _ _ _ _ hz

#print axioms traceSizeT_eval
#print axioms terminalScanD_eval
end ATG.PAResearch.L2581

-- EXACT SOURCE EXCEPT DECLARATIONS ALREADY CHECKED: research/atg/continuation/C2577_C2584/L2581/BadGraph2581.lean
namespace ATG.PAResearch.L2581
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549 ATG.PAResearch.L2573
open Arithmetic (feval push teval)
variable (A:Arithmetic) (P:ModelsPA A)
local notation "C0" => core_of_literal_PA A P
local notation "E" => expanded A C0
local notation "M" => actual_PA_words A P

def markMap : TS
  | 0=>.var 3
  | _=>.var 7

def satMap : TS
  | 0=>.var 2
  | _=>.var 7

def termMap (v:Bool):TS
  | 0=>if v then .var 1 else .var 0
  | 1=>.var 5
  | 2=>.var 7
  | _=>.var 6

def bitD1 (i:Nat):DFormula:=.eq (.var i) (.succ .zero)

-- Free output0,e1,d2,z3. Bind marker, SAT, YES-terminal, NO-terminal.
-- After these: no0,yes1,sat2,mark3,out4,e5,d6,z7.
def badD : DFormula :=
  .ex (.ex (.ex (.ex (dand
    (dand (dand (substF markMap markCheckD) (substF satMap satScanD))
      (dand (substF (termMap true) (terminalScanD true)) (substF (termMap false) (terminalScanD false))))
    (boolD (.var 4) (dand (bitD1 3)
      (.neg (dor (dand (bitD1 1) (bitD1 2)) (dand (bitD1 0) (.neg (bitD1 2)))))))))))

def badEnv (o e d z:A.α):A.Env
  | 0=>o
  | 1=>e
  | 2=>d
  | _=>z

theorem markGraph_bool (z v:A.α):
    feval E (push v (fun _=>z)) markCheckD↔BoolRel A v (Check A P markCheckD (fun _=>z)) := by
  unfold Check markCheckD
  rw [checker_graph_eval A P,checker_graph_eval A P]
  exact boolRel_congr A _ (by
    constructor
    · intro h;exact Or.inl ⟨h,rfl⟩
    · rintro (⟨h,_⟩|⟨_,h⟩)
      · exact h
      · exact False.elim ((C0).noZero A.zero h))

theorem badD_eval (o e d z:A.α):
    feval E (badEnv A o e d z) badD ↔ BoolRel A o (NumericBad A P e d z) := by
  let ρ:=badEnv A o e d z
  unfold badD
  change (∃m s y n,feval E (push n (push y (push s (push m ρ)))) (dand _ _))↔_
  have hm (m s y n:A.α):Arithmetic.envT E (push n (push y (push s (push m ρ)))) markMap=push m (fun _=>z):=by
    funext i;cases i <;> rfl
  have hs (m s y n:A.α):Arithmetic.envT E (push n (push y (push s (push m ρ)))) satMap=push s (fun _=>z):=by
    funext i;cases i <;> rfl
  have hy (m s y n:A.α):Arithmetic.envT E (push n (push y (push s (push m ρ)))) (termMap true)=termInputEnv A y e z d:=by
    funext i;rcases i with _|_|_|i <;> rfl
  have hn (m s y n:A.α):Arithmetic.envT E (push n (push y (push s (push m ρ)))) (termMap false)=termInputEnv A n e z d:=by
    funext i;rcases i with _|_|_|i <;> rfl
  simp only [Arithmetic.dand_eval,Arithmetic.substF_eval,hm,hs,hy,hn]
  simp only [boolD_eval A P]
  have hlogic(m s y n:A.α):
      feval E (push n (push y (push s (push m ρ))))
        (dand (bitD1 3) (.neg (dor (dand (bitD1 1) (bitD1 2)) (dand (bitD1 0) (.neg (bitD1 2)))))) ↔
      (m=oneA A∧¬((y=oneA A∧s=oneA A)∨(n=oneA A∧¬s=oneA A))) := by
    rw [Arithmetic.dand_eval]
    change (_∧¬feval E _ (dor _ _))↔_
    rw [Arithmetic.dor_eval,Arithmetic.dand_eval,Arithmetic.dand_eval]
    rfl
  change (∃m s y n,
    ((feval E (push m (fun _=>z)) markCheckD ∧ feval E (push s (fun _=>z)) satScanD)∧
      feval E (termInputEnv A y e z d) (terminalScanD true) ∧ feval E (termInputEnv A n e z d) (terminalScanD false))∧
      BoolRel A o (feval E (push n (push y (push s (push m ρ))))
        (dand (bitD1 3) (.neg (dor (dand (bitD1 1) (bitD1 2)) (dand (bitD1 0) (.neg (bitD1 2))))))))↔_
  simp only [markGraph_bool A P,satScanD_eval A P,terminalScanD_eval A P,hlogic]
  change (∃m s y n,
    ((BoolRel A m (Check A P markCheckD (fun _=>z))∧BoolRel A s (NumericSat A P z))∧
      BoolRel A y (NumericTerminal A P true e z d)∧BoolRel A n (NumericTerminal A P false e z d))∧
      BoolRel A o (m=oneA A∧¬((y=oneA A∧s=oneA A)∨(n=oneA A∧¬s=oneA A))))↔_
  unfold NumericBad
  constructor
  · rintro ⟨m,s,y,n,⟨⟨hm,hs⟩,hy,hn⟩,ho⟩
    rwa [propext (boolRel_one A P _ _ hm),propext (boolRel_one A P _ _ hs),
      propext (boolRel_one A P _ _ hy),propext (boolRel_one A P _ _ hn)] at ho
  · intro ho
    obtain ⟨m,hm⟩:=boolRel_total A (Check A P markCheckD (fun _=>z))
    obtain ⟨s,hs⟩:=boolRel_total A (NumericSat A P z)
    obtain ⟨y,hy⟩:=boolRel_total A (NumericTerminal A P true e z d)
    obtain ⟨n,hn⟩:=boolRel_total A (NumericTerminal A P false e z d)
    refine ⟨m,s,y,n,⟨⟨hm,hs⟩,hy,hn⟩,?_⟩
    rwa [propext (boolRel_one A P _ _ hm),propext (boolRel_one A P _ _ hs),
      propext (boolRel_one A P _ _ hy),propext (boolRel_one A P _ _ hn)]

theorem badD_total_unique (e d z:A.α):
    ∃o,feval E (badEnv A o e d z) badD∧
      ∀ w, feval E (badEnv A w e d z) badD → w = o := by
  obtain ⟨o,h⟩:=boolRel_total A (NumericBad A P e d z)
  exact ⟨o,(badD_eval A P _ _ _ _).mpr h,fun w hw=>boolRel_unique A _ _ _ ((badD_eval A P _ _ _ _).mp hw) h⟩

-- Literal arithmetic sentence with one total deterministic Bad checker.
-- Bind e,d,z; current z0,d1,e2. Map graph output to the constant zero.
def noBadMap : TS
  | 0=>.zero
  | 1=>.var 2
  | 2=>.var 1
  | _=>.var 0

def PA_NoBad : DFormula :=
  .ex (.ex (dand (dle (.succ .zero) (.var 0)) (.all (substF noBadMap badD))))

include P in
theorem actual_PA_noBad_iff (ρ:A.Env):
    feval A ρ PA_TDec↔feval A ρ PA_NoBad := by
  rw [numericD_exact A P,numericD_no_separate_valid A P,←feval_expanded A C0]
  unfold PA_NoBad
  change _↔(∃e d,feval E (push d (push e ρ)) (dand _ _))
  simp only [Arithmetic.dand_eval,Arithmetic.dle_eval E (expanded_base A C0)]
  have he (e d z:A.α):Arithmetic.envT E (push z (push d (push e ρ))) noBadMap=badEnv A A.zero e d z:=by
    funext i;rcases i with _|_|_|i <;> rfl
  constructor
  · rintro ⟨e,d,hd,h⟩
    refine ⟨e,d,hd,?_⟩
    intro z
    rw [Arithmetic.substF_eval,he,badD_eval A P]
    exact Or.inr ⟨h z,rfl⟩
  · rintro ⟨e,d,hd,h⟩
    refine ⟨e,d,hd,?_⟩
    intro z hn
    have h0:=h z
    rw [Arithmetic.substF_eval,he,badD_eval A P] at h0
    rcases h0 with ⟨_,h⟩|⟨h,_⟩
    · exact (C0).noZero A.zero h.symm
    · exact h hn

#print axioms badD_eval
#print axioms badD_total_unique
#print axioms actual_PA_noBad_iff
end ATG.PAResearch.L2581

-- EXACT SOURCE EXCEPT DECLARATIONS ALREADY CHECKED: research/atg/continuation/C2585_C2592/L2589/FirstFailure2589.lean
namespace ATG.PAResearch.L2589
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2573 ATG.PAResearch.L2581
open Arithmetic (feval push)
variable (A:Arithmetic) (P:ModelsPA A)
local notation "C0" => core_of_literal_PA A P
local notation "E" => expanded A C0
local notation "H" => expanded_base A C0

-- Free slots: z,e,d. Actual historical Bad checker, output fixed to one.
def failureMap : TS
  | 0=>.succ .zero
  | 1=>.var 1
  | 2=>.var 2
  | _=>.var 0
def failureD : DFormula := substF failureMap badD

def pairEnv (e d:A.α):A.Env
  | 0=>e
  | _=>d

theorem failure_eval (z e d:A.α):
  feval E (push z (pairEnv A e d)) failureD ↔ NumericBad A P e d z := by
  unfold failureD
  rw [Arithmetic.substF_eval]
  have he:Arithmetic.envT E (push z (pairEnv A e d)) failureMap=badEnv A (oneA A) e d z:=by
    funext i;rcases i with _|_|_|i <;> rfl
  rw [he,badD_eval A P]
  constructor
  · intro h
    exact (boolRel_one A P _ _ h).mp rfl
  · intro h; exact Or.inl ⟨h,rfl⟩

-- Free z,e,d; x binder. No failure strictly before z.
def prefixD : DFormula :=
  dallBelow (.var 0) (.neg (substF (fun i=>if i=0 then .var 0 else .var (i+1)) failureD))

theorem prefix_eval (z e d:A.α):
    feval E (push z (pairEnv A e d)) prefixD ↔
    ∀x,ltP A x z→¬NumericBad A P e d x := by
  unfold prefixD
  rw [Arithmetic.dallBelow_eval E H]
  have he (x:A.α):Arithmetic.envT E (push x (push z (pairEnv A e d)))
       (fun i=>if i=0 then .var 0 else .var (i+1))=push x (pairEnv A e d):=by
    funext i;cases i <;> rfl
  constructor
  · intro h x hx hbad
    have h0:=h x hx
    change ¬feval E _ (substF _ failureD) at h0
    rw [Arithmetic.substF_eval,he] at h0
    exact h0 ((failure_eval A P x e d).mpr hbad)
  · intro h x hx
    change ¬feval E _ (substF _ failureD)
    rw [Arithmetic.substF_eval,he]
    intro hx0
    exact h x hx ((failure_eval A P x e d).mp hx0)

def firstFailureD : DFormula := dand failureD prefixD

theorem firstFailure_eval (z e d:A.α):
    feval E (push z (pairEnv A e d)) firstFailureD ↔
      NumericBad A P e d z∧∀x,ltP A x z→¬NumericBad A P e d x := by
  unfold firstFailureD
  rw [Arithmetic.dand_eval,failure_eval A P,prefix_eval A P]

-- Literal full PA induction, not external well-ordering of the carrier.
theorem least_failure (e d:A.α) (hf:∃z,NumericBad A P e d z):
    ∃z,feval E (push z (pairEnv A e d)) firstFailureD := by
  classical
  by_contra h
  have hb:feval E (push A.zero (pairEnv A e d)) prefixD :=
    (prefix_eval A P _ _ _).mpr (fun x hx=>False.elim (not_lt_zero A C0 _ hx))
  have hs (k:A.α) (hk:feval E (push k (pairEnv A e d)) prefixD):
      feval E (push (A.succ k) (pairEnv A e d)) prefixD := by
    apply (prefix_eval A P _ _ _).mpr
    intro x hx
    rcases (lt_succ_cases A C0 _ _).mp hx with hlt|heq
    · exact (prefix_eval A P _ _ _).mp hk x hlt
    · subst x
      intro hbad
      exact h ⟨k,(firstFailure_eval A P _ _ _).mpr ⟨hbad,(prefix_eval A P _ _ _).mp hk⟩⟩
  obtain ⟨z,hz⟩:=hf
  have hprefix:=expanded_induction A C0 prefixD (pairEnv A e d) hb hs (A.succ z)
  exact (prefix_eval A P _ _ _).mp hprefix z (lt_self_succ A C0 _) hz

theorem firstFailure_unique (e d x y:A.α)
    (hx:feval E (push x (pairEnv A e d)) firstFailureD)
    (hy:feval E (push y (pairEnv A e d)) firstFailureD):x=y := by
  obtain ⟨hx0,hx1⟩:=(firstFailure_eval A P _ _ _).mp hx
  obtain ⟨hy0,hy1⟩:=(firstFailure_eval A P _ _ _).mp hy
  by_contra hne
  have hxy: ¬ltP A x y := fun h=>hy1 x h hx0
  have hyx: ¬ltP A y x := fun h=>hx1 y h hy0
  exact hne (le_antisymm A C0 _ _ (not_lt_le A C0 _ _ hyx) (not_lt_le A C0 _ _ hxy))

theorem negative_iff_least_total (ρ:A.Env):
  ¬feval A ρ PA_TDec ↔
    ∀e d,leP A (oneA A) d→∃z,feval E (push z (pairEnv A e d)) firstFailureD∧
      ∀w,feval E (push w (pairEnv A e d)) firstFailureD→w=z := by
  rw [numericD_exact A P,numericD_no_separate_valid A P]
  constructor
  · intro h e d hd
    have he:∃z,NumericBad A P e d z := Classical.byContradiction (fun hn=>
      h ⟨e,d,hd,fun z hz=>hn ⟨z,hz⟩⟩)
    obtain ⟨z,hz⟩:=least_failure A P e d he
    exact ⟨z,hz,fun w hw=>firstFailure_unique A P _ _ _ _ hw hz⟩
  · rintro h ⟨e,d,hd,hsol⟩
    obtain ⟨z,hz,_⟩:=h e d hd
    exact hsol z ((firstFailure_eval A P _ _ _).mp hz).1

#print axioms failure_eval
#print axioms prefix_eval
#print axioms firstFailure_eval
#print axioms least_failure
#print axioms firstFailure_unique
#print axioms negative_iff_least_total
end ATG.PAResearch.L2589

-- EXACT SOURCE EXCEPT DECLARATIONS ALREADY CHECKED: research/atg/continuation/C2585_C2592/L2589/FailureWindows2589.lean
namespace ATG.PAResearch.L2589
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2573 ATG.PAResearch.L2581
open Arithmetic (feval beta push)
variable (A:Arithmetic) (P:ModelsPA A)
local notation "C0" => core_of_literal_PA A P
local notation "E" => expanded A C0
local notation "H" => expanded_base A C0

-- Free z,d,e. Guard zero degree, and collect all positive-degree failures.
def degreeGuardD : DFormula :=
  .imp (dle (.succ .zero) (.var 1))
    (substF (fun i=>if i=0 then .var 0 else if i=1 then .var 2 else .var 1) failureD)

theorem degreeGuard_eval (z d e:A.α) :
  feval A (push z (push d (fun _=>e))) degreeGuardD ↔
    (leP A (oneA A) d→NumericBad A P e d z) := by
  rw [←feval_expanded A C0]
  unfold degreeGuardD
  change (feval E _ (dle _ _)→feval E _ (substF _ failureD))↔_
  rw [Arithmetic.dle_eval E H,Arithmetic.substF_eval]
  have he:Arithmetic.envT E (push z (push d (fun _=>e)))
      (fun i=>if i=0 then .var 0 else if i=1 then .var 2 else .var 1)=push z (pairEnv A e d) := by
    -- Failure formula only accesses slots 0,1,2, but pairEnv defaults to d.
    funext i; rcases i with _|_|_|i <;> rfl
  have hf:=(Iff.of_eq (congrArg (fun ρ:Arithmetic.Env E=>feval E ρ failureD) he)).trans (failure_eval A P z e d)
  exact imp_congr Iff.rfl hf

-- Free B,e,K; for every d<K with positive degree there is a failure z<B.
def rowWindowD : DFormula :=
  dallBelow (.var 2) (.imp (dle (.succ .zero) (.var 0)) (.ex
    (dand (dlt (.var 0) (.var 2))
      (substF (fun i=>if i=0 then .var 0 else if i=1 then .var 3 else .var 1) failureD))))

theorem rowWindow_eval (B e K:A.α):
    feval A (push B (push e (fun _=>K))) rowWindowD ↔
      ∀d,ltP A d K→leP A (oneA A) d→∃z,ltP A z B∧NumericBad A P e d z := by
  rw [←feval_expanded A C0]
  unfold rowWindowD
  rw [Arithmetic.dallBelow_eval E H]
  constructor
  · intro h d hd hpos
    have hm:=h d hd
    change feval E _ (dle _ _)→∃z,feval E _ (dand _ _) at hm
    rw [Arithmetic.dle_eval E H] at hm
    obtain ⟨z,hz⟩:=hm hpos
    rw [Arithmetic.dand_eval,Arithmetic.dlt_eval E H,Arithmetic.substF_eval] at hz
    have he:Arithmetic.envT E (push z (push d (push B (push e (fun _=>K)))))
        (fun i=>if i=0 then .var 0 else if i=1 then .var 3 else .var 1)=push z (pairEnv A e d):=by
      funext i;rcases i with _|_|i <;> rfl
    have hf:=(Iff.of_eq (congrArg (fun ρ:Arithmetic.Env E=>feval E ρ failureD) he)).trans (failure_eval A P z e d)
    exact ⟨z,hz.1,hf.mp hz.2⟩
  · intro h d hd
    change feval E _ (dle _ _)→∃z,feval E _ (dand _ _)
    rw [Arithmetic.dle_eval E H]
    intro hpos
    obtain ⟨z,hz,hbad⟩:=h d hd hpos
    refine ⟨z,?_⟩
    rw [Arithmetic.dand_eval,Arithmetic.dlt_eval E H,Arithmetic.substF_eval]
    have he:Arithmetic.envT E (push z (push d (push B (push e (fun _=>K)))))
        (fun i=>if i=0 then .var 0 else if i=1 then .var 3 else .var 1)=push z (pairEnv A e d):=by
      funext i;rcases i with _|_|i <;> rfl
    have hf:=(Iff.of_eq (congrArg (fun ρ:Arithmetic.Env E=>feval E ρ failureD) he)).trans (failure_eval A P z e d)
    exact ⟨hz,hf.mpr hbad⟩

-- Actual PA collection produces a bound uniform over a possibly nonstandard rectangle.
theorem all_failures_window (hf:∀e d,leP A (oneA A) d→∃z,NumericBad A P e d z) (K:A.α):
    ∃B,∀e d,ltP A e K→ltP A d K→leP A (oneA A) d→
      ∃z,ltP A z B∧NumericBad A P e d z := by
  have hrow(e:A.α):∃B,feval A (push B (push e (fun _=>K))) rowWindowD := by
    have hd:∀d,ltP A d K→∃z,feval A (push z (push d (fun _=>e))) degreeGuardD := by
      intro d _
      by_cases hp:leP A (oneA A) d
      · obtain ⟨z,hz⟩:=hf e d hp
        exact ⟨z,(degreeGuard_eval A P _ _ _).mpr (fun _=>hz)⟩
      · exact ⟨A.zero,(degreeGuard_eval A P _ _ _).mpr (fun h=>False.elim (hp h))⟩
    obtain ⟨a,b,hab⟩:=actual_PA_collect A P degreeGuardD (fun _=>e) K hd
    refine ⟨A.succ a,(rowWindow_eval A P _ _ _).mpr ?_⟩
    intro d hdk hp
    refine ⟨beta E a b d,?_,(degreeGuard_eval A P _ _ _).mp (hab d hdk) hp⟩
    exact (lt_succ_le A C0 _ _).mpr (beta_residue_bounded A C0 _ _ _)
  obtain ⟨a,b,hab⟩:=actual_PA_collect A P rowWindowD (fun _=>K) K (fun e _=>hrow e)
  refine ⟨A.succ a,?_⟩
  intro e d hek hdk hp
  obtain ⟨z,hz,hbad⟩:=(rowWindow_eval A P _ _ _).mp (hab e hek) d hdk hp
  exact ⟨z,lt_trans A C0 _ _ _ hz ((lt_succ_le A C0 _ _).mpr (beta_residue_bounded A C0 _ _ _)),hbad⟩

theorem negative_iff_uniform_windows (ρ:A.Env):
    ¬feval A ρ PA_TDec ↔
      ∀K,∃B,∀e d,ltP A e K→ltP A d K→leP A (oneA A) d→
        ∃z,ltP A z B∧NumericBad A P e d z := by
  rw [numericD_exact A P,numericD_no_separate_valid A P]
  constructor
  · intro h
    exact all_failures_window A P (fun e d hd=>Classical.byContradiction
      (fun hn=>h ⟨e,d,hd,fun z hz=>hn ⟨z,hz⟩⟩))
  · rintro h ⟨e,d,hd,hsol⟩
    let K:=A.succ (A.add e d)
    obtain ⟨B,hB⟩:=h K
    have he:ltP A e K := (lt_succ_le A C0 _ _).mpr (add_ge_left A _ _)
    have hdd:ltP A d K := (lt_succ_le A C0 _ _).mpr (add_ge_right A C0 _ _)
    obtain ⟨z,_,hz⟩:=hB e d he hdd hd
    exact hsol z hz

#print axioms degreeGuard_eval
#print axioms rowWindow_eval
#print axioms all_failures_window
#print axioms negative_iff_uniform_windows
end ATG.PAResearch.L2589

-- EXACT SOURCE EXCEPT DECLARATIONS ALREADY CHECKED: research/atg/continuation/C2585_C2592/L2589/WindowGrowth2589.lean
namespace ATG.PAResearch.L2589
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2573 ATG.PAResearch.L2581
open Arithmetic (feval push)
variable (A:Arithmetic) (P:ModelsPA A)
local notation "C0" => core_of_literal_PA A P
local notation "E" => expanded A C0
local notation "H" => expanded_base A C0

def Covers (K B:A.α):Prop :=
  ∀e d,ltP A e K→ltP A d K→leP A (oneA A) d→∃z,ltP A z B∧NumericBad A P e d z

def windowEnv (B K:A.α):A.Env := push B (fun _=>K)
-- Free B,K. Collect every code row below K.
def windowD : DFormula :=
  dallBelow (.var 1) (substF (fun i=>if i=0 then .var 1 else if i=1 then .var 0 else .var 2) rowWindowD)

theorem window_eval (B K:A.α):
    feval E (windowEnv A B K) windowD ↔ Covers A P K B := by
  unfold windowD Covers
  rw [Arithmetic.dallBelow_eval E H]
  have he (e:A.α):Arithmetic.envT E (push e (windowEnv A B K))
      (fun i=>if i=0 then .var 1 else if i=1 then .var 0 else .var 2)=push B (push e (fun _=>K)):=by
    funext i;rcases i with _|_|i <;> rfl
  constructor
  · intro h e d heK hdK hpos
    have ht:=h e heK
    rw [Arithmetic.substF_eval,he,feval_expanded A C0,rowWindow_eval A P] at ht
    exact ht d hdK hpos
  · intro h e heK
    rw [Arithmetic.substF_eval,he,feval_expanded A C0,rowWindow_eval A P]
    exact fun d hd hp=>h e d heK hd hp

def windowPrefixD : DFormula :=
  dallBelow (.var 0) (.neg (substF (fun i=>if i=0 then .var 0 else .var 2) windowD))

theorem windowPrefix_eval (B K:A.α):
    feval E (windowEnv A B K) windowPrefixD↔∀x,ltP A x B→¬Covers A P K x := by
  unfold windowPrefixD
  rw [Arithmetic.dallBelow_eval E H]
  have he(x:A.α):Arithmetic.envT E (push x (windowEnv A B K))
      (fun i=>if i=0 then .var 0 else .var 2)=windowEnv A x K:=by
    funext i;cases i <;> rfl
  constructor
  · intro h x hx hc
    have h0:=h x hx
    change ¬feval E _ (substF _ windowD) at h0
    rw [Arithmetic.substF_eval,he,window_eval A P] at h0
    exact h0 hc
  · intro h x hx
    change ¬feval E _ (substF _ windowD)
    rw [Arithmetic.substF_eval,he,window_eval A P]
    exact h x hx

def leastWindowD : DFormula := dand windowD windowPrefixD

theorem leastWindow_eval (B K:A.α):
    feval A (windowEnv A B K) leastWindowD ↔
      Covers A P K B ∧∀x,ltP A x B→¬Covers A P K x := by
  rw [←feval_expanded A C0]
  unfold leastWindowD
  rw [Arithmetic.dand_eval,window_eval A P,windowPrefix_eval A P]

theorem leastWindow_total (K:A.α) (hf:∃B,Covers A P K B):
    ∃B,feval A (windowEnv A B K) leastWindowD∧
      ∀w,feval A (windowEnv A w K) leastWindowD→w=B := by
  classical
  have he:∃B,feval A (windowEnv A B K) leastWindowD := by
    by_contra hn
    have hb:feval E (windowEnv A A.zero K) windowPrefixD :=
      (windowPrefix_eval A P _ _).mpr (fun x hx=>False.elim (not_lt_zero A C0 _ hx))
    have hs (k:A.α) (hk:feval E (windowEnv A k K) windowPrefixD):
        feval E (windowEnv A (A.succ k) K) windowPrefixD := by
      apply (windowPrefix_eval A P _ _).mpr
      intro x hx
      rcases (lt_succ_cases A C0 _ _).mp hx with hlt|heq
      · exact (windowPrefix_eval A P _ _).mp hk x hlt
      · subst x
        intro hc
        exact hn ⟨k,(leastWindow_eval A P _ _).mpr ⟨hc,(windowPrefix_eval A P _ _).mp hk⟩⟩
    obtain ⟨B,hB⟩:=hf
    have hpre:=expanded_induction A C0 windowPrefixD (fun _=>K) hb hs (A.succ B)
    exact (windowPrefix_eval A P _ _).mp hpre B (lt_self_succ A C0 _) hB
  obtain ⟨B,hB⟩:=he
  refine ⟨B,hB,?_⟩
  intro w hw
  obtain ⟨hc,hp⟩:=(leastWindow_eval A P _ _).mp hB
  obtain ⟨hc',hp'⟩:=(leastWindow_eval A P _ _).mp hw
  exact ATG.PAResearch.L2525.le_antisymm A C0 _ _ (not_lt_le A C0 _ _ (fun h=>hp' B h hc))
    (not_lt_le A C0 _ _ (fun h=>hp w h hc'))

include P in
theorem negative_iff_leastWindow_total (ρ:A.Env):
    ¬feval A ρ PA_TDec ↔
      ∀K,∃B,feval A (windowEnv A B K) leastWindowD∧
        ∀w,feval A (windowEnv A w K) leastWindowD→w=B := by
  rw [negative_iff_uniform_windows A P]
  constructor
  · intro h K; exact leastWindow_total A P K (h K)
  · intro h K
    obtain ⟨B,hB,_⟩:=h K
    exact ⟨B,((leastWindow_eval A P _ _).mp hB).1⟩

-- The graph is literal pure-arithmetic syntax, total and unique in every PA model.
def ModelTotal (f:DFormula):Prop :=
  ∀ (M:Arithmetic.{0}),ModelsPA M→∀K,∃B,feval M (windowEnv M B K) f∧
    ∀w,feval M (windowEnv M w K) f→w=B

def PositivePA : Prop := ∃ M:Arithmetic.{0},ModelsPA M∧∃ρ:M.Env,feval M ρ PA_TDec

theorem no_positive_iff_model_total :
    ¬PositivePA ↔ ModelTotal leastWindowD := by
  constructor
  · intro h M PM K
    have hn:¬feval M (fun _=>M.zero) PA_TDec:=fun hp=>h ⟨M,PM,_,hp⟩
    exact (negative_iff_leastWindow_total M PM _).mp hn K
  · rintro h ⟨M,PM,ρ,hρ⟩
    exact (negative_iff_leastWindow_total M PM ρ).mpr (h M PM) hρ

-- Growth criterion in any fixed standard-carrier PA model, with no all-model
-- correctness premise on the candidate bound: only totality and standard coverage.
theorem positive_of_window_escape (S:Arithmetic.{0}) (PS:ModelsPA S)
    (escape:∀f:DFormula,ModelTotal f→∃K B,feval S (windowEnv S B K) f∧¬Covers S PS K B):
    PositivePA := by
  classical
  by_contra h
  have ht:ModelTotal leastWindowD:=(no_positive_iff_model_total).mp h
  obtain ⟨K,B,hg,hnot⟩:=escape leastWindowD ht
  exact hnot ((leastWindow_eval S PS _ _).mp hg).1

#print axioms window_eval
#print axioms windowPrefix_eval
#print axioms leastWindow_eval
#print axioms leastWindow_total
#print axioms negative_iff_leastWindow_total
#print axioms no_positive_iff_model_total
#print axioms positive_of_window_escape
end ATG.PAResearch.L2589

-- EXACT SOURCE EXCEPT DECLARATIONS ALREADY CHECKED: research/atg/continuation/C2585_C2592/L2589/StandardEscape2589.lean
namespace ATG.PAResearch.L2589
set_option maxHeartbeats 800000
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2573 ATG.PAResearch.L2581
open Arithmetic (feval push)

theorem standard_named_PeqNP (ρ:Nat→Nat):
    feval StandardNat ρ PA_TDec ↔ PNP.Complexity.PeqNP :=
  (standard_formula_eval _ _).trans (actual_PA_TDec_standard_iff ρ)

-- Escape criterion stated on ordinary numerical input/code bounds.
theorem standard_positive_of_escape
    (escape:∀f:DFormula,ModelTotal f→∃K B,feval StandardNat (windowEnv StandardNat B K) f∧
      ¬Covers StandardNat StandardNat_PA K B):
    PositivePA :=
  positive_of_window_escape StandardNat StandardNat_PA escape

-- Explicit standard negative model plus positive model under escape.  No
-- assertion of actual proof-system incompleteness absent the escape hypothesis.
theorem standard_pair_of_escape (hneg:¬feval StandardNat (fun _=>(0:Nat)) PA_TDec)
    (escape:∀f:DFormula,ModelTotal f→∃K B,feval StandardNat (windowEnv StandardNat B K) f∧
      ¬Covers StandardNat StandardNat_PA K B):
    (∃M:Arithmetic.{0},ModelsPA M∧∃ρ:M.Env,feval M ρ PA_TDec)∧
    (∃N:Arithmetic.{0},ModelsPA N∧∃ρ:N.Env,¬feval N ρ PA_TDec) :=
  ⟨standard_positive_of_escape escape,⟨StandardNat,StandardNat_PA,(fun _=>(0:Nat)),hneg⟩⟩

theorem standard_pair_of_PneNP_escape (hneg:¬PNP.Complexity.PeqNP)
    (escape:∀f:DFormula,ModelTotal f→∃K B,feval StandardNat (windowEnv StandardNat B K) f∧
      ¬Covers StandardNat StandardNat_PA K B):
    (∃M:Arithmetic.{0},ModelsPA M∧∃ρ:M.Env,feval M ρ PA_TDec)∧
    (∃N:Arithmetic.{0},ModelsPA N∧∃ρ:N.Env,¬feval N ρ PA_TDec) :=
  standard_pair_of_escape (fun h=>hneg ((standard_named_PeqNP (fun _=>(0:Nat))).mp h)) escape


theorem std_lt (x y:Nat):ltP StandardNat x y↔x<y := by
  change (∃d:Nat,x+Nat.succ d=y)↔_
  constructor
  · rintro ⟨d,rfl⟩;omega
  · intro h;exact ⟨y-x-1,by omega⟩

theorem std_positive (d:Nat):leP StandardNat (oneA StandardNat) d↔1≤d := by
  change (∃k:Nat,1+k=d)↔_
  constructor
  · rintro ⟨k,rfl⟩;omega
  · intro h;exact ⟨d-1,by omega⟩

-- A failed rectangle cover is exactly a genuine surviving historical
-- machine/degree candidate on all inputs below the proposed bound.
theorem standard_not_covers_iff (K B:Nat):
    ¬Covers StandardNat StandardNat_PA K B ↔
      ∃e d:Nat,e<K∧d<K∧1≤d∧∀z:Nat,z<B→¬NumericBad StandardNat StandardNat_PA e d z := by
  classical
  unfold Covers
  simp only [std_lt,std_positive]
  constructor
  · intro h
    by_contra hn
    apply h
    intro e d he hd hp
    by_contra hz
    exact hn ⟨e,d,he,hd,hp,fun z hzb hbad=>hz ⟨z,hzb,hbad⟩⟩
  · rintro ⟨e,d,he,hd,hp,h⟩ hall
    obtain ⟨z,hzb,hbad⟩:=hall e d he hd hp
    exact h z hzb hbad

-- Concrete finite window sufficient condition, not an assumption of a model.
def SurvivorEscape : Prop :=
  ∀f:DFormula,ModelTotal f→∃K B e d:Nat,
    feval StandardNat (windowEnv StandardNat B K) f∧e<K∧d<K∧1≤d∧
      ∀z:Nat,z<B→¬NumericBad StandardNat StandardNat_PA e d z

theorem positive_of_survivor_escape (h:SurvivorEscape):PositivePA := by
  apply standard_positive_of_escape
  intro f hf
  obtain ⟨K,B,e,d,hgraph,he,hd,hpos,hs⟩:=h f hf
  exact ⟨K,B,hgraph,(standard_not_covers_iff K B).mpr ⟨e,d,he,hd,hpos,hs⟩⟩

#print axioms StandardNat_PA
#print axioms standard_not_covers_iff
#print axioms positive_of_survivor_escape
#print axioms standard_named_PeqNP
#print axioms standard_pair_of_PneNP_escape
#print axioms standard_positive_of_escape
#print axioms standard_pair_of_escape
end ATG.PAResearch.L2589

-- EXACT SOURCE EXCEPT DECLARATIONS ALREADY CHECKED: research/atg/continuation/C2617_C2624/L2621/SigmaPrimitive2621.lean
namespace ATG.PAResearch.L2621
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2541 ATG.PAResearch.L2549 ATG.TwoSorted
set_option maxHeartbeats 1600000

def sigma_half (a b:PATerm):Sigma (halfD a b):=
  sigma_and (sbLe _ _) (sbLt _ _)

def sigma_divBody : Sigma divBody :=
  sigma_and (sigma_beta _ _ _ _) (sigma_dall _ (sigma_ex (sigma_ex
    (sigma_and (sigma_and (sigma_beta _ _ _ _) (sigma_beta _ _ _ _)) (sigma_half _ _)))))

def sigma_markedLength : Sigma markedLengthD :=
  sigma_ex (sigma_ex (sigma_and sigma_divBody (sigma_beta _ _ _ _)))

def sigma_markedBit : Sigma markedBitD :=
  sigma_ex (sigma_ex (sigma_and sigma_divBody
    (sigma_ex (sigma_and (sigma_beta _ _ _ _) (sigma_rem _ _ _)))))

def sigma_len (z k:PATerm):Sigma (lenD z k):=
  sigma_or (sigma_and (sbEq _ _) (sbEq _ _))
    (sigma_ex (sigma_and (sbEq _ _) (sigma_subst _ sigma_markedLength)))

def sigma_bit (z i:PATerm):Sigma (bitD z i):=sigma_subst _ sigma_markedBit

def sigma_divG : Sigma divG :=
  sigma_ex (sigma_ex (sigma_and sigma_divBody (sigma_beta _ _ _ _)))

def sigma_divAt (z i y:PATerm):Sigma (divAt z i y):=sigma_subst _ sigma_divG

def sigma_term (n s:TS) (t:NTerm) (o:PATerm):Sigma (termD n s t o) :=
  match t with
  | .var _=>sbEq _ _
  | .zero=>sbEq _ _
  | .one=>sbEq _ _
  | .length _=>sigma_len _ _
  | .add a b=>sigma_ex (sigma_ex (sigma_and (sigma_and
      (sigma_term (lift2 n) (lift2 s) a _) (sigma_term (lift2 n) (lift2 s) b _)) (sbEq _ _)))
  | .mul a b=>sigma_ex (sigma_ex (sigma_and (sigma_and
      (sigma_term (lift2 n) (lift2 s) a _) (sigma_term (lift2 n) (lift2 s) b _)) (sbEq _ _)))

def sigma_cmp (n s:TS) (a b:NTerm) (le:Bool):Sigma (cmpD n s a b le):=
  sigma_ex (sigma_ex (sigma_and (sigma_and
    (sigma_term (lift2 n) (lift2 s) a _) (sigma_term (lift2 n) (lift2 s) b _))
    (sigma_of_bounded (match le with | true=>Bounded.le _ _ | false=>Bounded.eq _ _))))

#print axioms sigma_beta
#print axioms sigma_divBody
#print axioms sigma_len
#print axioms sigma_bit
#print axioms sigma_powGraph
#print axioms sigma_term
#print axioms sigma_cmp
end ATG.PAResearch.L2621

-- EXACT SOURCE EXCEPT DECLARATIONS ALREADY CHECKED: research/atg/continuation/C2617_C2624/L2621/SigmaDual2621.lean
namespace ATG.PAResearch.L2621
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2541 ATG.PAResearch.L2549 ATG.PAResearch.L2573 ATG.TwoSorted
open Arithmetic (feval teval push)
set_option maxHeartbeats 1800000
variable (A:Arithmetic.{0}) (P:ModelsPA A)
local notation "C0" => core_of_literal_PA A P
local notation "E" => expanded A C0
local notation "H" => expanded_base A C0
local notation "I" => expanded_induction A C0
local notation "B" => expanded_beta A C0
local notation "Q" => expanded_half A C0
local notation "G" => actualWordGraphs E H B I Q (expanded_length_laws A C0)

def sigma_equiv {p q:DFormula} (h:Sigma p)
    (he:∀(A:Arithmetic.{0}) (P:ModelsPA A) (ρ:A.Env),feval A ρ q↔feval A ρ p):Sigma q where
  matrix:=h.matrix
  bounded:=h.bounded
  exact:=fun A P ρ=>(he A P ρ).trans (h.exact A P ρ)

def cmpFlipD (n s:TS) (a b:NTerm) (le:Bool):DFormula :=
  .ex (.ex (dand (dand (termD (lift2 n) (lift2 s) a (.var 1))
    (termD (lift2 n) (lift2 s) b (.var 0)))
    (.neg (if le then dle (.var 1) (.var 0) else .eq (.var 1) (.var 0)))))

theorem cmpFlip_exact (n s:TS) (a b:NTerm) (le:Bool) (ρ:A.Env):
    feval E ρ (cmpFlipD n s a b le)↔¬feval E ρ (cmpD n s a b le):=by
  unfold cmpFlipD
  rw [cmpD_model E H Q G]
  change (∃x y,feval E (Arithmetic.push y (Arithmetic.push x ρ)) (dand _ _))↔_
  simp only [Arithmetic.dand_eval,termD_model E H Q G,Arithmetic.env_lift2]
  constructor
  · rintro ⟨x,y,⟨hx,hy⟩,hc⟩
    change x=evalTerm (wordModel E Q G) (Arithmetic.envT E ρ n) (Arithmetic.envT E ρ s) a at hx
    change y=evalTerm (wordModel E Q G) (Arithmetic.envT E ρ n) (Arithmetic.envT E ρ s) b at hy
    subst x;subst y
    cases le <;> simp [Arithmetic.feval,Arithmetic.dle_eval E H,Arithmetic.teval,Arithmetic.push] at hc ⊢ <;> exact hc
  · intro h
    refine ⟨evalTerm (wordModel E Q G) (Arithmetic.envT E ρ n) (Arithmetic.envT E ρ s) a,
      evalTerm (wordModel E Q G) (Arithmetic.envT E ρ n) (Arithmetic.envT E ρ s) b,⟨rfl,rfl⟩,?_⟩
    cases le <;> simp [Arithmetic.feval,Arithmetic.dle_eval E H,Arithmetic.teval,Arithmetic.push] at h ⊢ <;> exact h

def sigma_cmpFlip (n s:TS) (a b:NTerm) (le:Bool):Sigma (cmpFlipD n s a b le):=
  sigma_ex (sigma_ex (sigma_and (sigma_and
    (sigma_term (lift2 n) (lift2 s) a _) (sigma_term (lift2 n) (lift2 s) b _))
    (sigma_of_bounded (.neg (match le with | true=>Bounded.le _ _ | false=>Bounded.eq _ _)))))

def sigma_cmp_neg (n s:TS) (a b:NTerm) (le:Bool):Sigma (.neg (cmpD n s a b le)) :=
  sigma_equiv (sigma_cmpFlip n s a b le) (fun A P ρ=>by
    rw [←feval_expanded A (core_of_literal_PA A P) ρ (.neg _),←feval_expanded A (core_of_literal_PA A P) ρ (cmpFlipD _ _ _ _ _)]
    exact (cmpFlip_exact A P _ _ _ _ _ _).symm)

-- Explicit quotient and remainder certificate for a zero bit; no
-- negation of an unbounded computation relation in the normalized graph.
def bitNoD (z i:PATerm):DFormula :=
  .ex (.ex (dand (divAt (liftT (liftT z)) (liftT (liftT i)) (.var 1))
    (dand (drem (.var 1) twoT (.var 0)) (.neg (.eq (.var 0) (.succ .zero))))))

theorem bitNo_exact (z i:PATerm) (ρ:A.Env):
    feval E ρ (bitNoD z i)↔¬feval E ρ (bitD z i):=by
  rw [bitD_internal E H Q]
  unfold bitNoD BitRel
  change (∃y r,feval E (Arithmetic.push r (Arithmetic.push y ρ)) (dand _ _))↔_
  have hrem (y r:A.α):feval E (Arithmetic.push r (Arithmetic.push y ρ)) (drem (.var 1) twoT (.var 0))↔r=(E).rem y (twoA E):=by
    apply Arithmetic.drem_eval E H
    exact (H).succPos _
  simp only [Arithmetic.dand_eval,divAt_eval A P,Arithmetic.liftT_eval,hrem]
  constructor
  · rintro ⟨y,r,hy,he,hn⟩ ⟨w,hw,hv⟩
    have hyw:=div_internal_unique E H I Q _ _ _ _ hy hw
    subst w
    exact hn (he.trans hv)
  · intro hn
    obtain ⟨y,hy⟩:=div_internal_total E H B I Q (teval E ρ z) (teval E ρ i)
    exact ⟨y,(E).rem y (twoA E),hy,rfl,fun he=>hn ⟨y,hy,he⟩⟩

def sigma_bitNo (z i:PATerm):Sigma (bitNoD z i):=
  sigma_ex (sigma_ex (sigma_and (sigma_divAt _ _ _)
    (sigma_and (sigma_rem _ _ _) (sigma_of_bounded (.neg (.eq _ _))))))

def sigma_bit_neg (z i:PATerm):Sigma (.neg (bitD z i)) :=
  sigma_equiv (sigma_bitNo z i) (fun A P ρ=>by
    rw [←feval_expanded A (core_of_literal_PA A P) ρ (.neg _),←feval_expanded A (core_of_literal_PA A P) ρ (bitNoD _ _)]
    exact (bitNo_exact A P _ _ _).symm)

def termBit (n s:TS) (t:NTerm) (j:Nat):DFormula :=
  .ex (dand (termD (liftMap n) (liftMap s) t (.var 0)) (bitD (liftT (s j)) (.var 0)))
def termBitNo (n s:TS) (t:NTerm) (j:Nat):DFormula :=
  .ex (dand (termD (liftMap n) (liftMap s) t (.var 0)) (.neg (bitD (liftT (s j)) (.var 0))))

theorem termBitNo_exact (n s:TS) (t:NTerm) (j:Nat) (ρ:A.Env):
    feval E ρ (termBitNo n s t j)↔¬feval E ρ (termBit n s t j):=by
  unfold termBitNo termBit
  change (∃x,feval E (Arithmetic.push x ρ) (dand _ _))↔¬∃x,feval E (Arithmetic.push x ρ) (dand _ _)
  simp only [Arithmetic.dand_eval,termD_model E H Q G,Arithmetic.env_liftMap]
  constructor
  · rintro ⟨x,hx,hn⟩ ⟨y,hy,hh⟩
    have he:x=y:=hx.trans hy.symm
    subst y
    exact hn hh
  · intro hn
    let x:=evalTerm (wordModel E Q G) (Arithmetic.envT E ρ n) (Arithmetic.envT E ρ s) t
    exact ⟨x,rfl,fun hx=>hn ⟨x,rfl,hx⟩⟩

def sigma_termBit (n s:TS) (t:NTerm) (j:Nat):Sigma (termBit n s t j):=
  sigma_ex (sigma_and (sigma_term _ _ _ _) (sigma_bit _ _))
def sigma_termBitNo (n s:TS) (t:NTerm) (j:Nat):Sigma (termBitNo n s t j):=
  sigma_ex (sigma_and (sigma_term _ _ _ _) (sigma_bit_neg _ _))
def sigma_termBit_neg (n s:TS) (t:NTerm) (j:Nat):Sigma (.neg (termBit n s t j)):=
  sigma_equiv (sigma_termBitNo n s t j) (fun A P ρ=>by
    rw [←feval_expanded A (core_of_literal_PA A P) ρ (.neg _),←feval_expanded A (core_of_literal_PA A P) ρ (termBitNo _ _ _ _)]
    exact (termBitNo_exact A P _ _ _ _ _).symm)

def sigma_bool (o:PATerm) {p:DFormula} (hp:Sigma p) (hn:Sigma (.neg p)):Sigma (boolD o p):=
  sigma_or (sigma_and hp (sbEq _ _)) (sigma_and hn (sbEq _ _))

def sigma_bool_bounded (o:PATerm) {p:DFormula} (hp:Bounded p):Sigma (boolD o p):=
  sigma_bool o (sigma_of_bounded hp) (sigma_of_bounded (.neg hp))

#print axioms cmpFlip_exact
#print axioms sigma_cmp_neg
#print axioms bitNo_exact
#print axioms sigma_bit_neg
#print axioms termBitNo_exact
#print axioms sigma_termBit_neg
#print axioms sigma_bool
end ATG.PAResearch.L2621

-- EXACT SOURCE EXCEPT DECLARATIONS ALREADY CHECKED: research/atg/continuation/C2617_C2624/L2621/SigmaChecker2621.lean
namespace ATG.PAResearch.L2621
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2573 ATG.TwoSorted
set_option maxHeartbeats 1800000

def bounded_orD (a b o:PATerm):Bounded (orD a b o):=
  .or (.and (.or (.eq _ _) (.eq _ _)) (.eq _ _))
    (.and (.neg (.or (.eq _ _) (.eq _ _))) (.eq _ _))

def sigma_scanBody {f:DFormula} (hf:Sigma f):Sigma (scanBody f):=
  sigma_and (sigma_beta _ _ _ _) (sigma_dall _ (sigma_ex (sigma_ex (sigma_ex
    (sigma_and (sigma_and (sigma_subst _ hf) (sigma_and (sigma_beta _ _ _ _) (sigma_beta _ _ _ _)))
      (sigma_of_bounded (bounded_orD _ _ _)))))))

def sigma_scanGraph {f:DFormula} (hf:Sigma f):Sigma (scanGraphD f):=
  sigma_ex (sigma_ex (sigma_and (sigma_subst _ (sigma_scanBody hf)) (sigma_beta _ _ _ _)))

def sigma_negChild {f:DFormula} (hf:Sigma f):Sigma (negChild f):=
  sigma_ex (sigma_and (sigma_subst _ hf) (sigma_bool_bounded _ (.neg (.eq _ _))))

def sigma_quantD (all:Bool) (n s:TS) (t:NTerm) (o:PATerm) {child:DFormula} (hc:Sigma child):
    Sigma (quantD all n s t o child):=by
  cases all
  · exact sigma_ex (sigma_ex (sigma_and (sigma_and (sigma_term _ _ _ _) (sigma_subst _ (sigma_scanGraph hc)))
      (sigma_bool_bounded _ (.eq _ _))))
  · exact sigma_ex (sigma_ex (sigma_and (sigma_and (sigma_term _ _ _ _) (sigma_subst _ (sigma_scanGraph (sigma_negChild hc))))
      (sigma_bool_bounded _ (.neg (.eq _ _)))))

def bounded_opD (op:BoolOp) {p q:DFormula} (hp:Bounded p) (hq:Bounded q):Bounded (opD op p q):=
  match op with
  | .and=>.and hp hq
  | .or=>.or hp hq
  | .imp=>.imp hp hq

def sigma_binaryOpD (op:BoolOp) (o:PATerm) {a b:DFormula} (ha:Sigma a) (hb:Sigma b):Sigma (binaryOpD op o a b):=
  sigma_ex (sigma_ex (sigma_and (sigma_and ha hb)
    (sigma_bool_bounded _ (bounded_opD op (.eq _ _) (.eq _ _)))))

def sigma_checkD (n s:TS) (p:Formula) (o:PATerm):Sigma (checkD n s p o):=
  match p with
  | .falsum=>sigma_bool_bounded _ (.neg (.eq _ _))
  | .truth=>sigma_bool_bounded _ (.eq _ _)
  | .eq a b=>sigma_bool _ (sigma_cmp n s a b false) (sigma_cmp_neg n s a b false)
  | .le a b=>sigma_bool _ (sigma_cmp n s a b true) (sigma_cmp_neg n s a b true)
  | .strEq i j=>sigma_bool_bounded _ (.eq _ _)
  | .bit t j=>sigma_bool _ (sigma_termBit n s t j) (sigma_termBit_neg n s t j)
  | .not q=>sigma_ex (sigma_and (sigma_checkD _ _ q _) (sigma_bool_bounded _ (.neg (.eq _ _))))
  | .and p q=>sigma_binaryOpD _ _ (sigma_checkD _ _ p _) (sigma_checkD _ _ q _)
  | .or p q=>sigma_binaryOpD _ _ (sigma_checkD _ _ p _) (sigma_checkD _ _ q _)
  | .implies p q=>sigma_binaryOpD _ _ (sigma_checkD _ _ p _) (sigma_checkD _ _ q _)
  | .someLE t q=>sigma_quantD false n s t o (sigma_checkD _ _ q _)
  | .allLE t q=>sigma_quantD true n s t o (sigma_checkD _ _ q _)

def sigma_checkerGraph (f:Formula) (n s:TS):Sigma (checkerGraph f n s):=
  sigma_checkD _ _ f _

#print axioms sigma_scanGraph
#print axioms sigma_quantD
#print axioms sigma_checkD
#print axioms sigma_checkerGraph
end ATG.PAResearch.L2621

-- EXACT SOURCE EXCEPT DECLARATIONS ALREADY CHECKED: research/atg/continuation/C2617_C2624/L2621/SigmaBad2621.lean
namespace ATG.PAResearch.L2621
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2549 ATG.PAResearch.L2573 ATG.PAResearch.L2581
open Arithmetic (feval)
set_option maxHeartbeats 2000000

def sigma_rawCheck : Sigma rawCheckD :=sigma_checkerGraph _ _ _
def sigma_terminalCheck (v:Bool):Sigma (terminalCheckD v):=sigma_checkerGraph _ _ _
def sigma_markCheck : Sigma markCheckD :=sigma_checkerGraph _ _ _

def sigma_rawScanChild : Sigma rawScanChild :=sigma_subst _ sigma_rawCheck
def sigma_satScan : Sigma satScanD :=
  sigma_ex (sigma_ex (sigma_and (sigma_and (sigma_len _ _) (sigma_powAt _ _ _))
    (sigma_subst _ (sigma_scanGraph sigma_rawScanChild))))

def sigma_scanAt {f:DFormula} (hf:Sigma f) (o count:PATerm) (params:TS):Sigma (scanAt f o count params):=
  sigma_subst _ (sigma_scanGraph hf)

def sigma_termScanChild (v:Bool):Sigma (termScanChild v):=sigma_subst _ (sigma_terminalCheck v)
def sigma_scanZ (v:Bool):Sigma (scanZ v):=sigma_scanAt (sigma_termScanChild v) _ _ _
def sigma_scanT (v:Bool):Sigma (scanT v):=sigma_scanAt (sigma_scanZ v) _ _ _
def sigma_scanB (v:Bool):Sigma (scanB v):=sigma_scanAt (sigma_scanT v) _ _ _
def sigma_scanQ (v:Bool):Sigma (scanQ v):=sigma_scanAt (sigma_scanB v) _ _ _

def sigma_nonzeroTerminal (v:Bool):Sigma (nonzeroTerminalD v):=
  sigma_ex (sigma_ex (sigma_ex (sigma_ex (sigma_ex (sigma_and
    (sigma_and (sigma_and (sigma_len _ _) (sigma_len _ _))
      (sigma_and (sigma_powAt _ _ _) (sigma_and (sbEq _ _) (sigma_powAt _ _ _))))
    (sigma_subst _ (sigma_scanQ v)))))))

def sigma_terminalScan (v:Bool):Sigma (terminalScanD v):=
  sigma_or (sigma_and (sbEq _ _) (sbEq _ _))
    (sigma_and (sigma_of_bounded (.neg (.eq _ _))) (sigma_nonzeroTerminal v))

def bounded_bit1 (i:Nat):Bounded (bitD1 i):=.eq _ _

def sigma_bad : Sigma badD :=
  sigma_ex (sigma_ex (sigma_ex (sigma_ex (sigma_and
    (sigma_and (sigma_and (sigma_subst _ sigma_markCheck) (sigma_subst _ sigma_satScan))
      (sigma_and (sigma_subst _ (sigma_terminalScan true)) (sigma_subst _ (sigma_terminalScan false))))
    (sigma_bool_bounded _ (.and (bounded_bit1 _)
      (.neg (.or (.and (bounded_bit1 _) (bounded_bit1 _))
        (.and (bounded_bit1 _) (.neg (bounded_bit1 _)))))))))))

-- The actual historical deterministic Bad Boolean graph has a literal
-- existential-bounded matrix normalization in every genuine PA model.
theorem actual_bad_sigma1 (A:Arithmetic.{0}) (P:ModelsPA A) (ρ:A.Env):
    feval A ρ badD↔∃w,feval A (Arithmetic.push w ρ) sigma_bad.matrix :=
  sigma_bad.exact A P ρ

#print axioms sigma_satScan
#print axioms sigma_terminalScan
#print axioms sigma_bad
#print axioms actual_bad_sigma1
end ATG.PAResearch.L2621

-- EXACT SOURCE EXCEPT DECLARATIONS ALREADY CHECKED: research/atg/continuation/C2617_C2624/L2621/BadDelta2621.lean
namespace ATG.PAResearch.L2621
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2573 ATG.PAResearch.L2581
open Arithmetic (feval)
set_option maxHeartbeats 1200000

def verdictMap (v:Bool):TS
  | 0=>if v then .succ .zero else .zero
  | 1=>.var 0
  | 2=>.var 1
  | _=>.var 2

def actualVerdictD (v:Bool):DFormula :=substF (verdictMap v) badD
def sigma_verdict (v:Bool):Sigma (actualVerdictD v):=sigma_subst _ sigma_bad

variable (A:Arithmetic.{0}) (P:ModelsPA A)
local notation "C0" => core_of_literal_PA A P
local notation "E" => expanded A C0

theorem actual_verdict_eval (v:Bool) (ρ:A.Env):
    feval A ρ (actualVerdictD v)↔
      if v then NumericBad A P (ρ 0) (ρ 1) (ρ 2) else ¬NumericBad A P (ρ 0) (ρ 1) (ρ 2):=by
  rw [←feval_expanded A C0]
  unfold actualVerdictD
  rw [Arithmetic.substF_eval]
  have he:Arithmetic.envT E ρ (verdictMap v)=badEnv A (if v then oneA A else A.zero) (ρ 0) (ρ 1) (ρ 2):=by
    funext i;rcases i with _|_|_|i <;> cases v <;> rfl
  rw [he,badD_eval A P]
  cases v
  · change BoolRel A A.zero _↔¬_
    constructor
    · rintro (⟨_,hz⟩|⟨h,_⟩)
      · exact False.elim ((C0).noZero A.zero hz.symm)
      · exact h
    · intro h;exact Or.inr ⟨h,rfl⟩
  · change BoolRel A (oneA A) _↔_
    constructor
    · intro h;exact (boolRel_one A P _ _ h).mp rfl
    · intro h;exact Or.inl ⟨h,rfl⟩

-- Literal Sigma1 positive AND negative graph in all genuine PA models.
-- One bounded matrix for each output; no reliance on a standard equivalence.
theorem actual_numericBad_sigma1 (ρ:A.Env):
    NumericBad A P (ρ 0) (ρ 1) (ρ 2)↔
      ∃w,feval A (Arithmetic.push w ρ) (sigma_verdict true).matrix :=
  ((actual_verdict_eval A P true ρ).symm).trans ((sigma_verdict true).exact A P ρ)

theorem actual_numericGood_sigma1 (ρ:A.Env):
    ¬NumericBad A P (ρ 0) (ρ 1) (ρ 2)↔
      ∃w,feval A (Arithmetic.push w ρ) (sigma_verdict false).matrix :=
  ((actual_verdict_eval A P false ρ).symm).trans ((sigma_verdict false).exact A P ρ)

#print axioms sigma_verdict
#print axioms actual_verdict_eval
#print axioms actual_numericBad_sigma1
#print axioms actual_numericGood_sigma1
end ATG.PAResearch.L2621

-- EXACT SOURCE EXCEPT DECLARATIONS ALREADY CHECKED: research/atg/continuation/C2617_C2624/L2621/DeltaClosure2621.lean
namespace ATG.PAResearch.L2621
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525
open Arithmetic (feval push)
set_option maxHeartbeats 1200000

structure Delta (f:DFormula) where
  yes : Sigma f
  no : Sigma (.neg f)

def delta_bounded {f:DFormula} (h:Bounded f):Delta f :=
  ⟨sigma_of_bounded h,sigma_of_bounded (.neg h)⟩

def delta_equiv {p q:DFormula} (h:Delta p)
    (he:∀(A:Arithmetic.{0}) (P:ModelsPA A) (ρ:A.Env),feval A ρ q↔feval A ρ p):Delta q:=
  ⟨sigma_equiv h.yes he,sigma_equiv h.no (fun A P ρ=>not_congr (he A P ρ))⟩

def delta_neg {f:DFormula} (h:Delta f):Delta (.neg f) :=
  ⟨h.no,sigma_equiv h.yes (fun A P ρ=>by
      change (¬¬feval A ρ f)↔_;exact Classical.not_not)⟩

def delta_and {p q:DFormula} (a:Delta p) (b:Delta q):Delta (dand p q):=
  ⟨sigma_and a.yes b.yes,sigma_equiv (sigma_or a.no b.no) (fun A P ρ=>by
    change (¬feval A ρ (dand p q))↔_
    rw [Arithmetic.dand_eval,Arithmetic.dor_eval]
    change (¬(feval A ρ p∧feval A ρ q))↔(¬feval A ρ p∨¬feval A ρ q)
    tauto)⟩

def delta_or {p q:DFormula} (a:Delta p) (b:Delta q):Delta (dor p q):=
  ⟨sigma_or a.yes b.yes,sigma_equiv (sigma_and a.no b.no) (fun A P ρ=>by
    change (¬feval A ρ (dor p q))↔_
    rw [Arithmetic.dor_eval,Arithmetic.dand_eval]
    change (¬(feval A ρ p∨feval A ρ q))↔(¬feval A ρ p∧¬feval A ρ q)
    tauto)⟩

def delta_imp {p q:DFormula} (a:Delta p) (b:Delta q):Delta (.imp p q):=
  delta_equiv (delta_or (delta_neg a) b) (fun A P ρ=>by
    rw [Arithmetic.dor_eval]
    change (feval A ρ p→feval A ρ q)↔(¬feval A ρ p∨feval A ρ q)
    tauto)

def delta_subst (s:TS) {p:DFormula} (a:Delta p):Delta (substF s p):=
  ⟨sigma_subst s a.yes,sigma_subst s a.no⟩

def delta_dall (t:PATerm) {p:DFormula} (a:Delta p):Delta (dallBelow t p):=
  ⟨sigma_dall t a.yes,sigma_equiv (sigma_dex t a.no) (fun A P ρ=>by
    change (¬feval A ρ (dallBelow t p))↔_
    rw [pure_dall A P,pure_dex A P]
    change (¬∀x,ltP A x (Arithmetic.teval A ρ t)→feval A (push x ρ) p)↔
      (∃x,ltP A x (Arithmetic.teval A ρ t)∧¬feval A (push x ρ) p)
    classical
    push_neg; rfl)⟩

def delta_dex (t:PATerm) {p:DFormula} (a:Delta p):Delta (dexBelow t p):=
  ⟨sigma_dex t a.yes,sigma_equiv (sigma_dall t a.no) (fun A P ρ=>by
    change (¬feval A ρ (dexBelow t p))↔_
    rw [pure_dex A P,pure_dall A P]
    change (¬∃x,ltP A x (Arithmetic.teval A ρ t)∧feval A (push x ρ) p)↔
      (∀x,ltP A x (Arithmetic.teval A ρ t)→¬feval A (push x ρ) p)
    classical
    push_neg; rfl)⟩

#print axioms delta_and
#print axioms delta_or
#print axioms delta_dall
#print axioms delta_dex
end ATG.PAResearch.L2621

-- EXACT SOURCE EXCEPT DECLARATIONS ALREADY CHECKED: research/atg/continuation/C2617_C2624/L2621/LeastDelta2621.lean
namespace ATG.PAResearch.L2621
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2589
open Arithmetic (feval push)
set_option maxHeartbeats 2000000
variable (A:Arithmetic.{0}) (P:ModelsPA A)

theorem failure_anyPA (ρ:A.Env):
    feval A ρ failureD↔NumericBad A P (ρ 1) (ρ 2) (ρ 0):=by
  let C:=core_of_literal_PA A P
  let E:=expanded A C
  rw [←feval_expanded A C]
  unfold failureD
  rw [Arithmetic.substF_eval]
  have he:Arithmetic.envT E ρ failureMap=badEnv A (oneA A) (ρ 1) (ρ 2) (ρ 0):=by
    funext i;rcases i with _|_|_|i <;> rfl
  rw [he,badD_eval A P]
  constructor
  · intro h;exact (boolRel_one A P _ _ h).mp rfl
  · intro h;exact Or.inl ⟨h,rfl⟩

def failurePerm : TS
  | 0=>.var 1
  | 1=>.var 2
  | _=>.var 0

def sigma_not_failure : Sigma (.neg failureD):=
  sigma_equiv (sigma_subst failurePerm (sigma_verdict false)) (fun A P ρ=>by
    change (¬feval A ρ failureD)↔_
    rw [failure_anyPA A P,Arithmetic.substF_eval,actual_verdict_eval A P]
    rfl)

def delta_failure : Delta failureD :=
  ⟨sigma_subst failureMap sigma_bad,sigma_not_failure⟩

def delta_rowWindow : Delta rowWindowD :=
  delta_dall (.var 2) (delta_imp (delta_bounded (.le _ _))
    (delta_dex (.var 1) (delta_subst _ delta_failure)))
def delta_window : Delta windowD :=delta_dall _ (delta_subst _ delta_rowWindow)
def delta_prefix : Delta windowPrefixD :=delta_dall _ (delta_neg (delta_subst _ delta_window))
def delta_least : Delta leastWindowD :=delta_and delta_window delta_prefix

-- Actual matrix syntax now contains no substitution constructors, no
-- arbitrary paid predicate atom, and no unbounded universal quantifier.
noncomputable def literalBadMatrix : LiteralBounded sigma_bad.matrix :=
  normalizeBounded sigma_bad.bounded
noncomputable def literalLeastMatrix : LiteralBounded delta_least.yes.matrix :=
  normalizeBounded delta_least.yes.bounded
noncomputable def literalNotLeastMatrix : LiteralBounded delta_least.no.matrix :=
  normalizeBounded delta_least.no.bounded

include P in
theorem actual_least_sigma1 (ρ:A.Env):
    feval A ρ leastWindowD↔∃w,feval A (push w ρ) delta_least.yes.matrix :=
  delta_least.yes.exact A P ρ

include P in
theorem actual_least_complement_sigma1 (ρ:A.Env):
    ¬feval A ρ leastWindowD↔∃w,feval A (push w ρ) delta_least.no.matrix :=
  delta_least.no.exact A P ρ

#print axioms delta_failure
#print axioms delta_least
#print axioms literalBadMatrix
#print axioms literalLeastMatrix
#print axioms actual_least_sigma1
#print axioms actual_least_complement_sigma1
end ATG.PAResearch.L2621

namespace ATG.PAResearch.L2645
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2589 ATG.PAResearch.L2621 ATG.PAResearch.L2637Core
open Arithmetic (feval)

theorem native_guard_forced_failure (a b:Nat) (A:Arithmetic.{0}) (P:ModelsPA A)
    (ρ:A.Env) (hD:feval A ρ PA_TDec):
    ¬feval A (fun _=>A.zero) (guardSentence (denseGraphSigma a b) delta_window.no):=by
  apply dense_guard_forced_failure delta_window.no a b A P
  intro hc
  apply ((negative_iff_uniform_windows A P ρ).mpr ?_) hD
  intro K
  obtain ⟨B,hB⟩:=hc K
  refine ⟨B,(window_eval A P B K).mp ?_⟩
  exact (feval_expanded A (core_of_literal_PA A P) (windowEnv A B K) windowD).mpr hB

theorem native_guard_standard_true (a b:Nat)
    (h:∀K:Nat,Covers StandardNat StandardNat_PA K ((2:Nat)^(2^(a*K+b)+1))):
    feval StandardNat (fun _=>(0:Nat)) (guardSentence (denseGraphSigma a b) delta_window.no):=by
  apply dense_guard_standard_true delta_window.no a b
  intro K
  change feval StandardNat (windowEnv StandardNat ((2:Nat)^(2^(a*K+b)+1)) K) windowD
  rw [←feval_expanded StandardNat (core_of_literal_PA StandardNat StandardNat_PA),window_eval StandardNat StandardNat_PA]
  exact h K

#print axioms native_guard_forced_failure
#print axioms native_guard_standard_true
end ATG.PAResearch.L2645

namespace ATG.PAResearch.L2613
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2589
open Arithmetic (feval)
def allK : Nat→DFormula→DFormula
  | 0,f=>f
  | k+1,f=>.all (allK k f)

inductive PureBounded : DFormula→Type
  | eq (s t:PATerm):PureBounded (.eq s t)
  | lt (s t:PATerm):PureBounded (dlt s t)
  | le (s t:PATerm):PureBounded (dle s t)
  | neg {f}:PureBounded f→PureBounded (.neg f)
  | imp {f g}:PureBounded f→PureBounded g→PureBounded (.imp f g)
  | and {f g}:PureBounded f→PureBounded g→PureBounded (dand f g)
  | or {f g}:PureBounded f→PureBounded g→PureBounded (dor f g)
  | all (t:PATerm) {f}:PureBounded f→PureBounded (dallBelow t f)
  | ex (t:PATerm) {f}:PureBounded f→PureBounded (dexBelow t f)

def TruePi1Model (M:Arithmetic):Prop :=
  ∀k f,Nonempty (PureBounded f)→
    feval StandardNat (fun _=>(0:Nat)) (allK k f)→
    feval M (fun _=>M.zero) (allK k f)


end ATG.PAResearch.L2613

namespace ATG.PAResearch.L2621
open PNP.Meta.PA ATG.PAResearch.L2613
def toPureBounded {f:DFormula} (p:LiteralBounded f):PureBounded f :=
  match p with
  | .eq a b=>.eq a b
  | .lt a b=>.lt a b
  | .le a b=>.le a b
  | .neg p=>.neg (toPureBounded p)
  | .imp p q=>.imp (toPureBounded p) (toPureBounded q)
  | .and p q=>.and (toPureBounded p) (toPureBounded q)
  | .or p q=>.or (toPureBounded p) (toPureBounded q)
  | .all t p=>.all t (toPureBounded p)
  | .ex t p=>.ex t (toPureBounded p)


end ATG.PAResearch.L2621

namespace ATG.PAResearch.L2653
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2589 ATG.PAResearch.L2613 ATG.PAResearch.L2621 ATG.PAResearch.L2637Core ATG.PAResearch.L2645
open Arithmetic (feval)
set_option maxHeartbeats 1500000

-- This is a genuinely literal pure Π1 sentence using the exact old
-- native window's complement certificate, not an arbitrary predicate.
def denseNativeGuard (a b:Nat):DFormula :=
  guardSentence (denseGraphSigma a b) delta_window.no

theorem denseNativeGuard_pi1 (a b:Nat):
    ∃m:DFormula,Nonempty (PureBounded m)∧denseNativeGuard a b=allK 3 m:=by
  refine ⟨guardMatrix (denseGraphSigma a b) delta_window.no,?_,rfl⟩
  exact ⟨toPureBounded (guardLiteral (denseGraphSigma a b) delta_window.no)⟩

theorem denseNativeGuard_standard (a b:Nat)
    (h:∀K:Nat,Covers StandardNat StandardNat_PA K ((2:Nat)^(2^(a*K+b)+1))):
    feval StandardNat (fun _=>(0:Nat)) (denseNativeGuard a b) :=
  native_guard_standard_true a b h

theorem denseNativeGuard_refuted_in_positive (a b:Nat)
    (M:Arithmetic.{0}) (PM:ModelsPA M) (ρ:M.Env) (hD:feval M ρ PA_TDec):
    ¬feval M (fun _=>M.zero) (denseNativeGuard a b) :=
  native_guard_forced_failure a b M PM ρ hD

-- Exact model-theoretic strength: *standard* correctness at the explicit
-- bound excludes a true-Pi1 positive model, not necessarily bare PA.
theorem denseNativeCoverage_excludes_truePi1 (a b:Nat)
    (h:∀K:Nat,Covers StandardNat StandardNat_PA K ((2:Nat)^(2^(a*K+b)+1))):
    ¬(∃M:Arithmetic.{0},ModelsPA M∧TruePi1Model M∧∃ρ:M.Env,feval M ρ PA_TDec):=by
  rintro ⟨M,PM,hπ,ρ,hD⟩
  obtain ⟨m,hm,he⟩:=denseNativeGuard_pi1 a b
  have hg:=denseNativeGuard_standard a b h
  rw [he] at hg
  have hguard:=hπ 3 m hm hg
  rw [←he] at hguard
  exact denseNativeGuard_refuted_in_positive a b M PM ρ hD hguard

-- Bare PA exclusion needs a proof-sensitive all-model correctness
-- premise for this very pure Π1 guard.
theorem denseNativeGuard_allModel_excludes_barePA (a b:Nat)
    (h:∀M:Arithmetic.{0},ModelsPA M→feval M (fun _=>M.zero) (denseNativeGuard a b)):
    ¬PositivePA:=by
  rintro ⟨M,PM,ρ,hD⟩
  exact denseNativeGuard_refuted_in_positive a b M PM ρ hD (h M PM)

#print axioms denseNativeGuard_pi1
#print axioms denseNativeGuard_standard
#print axioms denseNativeGuard_refuted_in_positive
#print axioms denseNativeCoverage_excludes_truePi1
#print axioms denseNativeGuard_allModel_excludes_barePA
end ATG.PAResearch.L2653
