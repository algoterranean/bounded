import MarkedPA2517
namespace ATG.PAResearch.L2517
open PNP.Meta.PA

abbrev TS := Nat→PATerm
def substT (s : TS) : PATerm→PATerm
  | .var i => s i
  | .zero => .zero
  | .succ t => .succ (substT s t)
  | .add a b => .add (substT s a) (substT s b)
  | .mul a b => .mul (substT s a) (substT s b)

def under (s : TS) : TS
  | 0 => .var 0
  | i+1 => liftT (s i)

def substF (s : TS) : DFormula→DFormula
  | .eq a b => .eq (substT s a) (substT s b)
  | .neg f => .neg (substF s f)
  | .imp f g => .imp (substF s f) (substF s g)
  | .all f => .all (substF (under s) f)
  | .ex f => .ex (substF (under s) f)

def env (ρ : Nat→Nat) (s : TS) : Nat→Nat := fun i=>(s i).evalE ρ

theorem substT_eval (ρ : Nat→Nat) (s : TS) (t : PATerm) :
    (substT s t).evalE ρ=t.evalE (env ρ s) := by
  induction t <;> simp_all [substT,PATerm.evalE,env]

theorem env_under (ρ : Nat→Nat) (s : TS) (x : Nat) :
    env (pushE x ρ) (under s)=pushE x (env ρ s) := by
  funext i
  cases i with
  | zero => rfl
  | succ i => exact liftT_evalE x ρ (s i)

theorem substF_eval (f : DFormula) (ρ : Nat→Nat) (s : TS) :
    (substF s f).evalE ρ ↔ f.evalE (env ρ s) := by
  induction f generalizing ρ s with
  | eq a b => simp [substF,DFormula.evalE,substT_eval]
  | neg f ih => simp [substF,DFormula.evalE,ih]
  | imp f g ih jh => simp [substF,DFormula.evalE,ih,jh]
  | all f ih => simp [substF,DFormula.evalE,ih,env_under]
  | ex f ih => simp [substF,DFormula.evalE,ih,env_under]

def args2 (a b : PATerm) : TS
  | 0=>a
  | 1=>b
  | _=>.zero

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
