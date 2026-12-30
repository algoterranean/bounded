import PaperIIFairProducer
namespace A2934
open PaperI.Native ATG.PaperII.FairProducer ATG.PaperII.Loader

/-- No future horizon is an input. Every successive step allocates exactly
one fresh blank cell per work tape, and uses the archived genuine transition. -/
def growRun (k : Kind) (C : Code) (F : PaperI.Native.Bits) : Nat → Config
| 0 => initial k (some C) 0
| n+1 => step k (some C) F (widenConfig (growRun k C F n))

theorem widen_eq_pad (c : Config) : widenConfig c = pad c 1 := by
  rfl

theorem grow_own (k : Kind) (C : Code) (F : PaperI.Native.Bits)
    (hp : parseMarked k (markedCode k C)=some C) (n : Nat) :
    growRun k C F n = iterate (step k (some C) F) (initial k (some C) n) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [growRun,ih,widen_eq_pad,iterate,pad_iterate k C F n 1 n hp (Nat.le_refl _)]

/-- Even with an arbitrary larger genuine represented horizon, this online
configuration has precisely the same state, head positions and output. -/
theorem grow_state (k : Kind) (C : Code) (F : PaperI.Native.Bits)
    (hp : parseMarked k (markedCode k C)=some C) (n T : Nat) (hn:n≤T) :
    (growRun k C F n).state =
      (iterate (step k (some C) F) (initial k (some C) T) n).state := by
  rw [grow_own k C F hp,show T=n+(T-n) by omega,
    pad_iterate k C F n (T-n) n hp (Nat.le_refl _)]
  rfl

theorem grow_inv (k : Kind) (C : Code) (F : PaperI.Native.Bits)
    (hp : parseMarked k (markedCode k C)=some C) (n : Nat) :
    PaperI.Native.Inv k (some C) F n n (growRun k C F n) := by
  rw [grow_own k C F hp]
  exact iterate_inv k C F n n hp

theorem iterate_row (f : Config→Config) (c : Config) (n T:Nat) (hn:n≤T) :
    iterate f c n=(makeChain f c T).getD n c := by
  induction n generalizing c T with
  | zero => cases T <;> rfl
  | succ n ih =>
    cases T with
    | zero => omega
    | succ T =>
      rw [iterate,←iterate_step f c n,ih (f c) T (by omega)]
      change (makeChain f (f c) T).getD n (f c)=
        (makeChain f (f c) T).getD n c
      rw [makeChain_getD_at f (f c) c T n (by omega),makeChain_getD_at f (f c) (f c) T n (by omega)]

/-- The online run reproduces the actual supplied first-terminal chronology,
not merely an accepting value. -/
theorem grow_record (k : Kind) (C : Code) (F : PaperI.Native.Bits)
    (hp : parseMarked k (markedCode k C)=some C)
    (t:Nat) (Z:List Config) (h:firstTerminalRows k C F t Z) :
    (∀ i, i<t → (growRun k C F i).state<C.q) ∧
    (growRun k C F t).state=(Z.getD t (initial k (some C) t)).state := by
  have hz : checkRows k (some C) F t Z=true := (checkRows_exact _ _ _ _ _).mpr h.1
  have hm : checkRows k (some C) F t
      (makeChain (step k (some C) F) (initial k (some C) t) t)=true :=
    (checkRows_exact _ _ _ _ _).mpr ⟨makeChain_length _ _ _,makeChain_head _ _ _,makeChain_valid _ _ _⟩
  have he := checkRows_unique hz hm
  constructor
  · intro i hi
    rw [grow_state k C F hp i t (by omega),iterate_row _ _ i t (by omega),←he]
    exact h.2.2.1 i hi
  · rw [grow_state k C F hp t t (Nat.le_refl _),iterate_row _ _ _ _ (Nat.le_refl _),←he]

/- A constant-alphabet ordinary sweep implementation costs at most a fixed
multiple of occupied grid width per simulated source step. These are the
exact numerical resources (not a new machine-level compilation). -/
def sweepCost (n : Nat) : Nat → Nat
| 0 => 64*(n+2)
| t+1 => sweepCost n t + 64*(n+t+3)

theorem sweepCost_bound (n t:Nat) :
    sweepCost n t ≤ 64*(t+1)*(n+t+2) := by
  induction t with
  | zero => simp [sweepCost]
  | succ t ih =>
    rw [sweepCost]
    have hh : 64*(t+1)*(n+t+2) ≤ 64*(t+1)*(n+(t+1)+2) :=
      Nat.mul_le_mul_left _ (by omega)
    have he : 64*(t+1+1)*(n+(t+1)+2) =
        64*(t+1)*(n+(t+1)+2)+64*(n+t+3) := by
      rw [Nat.mul_add 64 (t+1) 1,Nat.add_mul,Nat.mul_one]
      congr 2 <;> omega
    rw [he]
    exact Nat.add_le_add_right (Nat.le_trans ih hh) _

#print axioms widen_eq_pad
#print axioms grow_own
#print axioms grow_state
#print axioms grow_inv
#print axioms iterate_row
#print axioms grow_record
#print axioms sweepCost_bound
end A2934
