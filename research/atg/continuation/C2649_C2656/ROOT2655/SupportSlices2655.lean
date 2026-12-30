import Std

namespace SupportSlices2655

def support (x : Nat) : Bool := decide (x ≠ 0)

theorem support_add (x y : Nat) :
    support (x+y) = (support x || support y) := by
  by_cases hx : x=0 <;> by_cases hy : y=0 <;> simp [support,hx,hy] <;> omega

theorem support_mul (x y : Nat) :
    support (x*y) = (support x && support y) := by
  by_cases hx : x=0 <;> by_cases hy : y=0 <;> simp [support,hx,hy]
  exact Nat.mul_ne_zero hx hy

/-- Literal shared DAG rows; references to earlier rows are checked separately.
Zero default is total semantics for any out-of-range index. -/
inductive Gate where
  | inp (i : Nat)
  | const (c : Nat)
  | add (i j : Nat)
  | mul (i j : Nat)
  deriving Repr

def readD {α : Type} (z : α) : List α → Nat → α
  | [],_ => z
  | x::_,0 => x
  | _::xs,i+1 => readD z xs i

def arith (input : Nat → Bool) (state : List Nat) : Gate → Nat
  | .inp i => if input i then 1 else 0
  | .const c => c
  | .add i j => readD 0 state i + readD 0 state j
  | .mul i j => readD 0 state i * readD 0 state j

def boolEval (input : Nat → Bool) (state : List Bool) : Gate → Bool
  | .inp i => input i
  | .const c => support c
  | .add i j => readD false state i || readD false state j
  | .mul i j => readD false state i && readD false state j

theorem read_support (s : List Nat) (i : Nat) :
    readD false (s.map support) i = support (readD 0 s i) := by
  induction s generalizing i with
  | nil => simp [support,readD]
  | cons x xs ih =>
    cases i with
    | zero => simp [readD]
    | succ i => simpa [readD] using ih i

theorem one_row_support (input : Nat → Bool) (state : List Nat) (g : Gate) :
    support (arith input state g) = boolEval input (state.map support) g := by
  cases g with
  | inp i => cases h : input i <;> simp [arith,boolEval,support,h]
  | const c => rfl
  | add i j => simp [arith,boolEval,support_add,read_support]
  | mul i j => simp [arith,boolEval,support_mul,read_support]

def runArith (input : Nat → Bool) : List Gate → List Nat → List Nat
  | [], s => s
  | g::gs,s => runArith input gs (s ++ [arith input s g])

def runBool (input : Nat → Bool) : List Gate → List Bool → List Bool
  | [],s => s
  | g::gs,s => runBool input gs (s ++ [boolEval input s g])

theorem run_support (input : Nat → Bool) (gs : List Gate) (s : List Nat) :
    (runArith input gs s).map support = runBool input gs (s.map support) := by
  induction gs generalizing s with
  | nil => rfl
  | cons g gs ih =>
    simp only [runArith,runBool,ih,List.map_append,List.map_cons,List.map_nil,one_row_support]

theorem run_size (input : Nat → Bool) (gs : List Gate) (s : List Nat) :
    (runArith input gs s).length = s.length+gs.length := by
  induction gs generalizing s with
  | nil => simp [runArith]
  | cons g gs ih => simp [runArith,ih]; omega

/-- The Boolean closure of nonnegative/arithmetic slices uses no negated inputs.
A slice is evaluated only after fixing the exceptional coordinate values. -/
def LE {I : Type} (a b : I → Bool) : Prop :=
  ∀ i, a i = true → b i = true

theorem slice_reconstruct {I J : Type} (f : (I → Bool) → (J → Bool) → Bool)
    (mono : ∀ a b y, LE a b → f a y = true → f b y = true)
    (x : I → Bool) (y : J → Bool) :
    f x y = true ↔ ∃ a, LE a x ∧ f a y = true := by
  constructor
  · intro h
    exact ⟨x,fun _ hx => hx,h⟩
  · rintro ⟨a,ha,hf⟩
    exact mono a x y ha hf

theorem slice_cost (t s : Nat) :
    2^t*(s+t) + 2^t ≤ 2^t*(s+t+1) := by simp only [Nat.mul_add,Nat.mul_one]; omega

/-- An adaptive leaf can fix different actual input coordinates. Replacing
negative guards by true is sound only because the target itself is monotone. -/
def patch {I : Type} (mask : I → Option Bool) (x : I → Bool) : I → Bool :=
  fun i => (mask i).getD (x i)

def positiveGuard {I : Type} (mask : I → Option Bool) (x : I → Bool) : Prop :=
  ∀ i, mask i = some true → x i = true

theorem patch_le {I : Type} (mask : I → Option Bool) (x : I → Bool)
    (hg : positiveGuard mask x) : LE (patch mask x) x := by
  intro i h
  cases hm : mask i with
  | none => simpa [patch,hm] using h
  | some b =>
    cases b with
    | false => simp [patch,hm] at h
    | true => exact hg i hm

theorem adaptive_slice_reconstruct {I L : Type} (f : (I → Bool) → Bool)
    (mono : ∀ a b, LE a b → f a = true → f b = true)
    (mask : L → I → Option Bool)
    (covered : ∀ x, ∃ l, patch (mask l) x = x) :
    ∀ x, f x = true ↔ ∃ l, positiveGuard (mask l) x ∧ f (patch (mask l) x) = true := by
  intro x
  constructor
  · intro h
    obtain ⟨l,hl⟩ := covered x
    refine ⟨l,?_,by simpa [hl] using h⟩
    intro i hi
    have he := congrFun hl i
    simpa [patch,hi] using he.symm
  · rintro ⟨l,hg,hf⟩
    exact mono _ _ (patch_le _ _ hg) hf

#print axioms patch_le
#print axioms adaptive_slice_reconstruct
#print axioms support_add
#print axioms support_mul
#print axioms read_support
#print axioms one_row_support
#print axioms run_support
#print axioms run_size
#print axioms slice_reconstruct
#print axioms slice_cost
end SupportSlices2655
