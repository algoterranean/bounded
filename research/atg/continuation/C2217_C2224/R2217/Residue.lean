import Std
namespace R2217
def chooseP : Nat→Nat→Bool
| 0,k=>k==0
| _+1,0=>true
| n+1,k+1=>chooseP n (k+1) ^^ chooseP n k

def weight : List Bool→Nat
| []=>0
| b::bs=>(if b then 1 else 0)+weight bs

def ecoeff : List Bool→Nat→Bool
| [],k=>k==0
| _::_,0=>true
| b::bs,k+1=>ecoeff bs (k+1) ^^ (b && ecoeff bs k)

theorem choose_zero (n:Nat):chooseP n 0=true:=by cases n <;>rfl
theorem ecoeff_zero (bs:List Bool):ecoeff bs 0=true:=by cases bs <;>rfl

theorem ecoeff_count (bs:List Bool)(k:Nat):ecoeff bs k=chooseP (weight bs) k := by
  induction bs generalizing k with
  | nil=>rfl
  | cons b bs ih=>
    cases k with
    | zero=>rw [ecoeff_zero,choose_zero]
    | succ k=>
      cases b
      · simp [ecoeff,weight,ih]
      · simp only [ecoeff,weight,Bool.true_and,ih]
        change (chooseP (weight bs) (k+1) ^^ chooseP (weight bs) k)=chooseP (1+weight bs) (k+1)
        rw [Nat.add_comm 1]
        rfl

theorem step2 (n k:Nat):chooseP (n+2) (k+2)= (chooseP n (k+2) ^^ chooseP n k) := by
  change ((chooseP n (k+2) ^^ chooseP n (k+1)) ^^
      (chooseP n (k+1) ^^ chooseP n k)) = _
  cases chooseP n (k+2) <;> cases chooseP n (k+1) <;> cases chooseP n k <;> decide
theorem step2one (n:Nat):chooseP (n+2) 1=chooseP n 1 := by
  change ((chooseP n 1 ^^ chooseP n 0) ^^ true)=_
  rw [choose_zero]
  cases chooseP n 1 <;> decide

theorem doubled (n:Nat):
    (∀ k,chooseP (2*n) (2*k)=chooseP n k) ∧
    (∀ k,chooseP (2*n) (2*k+1)=false) := by
  induction n with
  | zero=>
    constructor
    · intro k; cases k <;> simp [chooseP] <;> omega
    · intro k; simp [chooseP]
  | succ n ih=>
    constructor
    · intro k
      cases k with
      | zero=>rw [Nat.mul_zero,choose_zero,choose_zero]
      | succ k=>
        rw [show 2*(n+1)=2*n+2 by omega,show 2*(k+1)=2*k+2 by omega,step2,
            show 2*k+2=2*(k+1) by omega,ih.1,ih.1]
        rfl
    · intro k
      rw [show 2*(n+1)=2*n+2 by omega]
      cases k with
      | zero=>rw [show 2*0+1=1 by decide,step2one,←show 2*0+1=1 by decide,ih.2]
      | succ k=>
        rw [show 2*(k+1)+1=(2*k+1)+2 by omega,step2,
            show 2*k+1+2=2*(k+1)+1 by omega,ih.2,ih.2]
        rfl

theorem odd_even (n k:Nat):chooseP (2*n+1) (2*k)=chooseP n k := by
  cases k with
  | zero=>rw [Nat.mul_zero,choose_zero,choose_zero]
  | succ k=>
    rw [show 2*(k+1)=2*k+2 by omega]
    change (chooseP (2*n) (2*k+2) ^^ chooseP (2*n) (2*k+1))=_
    rw [show 2*k+2=2*(k+1) by omega,(doubled n).1,(doubled n).2]
    cases chooseP n (k+1) <;> decide

theorem choose_one (n:Nat):chooseP n 1=decide (n%2=1) := by
  induction n with
  | zero=>rfl
  | succ n ih=>
    change (chooseP n 1 ^^ chooseP n 0)=_
    rw [choose_zero,ih]
    by_cases h:n%2=1
    · simp [h,show (n+1)%2≠1 by omega]
    · simp [h,show (n+1)%2=1 by omega]

theorem coeff_power_bit (n j:Nat):chooseP n (2^j)=n.testBit j := by
  induction j generalizing n with
  | zero=> rw [Nat.pow_zero,choose_one,Nat.testBit_zero]
  | succ j ih=>
    rw [Nat.testBit_succ,Nat.pow_succ]
    have h:n=2*(n/2)∨n=2*(n/2)+1:=by omega
    rw [Nat.mul_comm (2^j) 2]
    rcases h with h|h
    · calc
        chooseP n (2 * 2^j) = chooseP (2*(n/2)) (2 * 2^j) := congrArg (fun z=>chooseP z (2*2^j)) h
        _ = chooseP (n/2) (2^j) := (doubled (n/2)).1 _
        _ = (n/2).testBit j := ih _
    · calc
        chooseP n (2 * 2^j) = chooseP (2*(n/2)+1) (2 * 2^j) := congrArg (fun z=>chooseP z (2*2^j)) h
        _ = chooseP (n/2) (2^j) := odd_even _ _
        _ = (n/2).testBit j := ih _

theorem elementary_is_bit (bs:List Bool)(j:Nat):ecoeff bs (2^j)=(weight bs).testBit j := by
  rw [ecoeff_count,coeff_power_bit]

-- Boolean selector factor is 1 exactly on the requested digit.
def sameBits : List (Bool×Bool)→Bool
| []=>true
| (a,b)::xs=>(!(a ^^ b)) && sameBits xs

theorem sameBits_correct (xs:List (Bool×Bool)):sameBits xs=true ↔ ∀ e∈xs,e.1=e.2:=by
  induction xs with
  | nil=>simp [sameBits]
  | cons a xs ih=>
    rcases a with ⟨a,b⟩
    cases a <;> cases b <;> simp [sameBits,ih]

-- Canonical squarefree algebraic-normal-form coefficient tree. Dense
-- representation is used for uniqueness proof only; implementation keeps
-- sparse monomials and never materializes this exponential tree.
inductive ANF : Nat→Type where
  | const : Bool→ANF 0
  | split : ANF n→ANF n→ANF (n+1)
def anfZero : (n:Nat)→ANF n
| 0 => .const false
| n+1 => .split (anfZero n) (anfZero n)
def anfEval {n:Nat} : ANF n→(Fin n→Bool)→Bool
| .const b,_=>b
| .split a b,x=>anfEval a (fun i=>x i.succ) ^^ (x 0 && anfEval b (fun i=>x i.succ))

theorem anf_zero_eval (n:Nat)(x:Fin n→Bool):anfEval (anfZero n) x=false := by
  induction n with
  | zero=>rfl
  | succ n ih=>simp [anfZero,anfEval,ih]

theorem anf_zero_iff {n:Nat}(p:ANF n):
    (∀ x,anfEval p x=false) ↔ p=anfZero n := by
  induction p with
  | const b=>
    constructor
    · intro h
      have he:=h (fun i=>Fin.elim0 i)
      cases b <;> simp_all [anfEval,anfZero]
    · intro h x; rw [h]; exact anf_zero_eval _ _
  | @split n a b iha ihb=>
    constructor
    · intro h
      have hA : ∀ x:Fin n→Bool,anfEval a x=false := by
        intro x
        have ht:=h (Fin.cases false x)
        simpa [anfEval] using ht
      have hB : ∀ x:Fin n→Bool,anfEval b x=false := by
        intro x
        have ht:=h (Fin.cases true x)
        simpa [anfEval,hA] using ht
      simp [anfZero,iha.mp hA,ihb.mp hB]
    · intro h x; rw [h]; exact anf_zero_eval _ _

-- Pointwise Boolean ring monomial idempotence (the sparse evaluator's
-- set-union multiplication relies on this, not ordinary polynomial degree).
theorem monomial_repeat (x:Bool): (x && x)=x :=by cases x <;> decide
theorem coefficient_cancel (x:Bool):x ^^ x=false :=by cases x <;> decide

#print axioms ecoeff_count
#print axioms step2
#print axioms step2one
#print axioms doubled
#print axioms odd_even
#print axioms choose_one
#print axioms coeff_power_bit
#print axioms elementary_is_bit
#print axioms sameBits_correct
#print axioms anf_zero_eval
#print axioms anf_zero_iff
#print axioms monomial_repeat
#print axioms coefficient_cancel
end R2217
