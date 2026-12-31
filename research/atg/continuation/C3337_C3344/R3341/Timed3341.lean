import Std
namespace R3341

def acc (m:Nat):Nat→Nat
|0=>1
|h+1=>acc m h*m

theorem acc_pow (m h:Nat):acc m h=m^h:=by
  induction h with
  | zero=>rfl
  | succ h ih=>rw [acc,ih,Nat.pow_succ]

def multiplyCost (m a:Nat):Nat:=a*(3*m+4)+5
def initCost (m:Nat):Nat→Nat
|0=>0
|h+1=>initCost m h+multiplyCost m (acc m h)

theorem multiplyCost_mono (m a b:Nat)(h:a≤b):
    multiplyCost m a≤multiplyCost m b:=by
  unfold multiplyCost
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ h) _

theorem initCost_bound (m h:Nat)(hm:1≤m):
    initCost m h ≤ h*multiplyCost m (m^h):=by
  induction h with
  | zero=>simp [initCost]
  | succ h ih=>
    rw [initCost,acc_pow,Nat.succ_mul]
    have hh:=multiplyCost_mono m (m^h) (m^(h+1))
      (Nat.pow_le_pow_right (by omega : 0<m) (by omega))
    have hhm:=Nat.mul_le_mul_left h hh
    omega

def prep (n h:Nat):Nat:=
  let m:=n+2
  let B:=m^h
  2*n+m+9+initCost m h+(if h%2=0 then 3*B+5 else 0)+2*m+2

def elapsed (n h:Nat):Nat:=prep n h+4*(n+2)^h+4

theorem elapsed_bound (n h:Nat):
    elapsed n h ≤ 5*n+26 + h*multiplyCost (n+2) ((n+2)^h)
      + 7*(n+2)^h := by
  unfold elapsed prep
  dsimp
  have hh:=initCost_bound (n+2) h (by omega)
  split <;> omega

/-- Freeze on the first source terminal: no further logical steps
    after sign is known, but the clock still consumes its slots. -/
def tick {S:Type} (terminal:S→Bool) (step:S→S) (s:S):S:=
  if terminal s then s else step s

def run {S:Type} (terminal:S→Bool) (step:S→S) (s:S):Nat→S
|0=>s
|k+1=>tick terminal step (run terminal step s k)

theorem tick_frozen {S:Type} (terminal:S→Bool) (step:S→S)
    (s:S)(hs:terminal s=true): tick terminal step s=s:=by
  simp [tick,hs]

theorem halted_stays {S:Type} (terminal:S→Bool) (step:S→S)
    (s:S)(i j:Nat)(hi:terminal (run terminal step s i)=true):
    run terminal step s (i+j)=run terminal step s i:=by
  induction j with
  |zero=>simp
  |succ j ih=>
    rw [Nat.add_succ,run,ih,tick_frozen terminal step _ hi]

theorem cap_sign_valid {S:Type}(term yes:S→Bool)(Val:S→Prop)
    (step:S→S)(s:S)(h:∀ z,term z=true→yes z=true→Val z):
    ∀ B,term (run term step s B)=true→yes (run term step s B)=true→Val (run term step s B):=
  fun _ h1 h2=>h _ h1 h2

#print axioms acc_pow
#print axioms multiplyCost_mono
#print axioms initCost_bound
#print axioms elapsed_bound
#print axioms tick_frozen
#print axioms halted_stays
#print axioms cap_sign_valid
end R3341
