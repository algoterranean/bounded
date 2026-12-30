import Std
namespace ATG.G2692
variable {S:Type}

def iterate (f:S→S) : Nat→S→S
  | 0,x=>x
  | n+1,x=>f (iterate f n x)

theorem power_eventually (f:S→S) (h r:Nat)
    (hp:∀ x,iterate f (h+r) x=iterate f h x)
    (n:Nat) (hn:h≤n) (x:S) :
    iterate f (n+r) x=iterate f n x := by
  have h' : ∀ k x,iterate f (h+k+r) x=iterate f (h+k) x := by
    intro k
    induction k with
    | zero => simpa using hp
    | succ k ih =>
      intro x
      rw [show h+(k+1)+r=(h+k+r)+1 by omega,show h+(k+1)=(h+k)+1 by omega]
      simp only [iterate]
      rw [ih]
  have he:n=h+(n-h):=by omega
  have ht:=h' (n-h) x
  rwa [←he] at ht

/-- Reading a repeated original block with exactly one marked position:
its complete-block transition is f, a within-block marked transition g.
The final state is periodic on interior block positions whenever powers
of f enter their finite monoid cycle. -/
def markedState (f g:S→S) (N k:Nat) (x:S) : S :=
  iterate f (N-k-1) (g (iterate f k x))

theorem marked_period (f g:S→S) (h r N k:Nat) (x:S)
    (hp:∀ x,iterate f (h+r) x=iterate f h x)
    (hk:h≤k) (hs:h≤N-(k+r)-1) (hin:k+r<N) :
    markedState f g N (k+r) x=markedState f g N k x := by
  unfold markedState
  rw [power_eventually f h r hp k hk x]
  have he:N-k-1=(N-(k+r)-1)+r:=by omega
  rw [he,power_eventually f h r hp _ hs]

#print axioms power_eventually
#print axioms marked_period
end ATG.G2692
