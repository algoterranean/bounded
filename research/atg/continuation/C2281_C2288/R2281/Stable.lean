import Std
namespace R2281

def xor (a b:Bool):Bool := a.xor b

theorem mask_correct (old live spare : Bool) :
    xor live (xor (xor old live) spare) = xor old spare := by
  cases old <;> cases live <;> cases spare <;> decide

theorem two_view_mask (x y a b : Bool) :
    xor x (xor x a)=a ∧ xor (xor y (xor x a)) (xor y (xor (xor x a) b))=b := by
  cases x <;> cases y <;> cases a <;> cases b <;> decide

-- Retained prefix observations agree when changed live contribution is
-- matched exactly by changed free coordinates.
theorem observation_preserved (l l' m m' : Bool)
    (h : xor l l'=xor m m') :
    xor l m=xor l' m' := by
  cases l <;> cases l' <;> cases m <;> cases m' <;> simp [xor] at *

def replay {σ:Type} (step:σ→σ) (s:σ) : Nat→List σ
| 0=>[s]
| n+1=>s::replay step (step s) n

theorem replay_equal {σ:Type}(f g:σ→σ)(s:σ)(n:Nat)
    (h:∀ x∈replay f s n, f x=g x) :
    replay f s n=replay g s n := by
  induction n generalizing s with
  | zero=>rfl
  | succ n ih=>
    have h0:f s=g s:=h s (by simp [replay])
    have h1:∀x∈replay f (f s) n,f x=g x:=by
      intro x hx
      exact h x (by simp [replay,hx])
    simp only [replay]
    rw [←h0,ih (f s) h1]

-- Same prefix, NO to YES at first changed stage, arbitrary suffix:
-- binary lexicographic code is strictly increased.
theorem lex_promote (pre weight old new : Nat)
    (ho:old<weight) :
    pre+old < pre+weight+new := by omega

theorem bit_budget (k:Nat)(v:Nat)(h:v<2^k) : v+1≤2^k := by omega

#print axioms mask_correct
#print axioms two_view_mask
#print axioms observation_preserved
#print axioms replay_equal
#print axioms lex_promote
#print axioms bit_budget
end R2281
