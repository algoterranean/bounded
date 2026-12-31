import Std
namespace A3326

/-- Actual physical 2-source-work-tape scan index used by the fixed lookup. -/
def scan (a x y : Nat) := 9*a+3*x+y

theorem scan_lt (a x y : Nat) (ha:a<4) (hx:x<3) (hy:y<3) :
    scan a x y < 36 := by unfold scan; omega

theorem state_row (s a x y : Nat) (ha:a<4) (hx:x<3) (hy:y<3) :
    (36*s+scan a x y)/36=s ∧ (36*s+scan a x y)%36=scan a x y := by
  have h:=scan_lt a x y ha hx hy
  omega

/-- Code trits are two binary physical symbols; unique tape sentinel 2
    never appears inside any token. -/
def token (v:Fin 3) : Bool × Bool := (v.val/2==1,v.val%2==1)
def unToken (x : Bool × Bool) : Nat :=
  (if x.1 then 2 else 0)+(if x.2 then 1 else 0)

theorem token_exact (v:Fin 3) : unToken (token v)=v.val := by
  rcases v with ⟨i,h⟩
  have hi:i=0 ∨ i=1 ∨ i=2 := by omega
  rcases hi with h0|h0|h0 <;> subst i <;> simp [unToken,token]

theorem invalid_pair : unToken (true,true)=3 := rfl

/-- The paid clock slot invariant after an actual one-slot consumption. -/
theorem consume (cap spent remaining : Nat)
    (h:spent+remaining=cap) (hr:remaining>0) :
    spent+1+(remaining-1)=cap ∧ spent+1≤cap := by omega

theorem clock_exhausted (cap spent : Nat) (h:spent+0=cap) : spent=cap := by omega

/-- Sum of at most cap simulated rounds, each physically bounded, with
    final verification. The physical per-round bound is external below. -/
theorem elapsed_bound (cap cost tail : Nat) (ts:List Nat)
    (hlen:ts.length≤cap+1) (hc:∀ t∈ts,t≤cost) :
    ts.sum+tail≤(cap+1)*cost+tail := by
  have hsum:∀ xs:List Nat,(∀ t∈xs,t≤cost)→xs.sum≤xs.length*cost := by
    intro xs
    induction xs with
    | nil => simp
    | cons x xs ih =>
      intro h
      have hx:x≤cost := h x (by simp)
      exact Nat.le_trans (Nat.add_le_add hx (ih (fun t ht=>h t (by simp [ht])))) (by simp [Nat.succ_mul,Nat.add_comm])
  exact Nat.add_le_add_right (Nat.le_trans (hsum ts hc) (Nat.mul_le_mul_right cost hlen)) tail

#print axioms scan_lt
#print axioms state_row
#print axioms token_exact
#print axioms invalid_pair
#print axioms consume
#print axioms clock_exhausted
#print axioms elapsed_bound
end A3326
