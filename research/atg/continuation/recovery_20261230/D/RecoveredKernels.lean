import Std

/- Recreated representative logic/arithmetic checks from retained D-track
   results. NOT original source; not a full native theorem replay. -/
namespace DRecovery

-- D2482: fixed row access and global safety give eventual mark.
theorem eventually_mark
    (success present marked conflict : Nat → Prop)
    (h : ∀ m, success m → present m → ¬marked m → conflict m)
    (safe : ∃ N, ∀ m, N ≤ m → ¬conflict m) :
    ∃ N, ∀ m, N ≤ m → success m → present m → marked m := by
  classical
  obtain ⟨N,hN⟩:=safe
  refine ⟨N,?_⟩
  intro m hm hs hp
  by_cases hn : marked m
  · exact hn
  · exact False.elim (hN m hm (h m hs hp hn))

-- D2482: any earlier successful index reachable once every fixed
-- witness routine eventually hits a marked row, no final positive branch.
theorem saturated_residual_no_positive
    (positive saturated : Nat → Prop)
    (h : ∀ m, saturated m → ¬positive m)
    (hs : ∃ N,∀ m,N≤m→saturated m) :
    ¬ (∀ N, ∃ m,N≤m ∧ positive m) := by
  rintro hi
  obtain ⟨N,hN⟩:=hs
  obtain ⟨m,hm,hp⟩:=hi N
  exact h m (hN m hm) hp

-- D2490: untouched count factor divisisibility and powering.
theorem untouched_block_divides (p M a b : Nat) (h : p ∣ M) :
    p ∣ a * M * b := by
  obtain ⟨k,hk⟩:=h
  exact ⟨a*k*b,by rw [hk]; ac_rfl⟩

theorem power_collision (p M : Nat) (h : p ∣ M) (k : Nat) :
    p ∣ M ^ (k+1) := by
  rw [Nat.pow_succ]
  obtain ⟨q,hq⟩:=h
  exact ⟨M^k*q,by rw [hq]; ac_rfl⟩

theorem residual_zero {ι : Type} (count : ι → Nat) (Sat : ι → Prop)
    (negative : ι → Prop) (exact : ∀ i, Sat i ↔ 0 < count i)
    (zeros : ∀ i, negative i → count i = 0) :
    ¬ ∃ i, negative i ∧ Sat i := by
  rintro ⟨i,hn,hs⟩
  have h:=(exact i).mp hs
  rw [zeros i hn] at h
  omega

theorem indistinct_zero (M : Nat) (hM : 0 < M)
    (p : Nat → Nat) (h : ∀ j, p j ∣ M) :
    M ≠ 0 ∧ ∀ j, M % p j = 0 % p j := by
  refine ⟨Nat.ne_of_gt hM,?_⟩
  intro j
  simp [Nat.mod_eq_zero_of_dvd (h j)]

-- D2498 actual unit-weight anchored entry.
def entry (A V : Nat → Bool) (x y : Nat) : Bool :=
    xor (A x && A y) (decide (x=y) && V x)
theorem rank_one_from_refutation (A V : Nat→Bool) (h : ∀ x, V x=false) :
    ∀ x y, entry A V x y = (A x && A y) := by
  intro x y
  simp [entry,h]

theorem actual_two_by_two (A V : Nat→Bool) (a x : Nat)
    (ha : A a=true) (hv : V a=false) (hx : A x=false) (hw : V x=true)
    (hne : a≠x) :
    entry A V a a=true ∧ entry A V x x=true ∧
    entry A V a x=false ∧ entry A V x a=false := by
  simp [entry,ha,hv,hx,hw,hne,Ne.symm hne]

theorem duplicate_columns_kernel (b : Bool) :
    xor (b && true) (b && true)=false ∧
    xor (true && true) (false && true)=true := by cases b <;> decide

theorem rank_one_identity_impossible (a b c d : Bool)
    (h00 : (a&&c)=true) (h01 : (a&&d)=false)
    (h10 : (b&&c)=false) (h11 : (b&&d)=true) : False := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

-- D2506 literal clause semantics, weakening and resolution.
abbrev Lit := Nat × Bool
abbrev Clause := List Lit
def HoldsLit (w : Nat → Bool) (l : Lit) : Prop := w l.1 = l.2
def Holds (w : Nat → Bool) (c : Clause) : Prop := ∃ l ∈ c,HoldsLit w l

theorem weaken {w : Nat→Bool} {c d : Clause} (hc : Holds w c)
    (h : ∀ l∈c,l∈d) : Holds w d := by
  obtain ⟨l,hm,ht⟩:=hc
  exact ⟨l,h l hm,ht⟩

theorem resolve_sound {w : Nat→Bool} (v : Nat) (c d : Clause)
    (hc : Holds w ((v,true)::c)) (hd : Holds w ((v,false)::d)) :
    Holds w (c++d) := by
  cases hv:w v
  · obtain ⟨l,hm,ht⟩:=hc
    change w l.1=l.2 at ht
    rcases List.mem_cons.mp hm with h|h
    · subst l; simp [hv] at ht
    · exact ⟨l,List.mem_append_left _ h,ht⟩
  · obtain ⟨l,hm,ht⟩:=hd
    change w l.1=l.2 at ht
    rcases List.mem_cons.mp hm with h|h
    · subst l; simp [hv] at ht
    · exact ⟨l,List.mem_append_right _ h,ht⟩

def PathAgrees (w : Nat→Bool) (p : Clause) := ∀ l∈p,HoldsLit w l
def nogood (p : Clause) : Clause := p.map (fun l=>(l.1,!l.2))

theorem nogood_excludes {w : Nat→Bool} {p : Clause}
    (h : PathAgrees w p) : ¬ Holds w (nogood p) := by
  rintro ⟨l,hm,ht⟩
  obtain ⟨q,hq,rfl⟩:=List.mem_map.mp hm
  have hh:=h q hq
  change w q.1=q.2 at hh
  change w q.1=(!q.2) at ht
  rw [hh] at ht
  cases hq2:q.2 <;> simp [hq2] at ht

theorem branch_refutation {P : (Nat→Bool)→Prop} {path : Clause} (v : Nat)
    (h0 : ∀ w,PathAgrees w ((v,false)::path)→¬P w)
    (h1 : ∀ w,PathAgrees w ((v,true)::path)→¬P w) :
    ∀ w,PathAgrees w path→¬P w := by
  intro w h
  cases hv:w v
  · apply h0 w
    intro l hl
    rcases List.mem_cons.mp hl with rfl|hm
    · exact hv
    · exact h l hm
  · apply h1 w
    intro l hl
    rcases List.mem_cons.mp hl with rfl|hm
    · exact hv
    · exact h l hm

def chainLeaves : Nat → Nat
  | 0 => 1
  | 1 => 1
  | n+2 => chainLeaves (n+1)+1
theorem chain_bound (n : Nat) : chainLeaves (n+1)=n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [chainLeaves,ih]

theorem negative_residual {I W : Type} (Unmarked : I→Prop) (Val : I→W→Prop)
    (refuted : ∀ i,Unmarked i→∀ w,¬Val i w) :
    ¬ ∃ (i : I) (w : W), Unmarked i ∧ Val i w := by
  rintro ⟨i,w,hi,hw⟩
  exact refuted i hi w hw

#print axioms eventually_mark
#print axioms saturated_residual_no_positive
#print axioms untouched_block_divides
#print axioms power_collision
#print axioms residual_zero
#print axioms indistinct_zero
#print axioms rank_one_from_refutation
#print axioms actual_two_by_two
#print axioms duplicate_columns_kernel
#print axioms rank_one_identity_impossible
#print axioms weaken
#print axioms resolve_sound
#print axioms nogood_excludes
#print axioms branch_refutation
#print axioms chain_bound
#print axioms negative_residual
end DRecovery
