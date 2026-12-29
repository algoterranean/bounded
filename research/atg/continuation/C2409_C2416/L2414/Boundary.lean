import Std
namespace L2414

theorem max_pack {I Pack : Type} (good : Pack→Prop) (size : Pack→Nat)
    (member : Pack→I→Prop) (positive : I→Prop)
    (reflect : ∀ p i,good p→member p i→positive i)
    (extend : ∀ p i,good p→positive i→¬member p i→
       ∃ p',good p'∧size p<size p')
    (p : Pack) (hp : good p)
    (maximal : ∀ p',good p'→size p'≤size p) :
    ∀ i,member p i↔positive i := by
  intro i
  constructor
  · exact reflect p i hp
  · intro hi
    classical
    by_cases hm : member p i
    · exact hm
    · obtain ⟨p',hg,hs⟩:=extend p i hp hi hm
      have hh:=maximal p' hg
      omega

theorem first_drop (Y : Nat→Bool) (m : Nat) (h0 : Y 0=true)
    (h1 : Y (m+1)=false) :
    ∃ j≤m,Y j=true ∧ Y (j+1)=false := by
  induction m with
  | zero => exact ⟨0,by omega,h0,h1⟩
  | succ m ih =>
    cases h : Y (m+1) with
    | false =>
      obtain ⟨j,hj,hp,hn⟩:=ih h
      exact ⟨j,by omega,hp,hn⟩
    | true => exact ⟨m+1,by omega,h,h1⟩

theorem boundary_max (Y : Nat→Bool) {P : Type} (good : P→Prop)
    (size : P→Nat) (j : Nat)
    (reflect : ∀ k,Y k=true↔∃ p,good p∧k≤size p)
    (hp : Y j=true) (hn : Y (j+1)=false) :
    ∃ p,good p∧size p=j ∧ ∀ q,good q→size q≤size p := by
  obtain ⟨p,hg,hs⟩:=(reflect j).mp hp
  have upper : ∀ q,good q→size q≤j := by
    intro q hq
    by_cases h : size q≤j
    · exact h
    · have htrue := (reflect (j+1)).mpr ⟨q,hq,by omega⟩
      rw [hn] at htrue
      contradiction
  have he:=upper p hg
  refine ⟨p,hg,by omega,?_⟩
  intro q hq
  exact Nat.le_trans (upper q hq) hs

theorem bounded_advice_find {W : Type} (f : Nat→W) (check : W→Bool)
    (cands : List Nat) (k : Nat) (hk : k∈cands) (hp : check (f k)=true) :
    ∃ j∈cands, check (f j)=true := ⟨k,hk,hp⟩

-- If a fixed first-hit selector exists on every input, its stage bound is
-- bounded by that fixed descriptor, but no bound on all input indices follows.
theorem stage_bound (T : Nat→Nat→Nat) (f : Nat→Nat)
    (i : Nat) (H : ∀ n, T n (f n)≤(n+2)^i) :
    ∃ c,∀ n,T n (f n)≤(n+2)^c := ⟨i,H⟩

theorem late_stage_lower (n s : Nat) (times : Nat→Nat)
    (late : ∀ i≤s,(n+2)^i≤times i) :
    (n+2)^s≤times s :=
  late s (Nat.le_refl _)

#print axioms max_pack
#print axioms first_drop
#print axioms boundary_max
#print axioms bounded_advice_find
#print axioms stage_bound
#print axioms late_stage_lower
end L2414
