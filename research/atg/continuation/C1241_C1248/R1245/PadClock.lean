-- Reconstructed component source; not replayed after reset.
import Std
set_option autoImplicit false
namespace R1245
structure Timed (S : Type) where
  data : S
  count : Nat
  halted : Bool
def step {S : Type} (T : Nat) (advance : S → S) (done : S → Bool)
    (s : Timed S) : Timed S :=
  if s.halted then s
  else if s.count = T then {s with halted := true}
  else {data := if done s.data then s.data else advance s.data,
        count := s.count+1, halted := false}
def exec {S : Type} (T : Nat) (advance : S → S) (done : S → Bool)
    (init : S) : Nat → Timed S
  | 0 => ⟨init,0,false⟩
  | t+1 => step T advance done (exec T advance done init t)
theorem live_clock {S : Type} (T : Nat) (advance : S → S) (done : S → Bool)
    (init : S) (t : Nat) (h : t ≤ T) :
    (exec T advance done init t).count = t ∧
    (exec T advance done init t).halted = false := by
  induction t with
  | zero => exact ⟨rfl,rfl⟩
  | succ t ih =>
    have hh : t ≤ T := by omega
    obtain ⟨hc,hhlt⟩ := ih hh
    have hn : t ≠ T := by omega
    simp [exec,step,hc,hhlt,hn]
theorem first_terminal {S : Type} (T : Nat) (advance : S → S) (done : S → Bool)
    (init : S) :
    (exec T advance done init (T+1)).halted = true ∧
    ∀ t, t<T+1 → (exec T advance done init t).halted = false := by
  obtain ⟨hc,hl⟩ := live_clock T advance done init T (by omega)
  constructor
  · simp [exec,step,hc,hl]
  · intro t ht
    exact (live_clock T advance done init t (by omega)).2
theorem done_frozen {S : Type} (T : Nat) (advance : S → S) (done : S → Bool)
    (init : S) (p : Nat) (hd : done (exec T advance done init p).data = true)
    (t : Nat) (ht : p ≤ t) :
    (exec T advance done init t).data = (exec T advance done init p).data := by
  induction t with
  | zero =>
    have hp : p=0 := by omega
    subst p
    rfl
  | succ t ih =>
    by_cases h : p=t+1
    · rw [h]
    · have hpt : p≤t := by omega
      have he := ih hpt
      have hdone : done (exec T advance done init t).data = true := he ▸ hd
      rw [exec]
      unfold step
      split
      · exact he
      · split
        · exact he
        · simp [he]
theorem same_suffix_data {S : Type} (T p1 p2 t : Nat)
    (a1 a2 : S → S) (d1 d2 : S → Bool) (i1 i2 : S)
    (h1 : d1 (exec T a1 d1 i1 p1).data = true)
    (h2 : d2 (exec T a2 d2 i2 p2).data = true)
    (hclean : (exec T a1 d1 i1 p1).data = (exec T a2 d2 i2 p2).data)
    (ht1 : p1 ≤ t) (ht2 : p2 ≤ t) :
    (exec T a1 d1 i1 t).data = (exec T a2 d2 i2 t).data := by
  rw [done_frozen T a1 d1 i1 p1 h1 t ht1,
      done_frozen T a2 d2 i2 p2 h2 t ht2,hclean]
theorem same_suffix_clock {S : Type} (T p1 p2 t : Nat)
    (a1 a2 : S → S) (d1 d2 : S → Bool) (i1 i2 : S)
    (h1 : d1 (exec T a1 d1 i1 p1).data = true)
    (h2 : d2 (exec T a2 d2 i2 p2).data = true)
    (hclean : (exec T a1 d1 i1 p1).data = (exec T a2 d2 i2 p2).data)
    (ht1 : p1 ≤ t) (ht2 : p2 ≤ t) (hT : t ≤ T) :
    (exec T a1 d1 i1 t).data = (exec T a2 d2 i2 t).data ∧
    (exec T a1 d1 i1 t).count = (exec T a2 d2 i2 t).count ∧
    (exec T a1 d1 i1 t).halted = (exec T a2 d2 i2 t).halted := by
  obtain ⟨hc1,hl1⟩ := live_clock T a1 d1 i1 t hT
  obtain ⟨hc2,hl2⟩ := live_clock T a2 d2 i2 t hT
  exact ⟨same_suffix_data T p1 p2 t a1 a2 d1 d2 i1 i2 h1 h2 hclean ht1 ht2,
     hc1.trans hc2.symm,hl1.trans hl2.symm⟩
end R1245
