import Std
set_option linter.unusedVariables false
namespace R2377

def codeAt {Q B T : Nat} (rank : Fin Q → Fin B → Bool)
    (state : Fin T → Fin Q) (j : Fin B) (t : Fin T) : Bool :=
  rank (state t) j

def oldStateOf {Q B T : Nat} (rank : Fin Q → Fin B → Bool)
    (A : Fin B → Fin T → Bool) (t : Fin T) (s : Fin Q) : Prop :=
  ∀ j, A j t = rank s j

theorem state_roundtrip {Q B T : Nat} (rank : Fin Q → Fin B → Bool)
    (state : Fin T → Fin Q)
    (hinj : ∀ x y, (∀ j, rank x j = rank y j) → x = y)
    (t : Fin T) (s : Fin Q) :
    oldStateOf rank (codeAt rank state) t s ↔ state t = s := by
  constructor
  · intro h
    exact hinj (state t) s h
  · intro h j
    simp [codeAt, h]

theorem binary_roundtrip {Q B T : Nat} (rank : Fin Q → Fin B → Bool)
    (A : Fin B → Fin T → Bool)
    (state : Fin T → Fin Q)
    (hmatch : ∀ t, oldStateOf rank A t (state t))
    (j : Fin B) (t : Fin T) :
    codeAt rank state j t = A j t :=
  (hmatch t j).symm

def transpose {T C : Nat} (X : Fin T → Fin C → Bool)
    (c : Fin C) (t : Fin T) : Bool := X t c

theorem transpose_twice {T C : Nat} (X : Fin T → Fin C → Bool)
    (t : Fin T) (c : Fin C) : transpose (transpose X) t c = X t c := rfl

def cellPlane {T K C : Nat} (X : Fin T → Fin K → Fin C → Fin 2 → Bool)
    (k : Fin K) (j : Fin 2) (i : Fin C) (t : Fin T) := X t k i j

theorem cell_plane_inverse {T K C : Nat}
    (X : Fin T → Fin K → Fin C → Fin 2 → Bool)
    (t : Fin T) (k : Fin K) (i : Fin C) (j : Fin 2) :
    cellPlane X k j i t = X t k i j := rfl

def chrono (T C t c : Nat) := t*C+c
def column (T C t c : Nat) := c*T+t

theorem column_inj {T C t c u d : Nat}
    (ht : t<T) (hu : u<T)
    (he : column T C t c = column T C u d) : c=d ∧ t=u := by
  unfold column at he
  by_cases hh : c<d
  · have hp : c+1≤d := by omega
    have hm := Nat.mul_le_mul_right T hp
    simp only [Nat.add_mul, Nat.one_mul] at hm
    omega
  · by_cases hh' : d<c
    · have hp : d+1≤c := by omega
      have hm := Nat.mul_le_mul_right T hp
      simp only [Nat.add_mul, Nat.one_mul] at hm
      omega
    · have hcd : c=d := by omega
      subst d
      exact ⟨rfl, by omega⟩

theorem column_bound {T C t c : Nat} (ht : t<T) (hc : c<C) :
    column T C t c < C*T := by
  unfold column
  have hp : c+1≤C := by omega
  have hm := Nat.mul_le_mul_right T hp
  simp only [Nat.add_mul, Nat.one_mul] at hm
  omega

def FirstTerminal {T : Nat} (Q : Nat) (state : Nat → Nat) (yes : Bool) : Prop :=
    0<T ∧ (∀ t<T, state t<Q) ∧ state T=(if yes then Q else Q+1)

theorem preserve_first_terminal {T Q : Nat} {old new : Nat → Nat} {yes : Bool}
    (same : ∀ t≤T, old t = new t)
    (h : FirstTerminal (T:=T) Q old yes) :
    FirstTerminal (T:=T) Q new yes := by
  rcases h with ⟨hT,hLive,hEnd⟩
  refine ⟨hT,?_,?_⟩
  · intro t ht
    rw [← same t (by omega)]
    exact hLive t ht
  · rw [← same T (by omega)]
    exact hEnd

theorem supplied_clock {T d : Nat} {Old Alt Clock Val : Prop}
    (hmap : Alt → Old)
    (h : Alt ∧ Clock ∧ Val) : Old ∧ Clock ∧ Val :=
  ⟨hmap h.1,h.2⟩

#print axioms state_roundtrip
#print axioms binary_roundtrip
#print axioms transpose_twice
#print axioms cell_plane_inverse
#print axioms column_inj
#print axioms column_bound
#print axioms preserve_first_terminal
#print axioms supplied_clock
end R2377
