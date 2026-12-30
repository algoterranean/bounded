import Std
namespace ATG.Frontier2481
def Infinite (S : Nat → Prop) : Prop := ∀ n, ∃ m, n ≤ m ∧ S m
def EventuallyOn (S : Nat → Prop) (p : Nat → Prop) : Prop := ∃ n, ∀ m, n ≤ m → S m → p m
def Jump (C : Nat → Nat → Nat → Prop) (d e m : Nat) : Prop := ∃ i, C e m i ∧ ¬ C d m i
def Monotone (C : Nat → Nat → Nat → Prop) : Prop := ∀ d e m i, d ≤ e → C d m i → C e m i
def Plateau (C : Nat → Nat → Nat → Prop) (S : Nat → Prop) (d : Nat) : Prop :=
  ∀ e, d ≤ e → EventuallyOn S (fun m => ¬ Jump C d e m)
theorem jump_trans_right {C} (h : Monotone C) {d e f m}
    (hef : e ≤ f) : Jump C d e m → Jump C d f m := by
  intro ⟨i, hi, hn⟩; exact ⟨i, h e f m i hef hi, hn⟩
theorem no_jump_eq {C} (h : Monotone C) {d e m} (hde : d ≤ e) :
    ¬ Jump C d e m ↔ ∀ i, C d m i ↔ C e m i := by
  classical
  constructor
  · intro hn i
    exact ⟨h d e m i hde, fun hi => by
      apply Classical.byContradiction
      intro hh
      exact hn ⟨i, hi, hh⟩⟩
  · intro he ⟨i, hi, hn⟩; exact hn ((he i).mpr hi)
theorem not_eventual_iff_infinite (S p : Nat → Prop) :
    (¬ EventuallyOn S p) ↔ Infinite (fun m => S m ∧ ¬ p m) := by
  classical
  unfold EventuallyOn Infinite
  constructor
  · intro h n
    apply Classical.byContradiction
    intro hn
    apply h
    refine ⟨n, ?_⟩
    intro m hm hs
    apply Classical.byContradiction
    intro hp
    exact hn ⟨m, hm, hs, hp⟩
  · intro h ⟨n, hn⟩
    obtain ⟨m, hm, hs, hp⟩ := h n
    exact hp (hn m hm hs)
theorem not_plateau_has_jump {C S d} (hn : ¬ Plateau C S d) :
    ∃ e, d < e ∧ Infinite (fun m => S m ∧ Jump C d e m) := by
  classical
  have hex : ∃ e, d ≤ e ∧ ¬ EventuallyOn S (fun m => ¬ Jump C d e m) := by
    apply Classical.byContradiction
    intro h
    apply hn
    intro e hde
    apply Classical.byContradiction
    intro hh
    exact h ⟨e,hde,hh⟩
  obtain ⟨e, hde, he⟩ := hex
  have hinf := (not_eventual_iff_infinite S (fun m => ¬ Jump C d e m)).mp he
  have hlt : d < e := by
    apply Classical.byContradiction
    intro h
    have h_eq : d = e := by omega
    subst e
    obtain ⟨m, _, _, hn⟩ := hinf 0
    have hj := Classical.byContradiction hn
    obtain ⟨i, hi, hf⟩ := hj
    exact hf hi
  exact ⟨e, hlt, fun n => by
    obtain ⟨m, hm, hs, hnn⟩ := hinf n
    exact ⟨m, hm, hs, Classical.byContradiction hnn⟩⟩
def Ladder (C : Nat → Nat → Nat → Prop) (S : Nat → Prop) : Nat → Nat → Prop
  | 0, _ => Infinite S
  | k+1, d => ∃ e, d < e ∧ Ladder C (fun m => S m ∧ Jump C d e m) k e
theorem no_plateau_ladder (C) (Good : (Nat → Prop) → Prop)
    (closed : ∀ S d e, Good S → Good (fun m => S m ∧ Jump C d e m))
    (no : ∀ S d, Good S → Infinite S → ¬ Plateau C S d) :
    ∀ k S d, Good S → Infinite S → Ladder C S k d := by
  intro k
  induction k with
  | zero => intro S d h hs; exact hs
  | succ k ih =>
    intro S d hg hs
    obtain ⟨e, hlt, hi⟩ := not_plateau_has_jump (no S d hg hs)
    exact ⟨e, hlt, ih _ e (closed S d e hg) hi⟩
theorem bounded_ladder_stabilizes (C) (Good : (Nat → Prop) → Prop)
    (closed : ∀ S d e, Good S → Good (fun m => S m ∧ Jump C d e m))
    (B d : Nat) (S : Nat → Prop) (hg : Good S) (hs : Infinite S)
    (bounded : ¬ Ladder C S (B+1) d) :
    ∃ T e, Good T ∧ Infinite T ∧ Plateau C T e := by
  classical
  apply Classical.byContradiction
  intro h
  have hno : ∀ T e, Good T → Infinite T → ¬ Plateau C T e := by
    intro T e ht hi hp
    exact h ⟨T,e,ht,hi,hp⟩
  exact bounded (no_plateau_ladder C Good closed hno _ S d hg hs)
theorem bounded_ladder_refines (C) (Good : (Nat → Prop) → Prop)
    (closed : ∀ S d e, Good S → Good (fun m => S m ∧ Jump C d e m))
    (B d : Nat) (S : Nat → Prop) (hg : Good S) (hs : Infinite S)
    (bounded : ¬ Ladder C S (B+1) d) :
    ∃ T e, Good T ∧ Infinite T ∧ (∀ m, T m → S m) ∧ Plateau C T e := by
  classical
  let G : (Nat → Prop) → Prop := fun T => Good T ∧ ∀ m, T m → S m
  have hclosed : ∀ T d e, G T → G (fun m => T m ∧ Jump C d e m) := by
    intro T x y ht
    exact ⟨closed T x y ht.1, fun m hm => ht.2 m hm.1⟩
  obtain ⟨T,e,ht,hi,hp⟩ := bounded_ladder_stabilizes C G hclosed B d S
    ⟨hg, fun _ h => h⟩ hs bounded
  exact ⟨T,e,ht.1,hi,ht.2,hp⟩
theorem density_repair_obstruction (S : Nat → Prop) (Mark Dense : Nat → Nat → Prop)
    (Repair : Nat → Nat → Nat → Prop)
    (covers : ∀ m i, S m → Dense m i → Mark m i)
    (accessible_dense : ∀ q, ∃ N, ∀ m i, N ≤ m → S m →
      ¬ Mark m i → Repair q m i → Dense m i) :
    ∀ q, EventuallyOn S (fun m => ¬ ∃ i, ¬ Mark m i ∧ Repair q m i) := by
  intro q
  obtain ⟨N,hN⟩:=accessible_dense q
  refine ⟨N, ?_⟩
  intro m hm hs ⟨i,hn,hr⟩
  exact hn (covers m i hs (hN m i hm hs hn hr))
theorem distinct_jump_rows {C} (h : Monotone C) {e f m i}
    (hef : e ≤ f) (hi : C e m i) (hn : ¬ C f m i) : False := hn (h e f m i hef hi)
#print axioms jump_trans_right
#print axioms no_jump_eq
#print axioms not_eventual_iff_infinite
#print axioms not_plateau_has_jump
#print axioms no_plateau_ladder
#print axioms bounded_ladder_stabilizes
#print axioms bounded_ladder_refines
#print axioms density_repair_obstruction
#print axioms distinct_jump_rows
end ATG.Frontier2481
