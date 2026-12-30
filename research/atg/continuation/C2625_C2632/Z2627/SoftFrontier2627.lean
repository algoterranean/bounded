import EFNative2545

namespace SoftFrontier2627
open EFNative2545

def restrict (x : Nat) (a : Bool) : Form → Form
  | .bot => .bot
  | .top => .top
  | .var y => if x=y then (if a then .top else .bot) else .var y
  | .neg f => .neg (restrict x a f)
  | .disj f g => .disj (restrict x a f) (restrict x a g)
  | .conj f g => .conj (restrict x a f) (restrict x a g)
  | .imp f g => .imp (restrict x a f) (restrict x a g)
  | .iff f g => .iff (restrict x a f) (restrict x a g)

theorem restrict_eval (x : Nat) (a : Bool) (v : Nat → Bool) (f : Form) :
    ev v (restrict x a f) = ev (fun j=>if x=j then a else v j) f := by
  induction f with
  | bot => rfl
  | top => rfl
  | var y =>
    by_cases h : x=y
    · cases a <;> simp [restrict,ev,h]
    · simp [restrict,ev,h]
  | neg f ih => simp [restrict,ev,ih]
  | disj f g i j => simp [restrict,ev,i,j]
  | conj f g i j => simp [restrict,ev,i,j]
  | imp f g i j => simp [restrict,ev,i,j]
  | iff f g i j => simp [restrict,ev,i,j]

theorem restriction_taut (f : Form) (x : Nat) (a : Bool)
    (taut : ∀ v, ev v f=true) :
    ∀ v, ev v (restrict x a f)=true := by
  intro v
  rw [restrict_eval]
  exact taut _

/-- Exact actual-formula Shannon implication; constructing its
polynomial EF derivation is the external ordinary case-split transport. -/
theorem shannon_taut (f : Form) (x : Nat) (v : Nat→Bool) :
    ev v (.imp (.conj (restrict x false f) (restrict x true f)) f) = true := by
  simp only [ev,restrict_eval]
  have he : (fun j=>if x=j then v x else v j)=v := by
    funext j
    by_cases h : x=j
    · subst j; simp
    · simp [h]
  cases h : v x
  · rw [h] at he
    rw [he]
    cases ev v f <;> simp
  · rw [h] at he
    rw [he]
    cases ev v f <;> simp

/-- Abstract exact proof-length middle-value kernel. Cost is shortest
ordinary EF proof length; child is restriction followed by actual padding.
Join is the polynomial EF case-split proof transport, not a new axiom
inside the claimed bounded-arithmetic model. -/
theorem middle_value {F : Type} (rank cost : F → Nat) (eligible : F → Prop)
    (child : F → Bool → F) (b upper : Nat)
    (terminal : ∀ f, eligible f → rank f=0 → cost f≤b)
    (child_ok : ∀ f, eligible f → rank f>0 →
      ∀ a, eligible (child f a) ∧ rank (child f a)<rank f)
    (join : ∀ f, eligible f → rank f>0 →
      cost (child f false)≤b → cost (child f true)≤b → cost f≤upper) :
    ∀ f,eligible f → b<cost f → ∃ g,eligible g ∧ b<cost g ∧ cost g≤upper := by
  have aux : ∀ n f,rank f≤n → eligible f → b<cost f →
      ∃ g,eligible g ∧ b<cost g ∧ cost g≤upper := by
    intro n
    induction n with
    | zero =>
      intro f h hf hb
      have hz : rank f=0 := by omega
      exact False.elim (Nat.not_lt_of_ge (terminal f hf hz) hb)
    | succ n ih =>
      intro f h hf hb
      by_cases hupper : cost f≤upper
      · exact ⟨f,hf,hb,hupper⟩
      · have hpos : rank f>0 := by
          by_cases hz : rank f=0
          · exact False.elim (Nat.not_lt_of_ge (terminal f hf hz) hb)
          · omega
        by_cases h0 : b<cost (child f false)
        · obtain ⟨he,hr⟩:=child_ok f hf hpos false
          exact ih (child f false) (by omega) he h0
        · by_cases h1 : b<cost (child f true)
          · obtain ⟨he,hr⟩:=child_ok f hf hpos true
            exact ih (child f true) (by omega) he h1
          · exact False.elim (hupper (join f hf hpos (by omega) (by omega)))
  intro f hf hb
  exact aux (rank f) f (Nat.le_refl _) hf hb

#print axioms restrict_eval
#print axioms restriction_taut
#print axioms shannon_taut
#print axioms middle_value
end SoftFrontier2627
