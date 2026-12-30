import Std
namespace Root2575

def PrefixValid {Cell : Type} (init : Cell → Bool)
    (step : (Cell → Bool) → Cell → Bool) (w : Nat → Cell → Bool) (h : Nat) : Prop :=
  (∀ c, w 0 c = init c) ∧ ∀ t, t<h → ∀ c, w (t+1) c = step (w t) c

/-- Only the single new physical row is changed. Earlier and future
rows are not recomputed. -/
def extend {Cell : Type} (step : (Cell → Bool) → Cell → Bool)
    (w : Nat → Cell → Bool) (h : Nat) : Nat → Cell → Bool :=
  fun t c => if t=h+1 then step (w h) c else w t c

theorem extend_earlier {Cell : Type} (step : (Cell → Bool) → Cell → Bool)
    (w : Nat → Cell → Bool) (h t : Nat) (ht : t≤h) :
    extend step w h t = w t := by
  funext c
  have hn : t ≠ h+1 := by omega
  simp [extend,hn]

theorem extend_prefix {Cell : Type} (init : Cell → Bool)
    (step : (Cell → Bool) → Cell → Bool) (w : Nat → Cell → Bool) (h : Nat)
    (valid : PrefixValid init step w h) :
    PrefixValid init step (extend step w h) (h+1) := by
  constructor
  · intro c
    have hh := congrFun (extend_earlier step w h 0 (Nat.zero_le _)) c
    exact hh.trans (valid.1 c)
  · intro t ht c
    by_cases he : t=h
    · subst t
      have hh := extend_earlier step w h h (Nat.le_refl _)
      simp [extend,hh]
      -- preceding simplification can close by direct rewriting
    · have hn : t<h := by omega
      have h1 := congrFun (extend_earlier step w h (t+1) (by omega)) c
      have h2 := extend_earlier step w h t (by omega)
      rw [h1,h2]
      exact valid.2 t hn c

/-- Prefix witness representation closed under a single local update
implies successor-closure of represented satisfiability. -/
theorem represented_successor {Cell : Type} (init : Cell → Bool)
    (step : (Cell → Bool) → Cell → Bool)
    (represented : (Nat → Cell → Bool) → Prop)
    (closed : ∀ w h, represented w → represented (extend step w h)) (h : Nat) :
    (∃ w, represented w ∧ PrefixValid init step w h) →
    ∃ w, represented w ∧ PrefixValid init step w (h+1) := by
  rintro ⟨w,hr,hv⟩
  exact ⟨extend step w h,closed _ _ hr,extend_prefix init step w h hv⟩

/-- A represented first-terminal verdict agrees with the ambient YES
existential, even if ambient has more strings/histories. -/
theorem ambient_yes_equiv {F : Type} (sat : F → Prop)
    (termK termM : F → Bool → Prop)
    (up : ∀ f b, termK f b → termM f b)
    (unique : ∀ f b b', termM f b → termM f b' → b=b')
    (total : ∀ f, (termK f true ∧ sat f) ∨ (termK f false ∧ ¬sat f)) :
    ∀ f, termM f true ↔ sat f := by
  intro f
  rcases total f with ⟨h,hs⟩|⟨h,hs⟩
  · exact ⟨fun _=>hs,fun _=>up _ _ h⟩
  · constructor
    · intro hy
      exact False.elim (Bool.false_ne_true (unique f false true (up _ _ h) hy))
    · intro hy
      exact False.elim (hs hy)

/-- Standard finite induction kernel transported via least-counterexample
in the expanded ambient, not induction on external represented SAT. -/
theorem no_internal_boundary (Y : Nat → Prop) (T : Nat)
    (base : Y 0) (step : ∀ h, h<T → Y h → Y (h+1)) : Y T := by
  have hh : ∀ h, h≤T → Y h := by
    intro h
    induction h with
    | zero => intro _; exact base
    | succ h ih =>
      intro ht
      exact step h (by omega) (ih (by omega))
  exact hh T (Nat.le_refl _)

/-- Express the exact logical conflict, with the finite interval a
guard. Local satisfiability need not be internally definable.
An actual deterministic total verdict would make it so. -/
theorem guarded_actual_decider_impossible (Sat : Nat → Prop)
    (termK termM : Nat → Bool → Prop) (T : Nat)
    (up : ∀ h b, termK h b → termM h b)
    (unique : ∀ h b b', termM h b → termM h b' → b=b')
    (base : Sat 0) (successor : ∀ h, h<T → Sat h → Sat (h+1))
    (last : ¬Sat T) :
    ¬(∀ h, h≤T → (termK h true ∧ Sat h) ∨ (termK h false ∧ ¬Sat h)) := by
  intro total
  have yes : ∀ h, h≤T → (termM h true ↔ Sat h) := by
    intro h ht
    rcases total h ht with ⟨hr,hs⟩|⟨hr,hs⟩
    · exact ⟨fun _=>hs,fun _=>up _ _ hr⟩
    · exact ⟨fun hy=>False.elim (Bool.false_ne_true (unique _ _ _ (up _ _ hr) hy)),
             fun hy=>False.elim (hs hy)⟩
  have hy0 := (yes 0 (Nat.zero_le _)).mpr base
  have hstep : ∀ h, h<T → termM h true → termM (h+1) true := by
    intro h ht hv
    exact (yes (h+1) (by omega)).mpr (successor h ht ((yes h (by omega)).mp hv))
  exact last ((yes T (Nat.le_refl _)).mp (no_internal_boundary _ _ hy0 hstep))

/-- The paired dummy literal remains false and changes no clause
meaning; actual unary-stroke offset is arithmetic. -/
theorem paired_literal_sound (lit : Bool) : (lit || false) = lit := by
  cases lit <;> rfl

theorem paired_token_length (V v : Nat) (h : v<V) :
    (v+3)+(2*V-1-v+3)=2*V+5 := by omega

#print axioms extend_earlier
#print axioms extend_prefix
#print axioms represented_successor
#print axioms ambient_yes_equiv
#print axioms no_internal_boundary
#print axioms guarded_actual_decider_impossible
#print axioms paired_literal_sound
#print axioms paired_token_length
end Root2575
