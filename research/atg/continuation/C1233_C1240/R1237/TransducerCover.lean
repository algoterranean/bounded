-- Reconstructed component source from retained context; not replayed after reset.
import Std
set_option autoImplicit false
namespace R1237
abbrev Word := List Bool
structure Stream (S : Type) where
  initial : S
  next : S → Bool → S
  emit : S → Bool → Word
  finish : S → Word
def runFrom {S : Type} (M : Stream S) (s : S) : Word → Word
  | [] => M.finish s
  | b::bs => M.emit s b ++ runFrom M (M.next s b) bs
def run {S : Type} (M : Stream S) (f : Word) : Word := runFrom M M.initial f
theorem encoding_runFrom {S T : Type} (M : Stream S) (N : Stream T)
    (e : S → T) (hnext : ∀ s b, e (M.next s b) = N.next (e s) b)
    (hemit : ∀ s b, M.emit s b = N.emit (e s) b)
    (hfinish : ∀ s, M.finish s = N.finish (e s))
    (s : S) (f : Word) :
    runFrom M s f = runFrom N (e s) f := by
  induction f generalizing s with
  | nil => exact hfinish s
  | cons b bs ih => simp only [runFrom, hemit, ih, hnext]
theorem encoding_run {S T : Type} (M : Stream S) (N : Stream T)
    (e : S → T) (hinit : e M.initial = N.initial)
    (hnext : ∀ s b, e (M.next s b) = N.next (e s) b)
    (hemit : ∀ s b, M.emit s b = N.emit (e s) b)
    (hfinish : ∀ s, M.finish s = N.finish (e s)) (f : Word) :
    run M f = run N f := by
  unfold run
  rw [← hinit]
  exact encoding_runFrom M N e hnext hemit hfinish _ _
def Cover (V : Word → Word → Prop) (K : Word → Prop)
    (D : Word → Word) : Prop := ∀ f, K f → V f (D f)
theorem no_affordable_cover (V : Word → Word → Prop) (K : Word → Prop)
    (B q : Nat) (M : Stream (Fin q)) (hq : q ≤ B)
    (fail : ∀ (s : Nat) (N : Stream (Fin s)), s ≤ B →
      ∃ f, K f ∧ ¬ V f (run N f)) :
    ¬ Cover V K (run M) := by
  intro h
  obtain ⟨f,hf,hno⟩ := fail q M hq
  exact hno (h f hf)
theorem binary_rep_dimension (V : Word → Word → Prop) (K : Word → Prop)
    (B r : Nat) (M : Stream (Fin (2^r))) (h : Cover V K (run M))
    (fail : ∀ (s : Nat) (N : Stream (Fin s)), s ≤ B →
      ∃ f, K f ∧ ¬ V f (run N f)) :
    B < 2^r := by
  by_cases hn : B < 2^r
  · exact hn
  · exact False.elim (no_affordable_cover V K B (2^r) M (by omega) fail h)
def constM (w : Word) : Stream (Fin 1) where
  initial := 0
  next := fun _ _ => 0
  emit := fun _ _ => []
  finish := fun _ => w
theorem arbitrary_support_constant_cover (K : Word → Prop) (w : Word)
    (V : Word → Word → Prop) (h : ∀ f, K f → V f w) :
    Cover V K (run (constM w)) := by
  intro f hf
  have hrun : ∀ (s : Fin 1) (f : Word),
    runFrom (constM w) s f = w := by
    intro s f
    induction f generalizing s with
    | nil => rfl
    | cons b bs ih => simpa only [runFrom, constM, List.nil_append] using ih 0
  unfold run
  rw [hrun]
  exact h f hf
end R1237
