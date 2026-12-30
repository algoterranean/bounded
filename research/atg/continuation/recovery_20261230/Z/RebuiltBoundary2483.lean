import Std
/-! Rebuilt representative Z2483 logic. Not byte-identical and no native imports. -/
namespace RebuiltBoundary2483
abbrev Pred := Nat → Prop
def Inf (S : Pred) : Prop := ∀ n, ∃ m, n ≤ m ∧ S m

theorem same_checker_receipt {W : Type}
    (Val : W → W → Prop) (R : Nat → W → W → Prop)
    (FP : (Nat → W) → Prop) (g : Nat → W) (S : Pred)
    (safe : ∀ h : Nat → W, FP h → ∃ N, ∀ m ≥ N, ∀ F c,
      R m F c → ¬ Val F (h m))
    (scalar :
      (∃ h : Nat → W, FP h ∧ Inf (fun m=>S m ∧ Val (g m) (h m))) ∨
      (∃ c : Nat → W, FP c ∧ Inf (fun m=>S m ∧ R m (g m) (c m))))
    (oldF oldC : Nat → W)
    (oldR : ∀ m, S m → R m (oldF m) (oldC m))
    (lift : ∀ h : Nat → W, FP h → ∃ h' : Nat → W, FP h' ∧
      ∀ m, S m → Val (g m) (h m) → Val (oldF m) (h' m)) :
    ∃ c : Nat → W, FP c ∧ Inf (fun m=>S m ∧ R m (g m) (c m)) := by
  rcases scalar with hp|hn
  · obtain ⟨h,hh,hInf⟩:=hp
    obtain ⟨h',hh',hl⟩:=lift h hh
    obtain ⟨N,hN⟩:=safe h' hh'
    obtain ⟨m,hm,hS,hV⟩:=hInf N
    exact False.elim (hN m hm (oldF m) (oldC m) (oldR m hS) (hl m hS hV))
  · exact hn

theorem pind_forces_boundary {X : Type} (A : X → Prop) (half : X → X)
    (zero t : X) (pind : (A zero ∧ ∀ x, A (half x) → A x) → ∀ x, A x)
    (h0 : A zero) (ht : ¬ A t) : ∃ x, A (half x) ∧ ¬ A x := by
  classical
  apply Classical.byContradiction
  intro hn
  apply ht
  apply pind ⟨h0,?_⟩ t
  intro x hx
  apply Classical.byContradiction
  intro hfalse
  exact hn ⟨x,hx,hfalse⟩

theorem covered_negative {W : Type} (L : Pred → Prop)
    (Val : W → W → Prop) (R : Nat → W → W → Prop)
    (FP : (Nat → W) → Prop) (g : Nat → W)
    (coverage :
      (∃ h, FP h ∧ L (fun m=>Val (g m) (h m))) ∨
      (∃ c, FP c ∧ L (fun m=>R m (g m) (c m))))
    (noWitness : ¬ ∃ h, FP h ∧ L (fun m=>Val (g m) (h m))) :
    ∃ c, FP c ∧ L (fun m=>R m (g m) (c m)) := by
  exact coverage.resolve_left noWitness

def RecordHigh (S : Pred) (k : Nat → Nat) (m : Nat) : Prop :=
  S m ∧ ∀ n < m, S n → k n < k m

theorem record_strict (S : Pred) (k : Nat → Nat) {m n : Nat}
    (hm : RecordHigh S k m) (hn : RecordHigh S k n) (hlt:m<n) : k m<k n :=
  hn.2 m hlt hm.1

theorem record_injective (S : Pred) (k : Nat → Nat) {m n : Nat}
    (hm : RecordHigh S k m) (hn : RecordHigh S k n) (he:k m=k n) : m=n := by
  by_cases hmn:m<n
  · have h:=record_strict S k hm hn hmn
    omega
  · by_cases hnm:n<m
    · have h:=record_strict S k hn hm hnm
      omega
    · omega

def Bounded (L : Pred → Prop) (k : Nat → Nat) : Prop :=
  ∃ K, L (fun m=>k m<K)

theorem bounded_successor (L : Pred → Prop)
    (mono : ∀ S T, (∀ m, S m→T m) → L S → L T)
    (k : Nat → Nat) (h : Bounded L (fun m=>k m-1)) : Bounded L k := by
  obtain ⟨K,hK⟩:=h
  refine ⟨K+1,mono _ _ ?_ hK⟩
  intro m hm
  change k m-1<K at hm
  change k m<K+1
  omega

theorem identity_unbounded (L : Pred → Prop)
    (inter : ∀ S T, L S → L T → L (fun m=>S m∧T m))
    (mono : ∀ S T, (∀ m,S m→T m) → L S→L T)
    (proper : ¬ L (fun _=>False)) (tail : ∀ n,L (fun m=>n≤m)) :
    ¬ Bounded L id := by
  rintro ⟨K,hK⟩
  apply proper
  exact mono _ _ (fun m hm=>Nat.not_lt_of_ge hm.2 hm.1) (inter _ _ hK (tail K))

#print axioms same_checker_receipt
#print axioms pind_forces_boundary
#print axioms covered_negative
#print axioms record_injective
#print axioms bounded_successor
#print axioms identity_unbounded
end RebuiltBoundary2483
