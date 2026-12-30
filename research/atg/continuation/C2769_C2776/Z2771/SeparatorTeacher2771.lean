import Std

namespace Z2771

inductive Tree where
  | leaf (b : Bool)
  | branch (left right : Tree)
  deriving DecidableEq, Repr

def sat : Tree → Bool
  | .leaf b => b
  | .branch l r => sat l || sat r

def evalPath : Tree → List Bool → Bool
  | .leaf b, [] => b
  | .branch l _, false::xs => evalPath l xs
  | .branch _ r, true::xs => evalPath r xs
  | _, _ => false

/-- The separator never rejects a satisfiable instance. True on an
    unsatisfiable instance is the canonical-pair hard-TAUT case. -/
def Complete (D : Tree → Bool) :=
  ∀ t, sat t = true → D t = true

inductive Cert (D : Tree → Bool) (t : Tree) where
  | reject : sat t = false → D t = false → Cert D t
  | witness (p : List Bool) : evalPath t p = true → Cert D t
  | hard (u : Tree) : sat u = false → D u = true → Cert D t

theorem reject_sound (D : Tree → Bool) (hc : Complete D)
    (t : Tree) (hd : D t = false) : sat t = false := by
  cases h : sat t with
  | false => rfl
  | true => rw [hc t h] at hd; contradiction

def search (D : Tree → Bool) (hc : Complete D) : (t : Tree) → Cert D t
  | .leaf b =>
    if h : D (.leaf b) = false then .reject (reject_sound D hc _ h) h
    else
      match b with
      | true => .witness [] rfl
      | false => .hard (.leaf false) rfl (by cases hd : D (.leaf false) <;> simp_all)
  | .branch l r =>
    if h : D (.branch l r) = false then .reject (reject_sound D hc _ h) h
    else if hl : D l = true then
      match search D hc l with
      | .reject _ hd => by rw [hl] at hd; contradiction
      | .witness p hv => .witness (false::p) hv
      | .hard u hu hd => .hard u hu hd
    else if hr : D r = true then
      match search D hc r with
      | .reject _ hd => by rw [hr] at hd; contradiction
      | .witness p hv => .witness (true::p) hv
      | .hard u hu hd => .hard u hu hd
    else
      .hard (.branch l r)
        (by
          have hlf : D l = false := by cases hd : D l <;> simp_all
          have hrf : D r = false := by cases hd : D r <;> simp_all
          change (sat l || sat r) = false
          rw [reject_sound D hc l hlf, reject_sound D hc r hrf]
          rfl)
        (by cases hd : D (.branch l r) <;> simp_all)

def LeafValid (D : Tree → Bool) (t : Tree) (c : Cert D t) : Prop :=
  match c with
  | .reject _ _ => sat t = false
  | .witness p _ => evalPath t p = true
  | .hard u _ _ => sat u = false ∧ D u = true

theorem cert_valid {D : Tree → Bool} {t : Tree} (c : Cert D t) :
    LeafValid D t c := by cases c <;> simp_all [LeafValid]

theorem cannot_reject_true {D : Tree → Bool} {t : Tree}
    (h : D t = true) (c : Cert D t) :
    match c with | .reject _ _ => False | _ => True := by
  cases c with
  | reject _ hd => rw [h] at hd; contradiction
  | witness => trivial
  | hard => trivial

theorem adjacent_boundary (sign : Nat → Bool) (n : Nat)
    (h0 : sign 0 = true) (hn : sign n = false) :
    ∃ i, i < n ∧ sign i = true ∧ sign (i+1) = false := by
  induction n with
  | zero => rw [h0] at hn; contradiction
  | succ n ih =>
      cases h : sign n with
      | false =>
        obtain ⟨i,hi,h1,h2⟩ := ih h
        exact ⟨i,by omega,h1,h2⟩
      | true => exact ⟨n,by omega,h,hn⟩

theorem enumerate_image {W : Type} (len : W → Nat) (H : Nat → W)
    (paid : ∀ a, a ≤ len (H a)) (f : W) :
    (∃ a, H a = f) ↔ ∃ a, a ≤ len f ∧ H a = f := by
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨a,paid a,rfl⟩
  · rintro ⟨a,_,h⟩; exact ⟨a,h⟩

theorem sparse_block_enumerator (b : List Bool) (i : Bool) :
    (if i then b else List.replicate b.length false).length = b.length := by
  cases i <;> simp

#print axioms reject_sound
#print axioms search
#print axioms cert_valid
#print axioms cannot_reject_true
#print axioms adjacent_boundary
#print axioms enumerate_image
#print axioms sparse_block_enumerator
end Z2771
