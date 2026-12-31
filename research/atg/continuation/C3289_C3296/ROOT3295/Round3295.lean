import Std
namespace Root3295
/-- Replay source on the canonicalized chronological prefix, not on the
    old possibly noncanonical transcript. -/
def replay {X Z : Type} (W : List Z → X) (canon : X → Z → Z)
    (hist : List Z) : List Z → List Z
  | [] => []
  | z::zs => let z' := canon (W hist) z
             z' :: replay W canon (hist ++ [z']) zs

def passes {X Z : Type} (W : List Z → X) (Q : X → Z → Prop)
    (hist : List Z) : List Z → Prop
  | [] => True
  | z::zs => Q (W hist) z ∧ passes W Q (hist ++ [z]) zs

def passesCanonical {X Z : Type} (W : List Z → X) (Q : X → Z → Prop)
    (canon : X → Z → Z) (hist : List Z) : List Z → Prop
  | [] => True
  | z::zs => Q (W hist) z ∧ passesCanonical W Q canon (hist ++ [canon (W hist) z]) zs

theorem replayLength {X Z : Type} (W : List Z → X) (canon : X → Z → Z)
    (hist : List Z) (zs : List Z) : (replay W canon hist zs).length = zs.length := by
  induction zs generalizing hist with
  | nil => rfl
  | cons z zs ih => simp [replay,ih]

theorem replayPass {X Z : Type} (W : List Z → X) (Q : X → Z → Prop)
    (canon : X → Z → Z) (hcanon : ∀ x z, Q x z → Q x (canon x z))
    (hist zs : List Z) :
    passesCanonical W Q canon hist zs → passes W Q hist (replay W canon hist zs) := by
  induction zs generalizing hist with
  | nil => simp [passes,replay]
  | cons z zs ih =>
    intro h
    exact ⟨hcanon _ _ h.1,ih _ h.2⟩

/-- Every impossible r-round all-pass source remains impossible after
    chronological canonicalization, retaining actual paid reply checks. -/
theorem winningCanonical {X Z : Type} (W : List Z → X) (Q : X → Z → Prop)
    (canon : X → Z → Z) (hcanon : ∀ x z, Q x z → Q x (canon x z))
    (r : Nat) (winning : ∀ zs, zs.length=r → ¬passes W Q [] zs) :
    ∀ zs, zs.length=r → ¬passesCanonical W Q canon [] zs := by
  intro zs hz hpass
  have hl : (replay W canon [] zs).length=r := (replayLength W canon [] zs).trans hz
  exact winning _ hl (replayPass W Q canon hcanon [] zs hpass)

/-- Exact frame-size expression for three width-one matrices with
    unary layer count: polynomial bounded in physically paid base side. -/
theorem wireBound (j k n : Nat) (hj:j≤n) (hk:k≤2*n) :
    24*j*k*n+48*j+88 ≤ 48*(n*n*n)+48*n+88 := by
  have h : j*k ≤ n*(2*n) := Nat.mul_le_mul hj hk
  have h' := Nat.mul_le_mul_right n h
  have h'' := Nat.mul_le_mul_left 24 h'
  have hh : 24*(j*k*n) ≤ 48*(n*n*n) := by
    simpa [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using h''
  have he : 24*j*k*n = 24*(j*k*n) := by simp [Nat.mul_assoc]
  rw [he]
  omega

#print axioms replayLength
#print axioms replayPass
#print axioms winningCanonical
#print axioms wireBound
end Root3295

namespace Root3295
/-- Same descriptor, code, degree, and genuine physical body; only the
    semantic challenge and YES witness types change. -/
theorem sameBodyDecision {E U X W1 W2 B : Type}
    (V1 : X→W1→Prop) (V2 : X→W2→Prop)
    (up : X→W1→W2) (down : X→W2→W1)
    (body : E→U→X→B→Prop) (sign : B→Bool)
    (hu : ∀ x w, V1 x w → V2 x (up x w))
    (hd : ∀ x v, V2 x v → V1 x (down x v))
    (e:E) (u:U) (x:X) (w:W1)
    (h : ∃ b, body e u x b ∧
      ((sign b=true ∧ ∃ v, V2 x v) ∨ (sign b=false ∧ ¬ V2 x (up x w)))) :
    ∃ b, body e u x b ∧
      ((sign b=true ∧ ∃ v, V1 x v) ∨ (sign b=false ∧ ¬ V1 x w)) := by
  obtain ⟨b,hb,hs⟩ := h
  refine ⟨b,hb,?_⟩
  rcases hs with ⟨hb1,v,hv⟩ | ⟨hb0,hn⟩
  · exact Or.inl ⟨hb1,down x v,hd x v hv⟩
  · exact Or.inr ⟨hb0,fun hx => hn (hu x w hx)⟩
#print axioms sameBodyDecision
end Root3295
