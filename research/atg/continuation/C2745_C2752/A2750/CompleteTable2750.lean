import Std
namespace A2750
/-- On actual raw CNF for G(s)=y, a row is either a real preimage
or an actual accepted EF refutation under paid cap. -/
def RowOK (G : List Bool → List Bool) (EF : List Bool → List Bool → Bool)
    (n cap : Nat) (y : List Bool) : Bool × List Bool → Prop
  | (false,s) => s.length=n ∧ G s=y
  | (true,p) => p.length≤cap ∧ EF y p=true

def InRange (G : List Bool → List Bool)(n:Nat)(y:List Bool):Prop :=
  ∃ s:List Bool,s.length=n ∧ G s=y

def ShortProof (EF:List Bool→List Bool→Bool)(cap:Nat)(y:List Bool):Prop :=
  ∃ p:List Bool,p.length≤cap ∧ EF y p=true

theorem row_dichotomy (G EF n cap y r)
    (h:RowOK G EF n cap y r) :
    InRange G n y ∨ ShortProof EF cap y := by
  rcases r with ⟨b,w⟩
  cases b
  · exact Or.inl ⟨w,h⟩
  · exact Or.inr ⟨w,h⟩

theorem proof_complement (G EF n cap y r)
    (hs:∀ y p,EF y p=true→¬InRange G n y)
    (h:RowOK G EF n cap y r):
    ShortProof EF cap y ↔ ¬InRange G n y := by
  constructor
  · rintro ⟨p,_,hp⟩
    exact hs y p hp
  · intro hn
    rcases row_dichotomy G EF n cap y r h with hi|hp
    · exact False.elim (hn hi)
    · exact hp

/-- A finite list of target words and checked row list, in matching
order. The final table needs no oracle or canonical proof choice. -/
def Complete (G:List Bool→List Bool) (EF:List Bool→List Bool→Bool) (n cap:Nat) : List (List Bool) → List (Bool × List Bool) → Prop
  | [],[] => True
  | y::Y,r::R => RowOK G EF n cap y r ∧ Complete G EF n cap Y R
  | _,_ => False

theorem complete_cons (G EF n cap y Y r R)
    (h:RowOK G EF n cap y r) (t:Complete G EF n cap Y R):
    Complete G EF n cap (y::Y) (r::R) := ⟨h,t⟩

theorem complete_length (G EF n cap Y R)
    (h:Complete G EF n cap Y R):Y.length=R.length := by
  induction Y generalizing R with
  | nil => cases R with
    | nil => rfl
    | cons r R => exact False.elim h
  | cons y Y ih => cases R with
    | nil => exact False.elim h
    | cons r R =>
      exact congrArg Nat.succ (ih R h.2)

theorem complete_each (G EF n cap Y R)
    (h:Complete G EF n cap Y R)(y:List Bool)(hy:y∈Y):
    ∃ r,RowOK G EF n cap y r := by
  induction Y generalizing R with
  | nil => simp at hy
  | cons a Y ih =>
    cases R with
    | nil => exact False.elim h
    | cons r R =>
      simp only [List.mem_cons] at hy
      rcases hy with he|hy
      · subst a; exact ⟨r,h.1⟩
      · exact ih R h.2 hy

theorem complete_range_complement (G EF n cap Y R)
    (hs:∀ y p,EF y p=true→¬InRange G n y)
    (h:Complete G EF n cap Y R)(covers:∀ y:List Bool,y.length=n+1→y∈Y):
    ∀ y:List Bool,y.length=n+1→(ShortProof EF cap y ↔ ¬InRange G n y) := by
  intro y hy
  obtain ⟨r,hr⟩:=complete_each G EF n cap Y R h y (covers y hy)
  exact proof_complement G EF n cap y r hs hr

theorem complete_impossible (G EF n cap Y R)
    (hs:∀ y p,EF y p=true→¬InRange G n y)
    (covers:∀ y:List Bool,y.length=n+1→y∈Y)
    (hard:∃ y:List Bool,y.length=n+1∧¬InRange G n y∧¬ShortProof EF cap y):
    ¬Complete G EF n cap Y R := by
  intro ht
  obtain ⟨y,hl,hn,hshort⟩:=hard
  exact hshort ((complete_range_complement G EF n cap Y R hs ht covers y hl).mpr hn)

theorem row_width (G EF n cap y r)
    (h:RowOK G EF n cap y r):r.2.length≤n+cap:=by
  rcases r with ⟨b,w⟩
  cases b
  · have hw:w.length=n:=h.1
    simp [hw]
  · have hw:w.length≤cap:=h.1
    change w.length≤n+cap
    omega

/-- Add one tag and unary length delimiter per payload. This is a
literal upper bound on the physical serialized rows, not a free table. -/
def chargedRow (r:Bool × List Bool):Nat := 2*r.2.length+2
def chargedTable (R:List (Bool × List Bool)):Nat := (R.map chargedRow).sum

theorem table_width (G EF n cap Y R)
    (h:Complete G EF n cap Y R):
    chargedTable R≤Y.length*(2*(n+cap)+2) := by
  induction Y generalizing R with
  | nil => cases R with
    | nil => simp [chargedTable]
    | cons r R => exact False.elim h
  | cons y Y ih =>
    cases R with
    | nil => exact False.elim h
    | cons r R =>
      have hw:=row_width G EF n cap y r h.1
      have ht:=ih R h.2
      simp only [chargedTable,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
      change (R.map chargedRow).sum≤Y.length*(2*(n+cap)+2) at ht
      have hz:chargedRow r≤2*(n+cap)+2:=by unfold chargedRow; omega
      have hh:=Nat.add_le_add hz ht
      simp only [Nat.zero_mul,Nat.zero_add]
      rw [show 2*(n+cap) = n+cap+(n+cap) by omega] at hh
      omega

theorem fixed_coefficient_exceeded (C B K cap:Nat)
    (h:cap<C*B^K):¬C*B^K≤cap:=Nat.not_le_of_gt h

#print axioms row_dichotomy
#print axioms proof_complement
#print axioms complete_cons
#print axioms complete_length
#print axioms complete_each
#print axioms complete_range_complement
#print axioms complete_impossible
#print axioms row_width
#print axioms table_width
#print axioms fixed_coefficient_exceeded
end A2750
