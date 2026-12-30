import PaperII
namespace D2818
open ATG.PaperII

def hit (B : List Nat) (l : Literal) : Bool := B.contains l.zeroBasedName
def fixedSat (B : List Nat) (a : Word) (c : List Literal) : Bool :=
  c.any (fun l => hit B l && litTrue a l)
def restrict (B : List Nat) (a : Word) (f : CNF) : CNF :=
  (f.filter (fun c => !fixedSat B a c)).map (fun c => c.filter (fun l => !hit B l))
def SatAt (a : Word) (f : CNF) : Bool := f.all (fun c => c.any (litTrue a))

theorem restrict_clause (B : List Nat) (a : Word) (c : List Literal) :
    c.any (litTrue a) =
      (fixedSat B a c || (c.filter (fun l => !hit B l)).any (litTrue a)) := by
  induction c with
  | nil => rfl
  | cons l ls ih =>
    unfold fixedSat at *
    simp only [List.any_cons, List.filter_cons]
    cases h : hit B l <;> cases h' : litTrue a l <;> simp_all

theorem restrict_exact (B : List Nat) (a : Word) (f : CNF) :
    SatAt a (restrict B a f) = SatAt a f := by
  induction f with
  | nil => rfl
  | cons c cs ih =>
    have hh := restrict_clause B a c
    unfold restrict SatAt at *
    simp only [List.filter_cons,List.all_cons,List.map_cons]
    cases h : fixedSat B a c <;> simp_all

theorem actual_verify_lift (B : List Nat) (a : Word) (f : CNF)
    (hlen : a.length = formulaWidth f)
    (hs : SatAt a (restrict B a f) = true) :
    RawParser.verify (encodeCNF f) (a++[true]) = true := by
  have ha : semanticVerify f a = true := by
    rw [restrict_exact] at hs
    simpa [semanticVerify,SatAt,hlen] using hs
  exact (RawParser.verify_iff _ _).mpr ⟨a,rfl,f,rfl,ha⟩

def Cover (B : List Nat) (f : CNF) : Prop :=
  ∀ c ∈ f, ∀ l ∈ c, ∀ r ∈ c,
    l.positive = true → r.positive = true →
    l.zeroBasedName ≠ r.zeroBasedName →
    l.zeroBasedName ∈ B ∨ r.zeroBasedName ∈ B

def HornOutside (B : List Nat) (f : CNF) : Prop :=
  ∀ c ∈ f, ∀ l ∈ c, ∀ r ∈ c,
    l.positive = true → r.positive = true →
    l.zeroBasedName ∉ B → r.zeroBasedName ∉ B →
    l.zeroBasedName = r.zeroBasedName

theorem cover_iff_hornOutside (B : List Nat) (f : CNF) :
    Cover B f ↔ HornOutside B f := by
  constructor
  · intro hc c hcf l hl r hr hp hq hnl hnr
    apply Classical.byContradiction
    intro hn
    exact (hc c hcf l hl r hr hp hq hn).elim hnl hnr
  · intro hh c hcf l hl r hr hp hq hn
    by_cases h : l.zeroBasedName ∈ B
    · exact Or.inl h
    · right
      apply Classical.byContradiction
      intro h'
      exact hn (hh c hcf l hl r hr hp hq h h')

#print axioms restrict_clause
#print axioms restrict_exact
#print axioms actual_verify_lift
#print axioms cover_iff_hornOutside
end D2818
