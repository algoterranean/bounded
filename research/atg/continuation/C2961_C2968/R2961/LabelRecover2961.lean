import PaperII
namespace R2961
open ATG.PaperII

variable {I : Type} (F : I→Word) (label : I→Word→Word)
def Val (i : I) (w : Word) : Prop := RawParser.verify (F i) w=true
def goodLabel (i : I) (a : Word) : Prop :=
    ∃ w,Val F i w ∧ label i w=a

variable (seed : I→Word→Prop) (mark : I→Word→Prop)
variable (unary : I→Word→I→Word→Prop)
variable (binary : I→Word→I→Word→I→Word→Prop)

-- Only actual emitted candidate is required valid; no all-pairs
-- witness transport or feasibility of every advertised label menu.
inductive Provenance : I→Word→Prop where
  | seed {i w} : seed i w → Val F i w →
      Provenance i w
  | teacher {i w} : mark i (label i w) → Val F i w →
      Provenance i w
  | one {i j u w} : Provenance i u →
      unary i (label i u) j (label j w) → Val F j w →
      Provenance j w
  | two {i j k u v w} : Provenance i u →
      Provenance j v →
      binary i (label i u) j (label j v) k (label k w) → Val F k w →
      Provenance k w

variable (recover : I→Word→Option Word)

theorem recover_feasible
    (hc : ∀ i a,goodLabel F label i a → ∃ w,recover i a=some w)
    {i : I} {w : Word} (h : Val F i w) :
    ∃ z,recover i (label i w)=some z :=
  hc _ _ ⟨w,h,rfl⟩

theorem provenance_marked
    (hc : ∀ i a,goodLabel F label i a → ∃ w,recover i a=some w)
    (hs : ∀ i w,seed i w→Val F i w→mark i (label i w))
    (h1 : ∀ i a j b w,mark i a→unary i a j b→recover j b=some w→mark j b)
    (h2 : ∀ i a j b k c w,mark i a→mark j b→binary i a j b k c→
       recover k c=some w→mark k c)
    {i : I} {w : Word} (hp : Provenance F label seed mark unary binary i w) :
    mark i (label i w) := by
  induction hp with
  | seed h hv=>exact hs _ _ h hv
  | teacher h _=>exact h
  | one hp hr hv ih=>
    obtain ⟨z,hz⟩ := recover_feasible F label recover hc hv
    exact h1 _ _ _ _ z ih hr hz
  | two hp hq hr hv ip iq=>
    obtain ⟨z,hz⟩ := recover_feasible F label recover hc hv
    exact h2 _ _ _ _ _ _ z ip iq hr hz

theorem no_recovered_false_label
    (sound : ∀ i a w,recover i a=some w → Val F i w ∧ label i w=a)
    {i : I} {a w : Word} (h : recover i a=some w) :
    goodLabel F label i a :=
  ⟨w,(sound i a w h).1,(sound i a w h).2⟩

theorem false_negative_excluded
    (hc : ∀ i a,goodLabel F label i a → ∃ w,recover i a=some w)
    (hs : ∀ i w,seed i w→Val F i w→mark i (label i w))
    (h1 : ∀ i a j b w,mark i a→unary i a j b→recover j b=some w→mark j b)
    (h2 : ∀ i a j b k c w,mark i a→mark j b→binary i a j b k c→
       recover k c=some w→mark k c)
    {i : I} {w : Word} (hp : Provenance F label seed mark unary binary i w)
    (hn : ∀ a,¬mark i a) : False :=
  hn _ (provenance_marked F label seed mark unary binary recover hc hs h1 h2 hp)

#print axioms recover_feasible
#print axioms provenance_marked
#print axioms no_recovered_false_label
#print axioms false_negative_excluded
end R2961
