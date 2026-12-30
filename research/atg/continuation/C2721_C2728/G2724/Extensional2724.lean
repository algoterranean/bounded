import Std
namespace ATG.G2724.Extensional

variable {A B:Type}
/-- A fixed finite list of next-move terms, factored through sequence of
already returned public prefix values. It cannot inspect gate-code bytes. -/
def menu (hs:List B):List (List B→B)→List B
  | []=>[]
  | f::fs=>let y:=f hs; y::menu (hs++[y]) fs

/-- Existence of complete legally refuting trajectory for the actual raw
response codes, with no assumed canonical inverse. -/
def Refuted (g:A→B) (cs:List A):List (List B→B)→Prop
  | []=>True
  | f::fs=>∃ c:A,g c=f (cs.map g) ∧ Refuted g (cs++[c]) fs

theorem all_range_refuted (g:A→B)(cs:List A)(fs:List (List B→B))
    (h:∀ y∈menu (cs.map g) fs,∃ c:A,g c=y):Refuted g cs fs:=by
  induction fs generalizing cs with
  | nil=>trivial
  | cons f fs ih=>
    have hy:f (cs.map g)∈menu (cs.map g) (f::fs):=by simp [menu]
    obtain ⟨c,hc⟩:=h _ hy
    refine ⟨c,hc,ih (cs++[c]) ?_⟩
    intro y hy
    apply h y
    simp only [List.map_append,List.map_cons,List.map_nil,hc] at hy
    simp [menu,hy]

theorem winning_has_avoid (g:A→B)(fs:List (List B→B))(h:¬Refuted g [] fs):
    ∃ y∈menu [] fs,¬∃ c:A,g c=y:=by
  classical
  apply Classical.byContradiction
  intro hn
  have ha:∀ y∈menu (([]:List A).map g) fs,∃ c:A,g c=y:=by
    intro y hy
    apply Classical.byContradiction
    intro hh
    exact hn ⟨y,hy,hh⟩
  exact h (all_range_refuted g [] fs ha)

-- Distinguish extensionally equivalent values with numerical code readers.
-- Every value-preserving map for all raw decoding observations must be identity.
theorem observation_identity (canon:Nat→Nat)(h:∀ c i:Nat,(canon c).testBit i=c.testBit i):∀ c,canon c=c:=by
  intro c;exact Nat.eq_of_testBit_eq (h c)

#print axioms all_range_refuted
#print axioms winning_has_avoid
#print axioms observation_identity
end ATG.G2724.Extensional
