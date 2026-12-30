import PaperII
namespace ATG.PaperII.Advice2806

def words : Nat → List Word
  | 0 => [[]]
  | k+1 => (words k).map (false::·) ++ (words k).map (true::·)

theorem words_count (k : Nat) : (words k).length=2^k := by
  induction k with
  | zero=>rfl
  | succ k ih=>simp [words,ih,Nat.pow_succ,Nat.mul_two]

theorem words_complete (w : Word) : w∈words w.length := by
  induction w with
  | nil=>simp [words]
  | cons b w ih=>cases b <;> simp [words,ih]

def unit (i : Nat) (b : Bool) : CNF := [[⟨i,b⟩]]

theorem unit_width (f : CNF) (i : Nat) (b : Bool) (h : i<formulaWidth f) :
    formulaWidth (f++unit i b)=formulaWidth f := by
  unfold formulaWidth
  rw [List.foldl_append]
  simp only [unit,List.foldl_cons,List.foldl_nil,clauseWidth]
  simp
  exact Nat.max_eq_left (by simpa [formulaWidth] using h)

theorem unit_cost (f : CNF) (i : Nat) (b : Bool) :
    (encodeCNF (f++unit i b)).length=(encodeCNF f).length+3*(i+1)+12 := by
  rw [Selector.encode_length,Selector.rawLength_append,Selector.encode_length]
  have h : Selector.rawLength (unit i b)=3*(i+1)+12 := by
    simp [Selector.rawLength,unit,encodeClause,tokenOpen,tokenClose,RawParser.literal_length]
  rw [h]
  omega

theorem one_child (f : CNF) (i : Nat) (a : Word)
    (hv : semanticVerify f a=true) (h : i<formulaWidth f) :
    ∃ b, semanticVerify (f++unit i b) a=true := by
  obtain ⟨hlen,hbody⟩ := (Selector.semantic_iff _ _).mp hv
  have hi:i<a.length:=by omega
  refine ⟨a[i],(Selector.semantic_iff _ _).mpr ⟨by rw [unit_width f i a[i] h]; exact hlen,?_⟩⟩
  intro c hc
  rcases List.mem_append.mp hc with hc|hc
  · exact hbody c hc
  · simp only [unit,List.mem_singleton] at hc
    subst c
    exact ⟨⟨i,a[i]⟩,by simp,by simp [litTrue,hi]⟩

def selectWitness (F:Word) (g:Word→Word) (k:Nat) : Option Word :=
  ((words k).map g).find? (RawParser.verify F)

theorem select_sound (F : Word) (g : Word→Word) (k : Nat) (a : Word)
    (h : selectWitness F g k=some a) : RawParser.verify F a=true := by
  exact List.find?_some h

theorem select_complete (F:Word) (g:Word→Word) (k:Nat) (s:Word)
    (hs:s.length=k)(hv:RawParser.verify F (g s)=true) :
    ∃ a, selectWitness F g k=some a ∧ RawParser.verify F a=true := by
  cases h:selectWitness F g k with
  | some a=>exact ⟨a,rfl,select_sound F g k a h⟩
  | none=>
    have hnone : ∀ a∈(words k).map g, RawParser.verify F a=false := by
      simpa [selectWitness,List.find?_eq_none] using h
    have hm:g s∈(words k).map g:=List.mem_map.mpr ⟨s,by rw [←hs];exact words_complete s,rfl⟩
    rw [hnone _ hm] at hv
    contradiction

#print axioms words_count
#print axioms words_complete
#print axioms unit_width
#print axioms unit_cost
#print axioms one_child
#print axioms select_sound
#print axioms select_complete
end ATG.PaperII.Advice2806
