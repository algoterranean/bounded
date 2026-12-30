import PaperII
namespace ATG.PaperII.Greedy2918
def unit (i : Nat) (b : Bool) : CNF := [[⟨i,b⟩]]
def unitsFrom (i : Nat) : Word → CNF
| [] => []
| b::p => unit i b ++ unitsFrom (i+1) p

theorem units_append (i : Nat) (p q : Word) :
    unitsFrom i (p++q) = unitsFrom i p ++ unitsFrom (i+p.length) q := by
  induction p generalizing i with
  | nil=>simp [unitsFrom]
  | cons b p ih =>
    simp only [List.cons_append,unitsFrom,List.length_cons,ih,List.append_assoc]
    rw [show i+1+p.length=i+(p.length+1) by omega]

theorem unit_width (f : CNF) (i : Nat) (b : Bool) (h : i<formulaWidth f) :
    formulaWidth (f++unit i b)=formulaWidth f := by
  unfold formulaWidth
  rw [List.foldl_append]
  simp only [unit,List.foldl_cons,List.foldl_nil,clauseWidth]
  simp
  exact Nat.max_eq_left (by simpa [formulaWidth] using h)

theorem prefix_width (f : CNF) (i : Nat) (p : Word)
    (h : i+p.length≤formulaWidth f) :
    formulaWidth (f++unitsFrom i p)=formulaWidth f := by
  induction p generalizing f i with
  | nil=>simp [unitsFrom]
  | cons b p ih =>
    simp only [unitsFrom,←List.append_assoc]
    have hw := unit_width f i b (by simp at h; omega)
    rw [ih (f++unit i b) (i+1) (by rw [hw]; simp at h; omega),hw]

theorem unit_cost (f : CNF) (i : Nat) (b : Bool) :
    (encodeCNF (f++unit i b)).length=(encodeCNF f).length+3*(i+1)+12 := by
  rw [Selector.encode_length,Selector.rawLength_append,Selector.encode_length]
  have h : Selector.rawLength (unit i b)=3*(i+1)+12 := by
    simp [Selector.rawLength,unit,encodeClause,tokenOpen,tokenClose,RawParser.literal_length]
  omega

theorem prefix_cost (f : CNF) (i : Nat) (p : Word) (n : Nat)
    (h : i+p.length≤n) :
    (encodeCNF (f++unitsFrom i p)).length ≤ (encodeCNF f).length+p.length*(3*n+12) := by
  induction p generalizing f i with
  | nil=>simp [unitsFrom]
  | cons b p ih =>
    simp only [unitsFrom,←List.append_assoc,List.length_cons]
    have h' := ih (f++unit i b) (i+1) (by simp at h; omega)
    rw [unit_cost] at h'
    rw [Nat.add_mul,Nat.one_mul]
    simp only [List.length_cons] at h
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

theorem unit_member (p : Word) (i j : Nat) (hj : j<p.length) :
    [⟨i+j,p[j]⟩] ∈ unitsFrom i p := by
  induction p generalizing i j with
  | nil=>simp at hj
  | cons b p ih =>
    cases j with
    | zero=>simp [unitsFrom,unit]
    | succ j =>
      have hh := ih (i+1) j (by simpa using hj)
      simp only [unitsFrom,List.mem_append]
      right
      simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hh

theorem full_prefix_valid (f : CNF) (p a : Word)
    (hp : p.length=formulaWidth f) (h : semanticVerify (f++unitsFrom 0 p) a=true) :
    semanticVerify f p=true := by
  obtain ⟨hlen,hc⟩ := (Selector.semantic_iff _ _).mp h
  have hw := prefix_width f 0 p (by omega)
  rw [hw] at hlen
  have heq : a=p := by
    apply List.ext_getElem
    · omega
    · intro j ha hp'
      have mem := unit_member p 0 j hp'
      simp only [Nat.zero_add] at mem
      obtain ⟨l,hl,hv⟩ := hc [⟨j,p[j]⟩] (List.mem_append_right f mem)
      simp only [List.mem_singleton] at hl
      subst l
      simpa [litTrue,ha] using hv
  subst a
  exact (Selector.semantic_iff _ _).mpr ⟨by omega,fun c hc' => hc c (List.mem_append_left _ hc')⟩

def encPrefix (f : CNF) (p : Word) : Word := encodeCNF (f++unitsFrom 0 p)
def nextBit (E : Word→Option Bool) (f : CNF) (p : Word) : Bool :=
  E (encPrefix f (p++[false])) != some true
def greedy (E : Word→Option Bool) (f : CNF) (p : Word) : Nat → Word
| 0=>p
| r+1=>greedy E f (p++[nextBit E f p]) r

theorem greedy_correct (E : Word→Option Bool) (f : CNF)
    (good : ∀ p : Word, p.length≤formulaWidth f →
      (E (encPrefix f p)=some true ↔ ∃ a,semanticVerify (f++unitsFrom 0 p) a=true))
    (p : Word) (r : Nat) (hpr : p.length+r=formulaWidth f)
    (hs : ∃ a,semanticVerify (f++unitsFrom 0 p) a=true) :
    semanticVerify f (greedy E f p r)=true := by
  induction r generalizing p with
  | zero=> obtain ⟨a,ha⟩ := hs; exact full_prefix_valid f p a (by omega) ha
  | succ r ih =>
    have hp : (p++[false]).length≤formulaWidth f := by simp; omega
    have hv : p.length<formulaWidth (f++unitsFrom 0 p) := by
      rw [prefix_width f 0 p (by omega)]; omega
    obtain ⟨a,ha⟩ := hs
    obtain ⟨b,hb⟩ := one_child (f++unitsFrom 0 p) p.length a ha hv
    have hu (b : Bool) : f++unitsFrom 0 (p++[b])=(f++unitsFrom 0 p)++unit p.length b := by
      rw [units_append]; simp [unitsFrom,List.append_assoc]
    have hnext : ∃ a,semanticVerify (f++unitsFrom 0 (p++[nextBit E f p])) a=true := by
      by_cases h0:E (encPrefix f (p++[false]))=some true
      · simpa [nextBit,h0] using (good (p++[false]) hp).mp h0
      · have hbtrue:b=true := by
          cases b with
          | true=>rfl
          | false=>
            exfalso
            exact h0 ((good (p++[false]) hp).mpr ⟨a,by rw [hu]; exact hb⟩)
        have hbit : nextBit E f p=true := by
          unfold nextBit
          exact bne_iff_ne.mpr h0
        rw [hbit,hu]
        rw [hbtrue] at hb
        exact ⟨a,hb⟩
    exact ih (p++[nextBit E f p]) (by simp; omega) hnext

theorem paid_window (f : CNF) (p : Word) (hp : p.length≤formulaWidth f) :
    (encPrefix f p).length ≤ 16*((encodeCNF f).length+2)^2 := by
  unfold encPrefix
  let n := (encodeCNF f).length
  have hn : formulaWidth f≤n := by have h := RawParser.formulaWidth_bound f; omega
  have hp' : p.length≤n := by omega
  have hcost := prefix_cost f 0 p n (by simpa using hp')
  change (encodeCNF (f++unitsFrom 0 p)).length ≤ n+p.length*(3*n+12) at hcost
  change _ ≤ 16*(n+2)^2
  apply Nat.le_trans hcost
  have hmul := Nat.mul_le_mul_right (3*n+12) hp'
  have h : n+p.length*(3*n+12)≤n+n*(3*n+12) := Nat.add_le_add_left hmul n
  apply Nat.le_trans h
  simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul,Nat.mul_add,Nat.add_mul]
  rw [show n*(3*n)=3*(n*n) by ac_rfl]
  omega

theorem verify_encoded (f : CNF) (a : Word) :
    RawParser.verify (encodeCNF f) (a++[true])=semanticVerify f a := by
  unfold RawParser.verify
  rw [RawParser.parse_complete, (RawParser.stripMarker_iff _ _).mpr rfl]

def candidate (E : Word→Option Bool) (f : CNF) : Word :=
  greedy E f [] (formulaWidth f) ++ [true]
def portfolio (Es : List (Word→Option Bool)) (f : CNF) : Option Word :=
  (Es.map (fun E=>candidate E f)).find? (RawParser.verify (encodeCNF f))

theorem portfolio_sound (Es : List (Word→Option Bool)) (f : CNF) (a : Word)
    (h : portfolio Es f=some a) : RawParser.verify (encodeCNF f) a=true :=
  List.find?_some h

theorem portfolio_complete (Es : List (Word→Option Bool)) (f : CNF)
    (E : Word→Option Bool) (hE : E∈Es)
    (good : ∀ p : Word, p.length≤formulaWidth f →
      (E (encPrefix f p)=some true ↔ ∃ a,semanticVerify (f++unitsFrom 0 p) a=true))
    (hs : ∃ a, semanticVerify f a=true) :
    ∃ a, portfolio Es f=some a ∧ RawParser.verify (encodeCNF f) a=true := by
  have hsat : RawParser.verify (encodeCNF f) (candidate E f)=true := by
    unfold candidate
    rw [verify_encoded]
    apply greedy_correct E f good [] (formulaWidth f)
    · simp
    · simpa [unitsFrom] using hs
  cases h : portfolio Es f with
  | some a=>exact ⟨a,rfl,portfolio_sound _ _ _ h⟩
  | none=>
    have hn : ∀ a ∈ Es.map (fun E=>candidate E f), RawParser.verify (encodeCNF f) a=false := by
      simpa [portfolio,List.find?_eq_none] using h
    have hm : candidate E f∈Es.map (fun E=>candidate E f) := List.mem_map.mpr ⟨E,hE,rfl⟩
    rw [hn _ hm] at hsat
    contradiction

#print axioms units_append
#print axioms prefix_width
#print axioms prefix_cost
#print axioms full_prefix_valid
#print axioms greedy_correct
#print axioms paid_window
#print axioms verify_encoded
#print axioms portfolio_sound
#print axioms portfolio_complete
end ATG.PaperII.Greedy2918
