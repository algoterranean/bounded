import Std
namespace R3589
abbrev Lit := Nat × Bool
abbrev Clause := List Lit
abbrev Assignment := Nat → Bool

def lit (w : Assignment) (l : Lit) : Bool := w l.1 == l.2
def satClause (w : Assignment) (c : Clause) : Bool := c.any (lit w)
def satCNF (w : Assignment) (f : List Clause) : Bool := f.all (satClause w)
def update (w : Assignment) (v : Nat) (b : Bool) : Assignment :=
  fun i => if i=v then b else w i

theorem clauseAgrees (w z : Assignment) (c : Clause)
    (h : ∀ l ∈ c, w l.1=z l.1) :
    satClause w c = satClause z c := by
  induction c with
  | nil => rfl
  | cons l ls ih =>
    have hl := h l (by simp)
    have ht : ∀ j ∈ ls, w j.1 = z j.1 := by
      intro j hj
      exact h j (by simp [hj])
    have hi := ih ht
    unfold satClause at hi
    simp [satClause,lit,hl,hi]

theorem unusedSet (w : Assignment) (c : Clause) (v : Nat) (b : Bool)
    (h : ∀ l ∈ c, l.1 ≠ v) :
    satClause (update w v b) c = satClause w c := by
  apply clauseAgrees
  intro l hl
  simp [update,h l hl]

theorem pureSet (w : Assignment) (c : Clause) (v : Nat) (b : Bool)
    (pure : ∀ l ∈ c, l.1=v → l.2=b)
    (h : satClause w c = true) :
    satClause (update w v b) c = true := by
  unfold satClause at *
  rw [List.any_eq_true] at *
  obtain ⟨l,hl,hlt⟩ := h
  refine ⟨l,hl,?_⟩
  by_cases he:l.1=v
  · simp [lit,update,he,pure l hl he]
  · simpa [lit,update,he] using hlt

/-- Remove assigned literals for a single coordinate; none means
    clause already satisfied by the chosen restriction. -/
def restrictClause (v : Nat) (b : Bool) (c : Clause) : Option Clause :=
  if c.any (fun l => l.1 == v && l.2 == b) then none
  else some (c.filter (fun l => l.1 != v))

theorem restrictExact (w : Assignment) (v : Nat) (b : Bool) (c : Clause) :
    satClause (update w v b) c =
      match restrictClause v b c with
      | none => true
      | some r => satClause w r := by
  by_cases h : c.any (fun l => l.1 == v && l.2 == b) = true
  · simp [restrictClause,h]
    obtain ⟨l,hl,ht⟩ := List.any_eq_true.mp h
    have hp := (Bool.and_eq_true _ _).mp ht
    have hlv : l.1=v := by simpa using hp.1
    have hlb : l.2=b := by simpa using hp.2
    apply List.any_eq_true.mpr
    exact ⟨l,hl,by simp [lit,update,hlv,hlb]⟩
  · simp only [restrictClause,if_neg h]
    apply Bool.eq_iff_iff.mpr
    unfold satClause
    simp only [List.any_eq_true]
    constructor
    · rintro ⟨l,hl,hlt⟩
      have hn : l.1≠v := by
        intro he
        have hb0 : b=l.2 := by simpa [lit,update,he] using hlt
        have hb : l.2=b := hb0.symm
        exact h (List.any_eq_true.mpr ⟨l,hl,by simp [he,hb]⟩)
      exact ⟨l,List.mem_filter.mpr ⟨hl,by simp [hn]⟩,by simpa [lit,update,hn] using hlt⟩
    · rintro ⟨l,hl,hlt⟩
      obtain ⟨hm,hne⟩ := List.mem_filter.mp hl
      have hn : l.1≠v := by simpa using hne
      exact ⟨l,hm,by simpa [lit,update,hn] using hlt⟩

/-- Component witness lift: every original residual clause belongs to
    one paid local witness and its variable values agree with assembly. -/
theorem componentAssembly (f : List Clause) (global : Assignment)
    (component : Nat → Assignment) (owner : Clause → Nat)
    (h : ∀ c ∈ f, satClause (component (owner c)) c = true)
    (ag : ∀ c ∈ f, ∀ l ∈ c, global l.1 = component (owner c) l.1) :
    satCNF global f = true := by
  unfold satCNF
  apply List.all_eq_true.mpr
  intro c hc
  rw [clauseAgrees global (component (owner c)) c (ag c hc)]
  exact h c hc

theorem componentExact (f : List Clause) (global : Assignment)
    (component : Nat → Assignment) (owner : Clause → Nat)
    (ag : ∀ c ∈ f, ∀ l ∈ c, global l.1 = component (owner c) l.1) :
    satCNF global f = true ↔ ∀ c ∈ f, satClause (component (owner c)) c = true := by
  constructor
  · intro h c hc
    unfold satCNF at h
    have hh := List.all_eq_true.mp h c hc
    rw [← clauseAgrees global (component (owner c)) c (ag c hc)]
    exact hh
  · intro h
    exact componentAssembly f global component owner h ag

theorem tautClause (w : Assignment) (c : Clause) (v : Nat)
    (h0 : (v,false) ∈ c) (h1 : (v,true) ∈ c) :
    satClause w c = true := by
  unfold satClause
  apply List.any_eq_true.mpr
  cases h : w v
  · exact ⟨(v,false),h0,by simp [lit,h]⟩
  · exact ⟨(v,true),h1,by simp [lit,h]⟩

theorem allUnusedZero (f : List Clause) (w : Assignment)
    (occurs : Nat → Bool)
    (h : ∀ c ∈ f, ∀ l ∈ c, occurs l.1=true) :
    satCNF (fun i => if occurs i then w i else false) f = satCNF w f := by
  apply Bool.eq_iff_iff.mpr
  unfold satCNF
  simp only [List.all_eq_true]
  constructor
  · intro hf c hc
    have he : satClause (fun i => if occurs i then w i else false) c = satClause w c := by
      apply clauseAgrees
      intro l hl
      simp [h c hc l hl]
    rw [← he]
    exact hf c hc
  · intro hf c hc
    rw [clauseAgrees (fun i => if occurs i then w i else false) w c]
    · exact hf c hc
    · intro l hl
      simp [h c hc l hl]


theorem subsumedClause (w : Assignment) (small large : Clause)
    (hs : ∀ l ∈ small, l ∈ large)
    (h : satClause w small=true) : satClause w large=true := by
  unfold satClause at *
  obtain ⟨l,hl,ht⟩ := List.any_eq_true.mp h
  exact List.any_eq_true.mpr ⟨l,hs l hl,ht⟩


#print axioms clauseAgrees
#print axioms unusedSet
#print axioms pureSet
#print axioms restrictExact
#print axioms componentAssembly
#print axioms componentExact
#print axioms tautClause
#print axioms allUnusedZero
#print axioms subsumedClause
end R3589
