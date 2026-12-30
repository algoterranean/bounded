import PaperII

namespace PathCompiler2707
open ATG.PaperII ATG.PaperII.Selector

def shiftLit (d : Nat) (l : Literal) : Literal := ⟨d + l.zeroBasedName,l.positive⟩
def shiftCNF (d : Nat) (f : CNF) : CNF := f.map (fun c=>c.map (shiftLit d))
def pad (j : Nat) : List Literal := [⟨j,true⟩,⟨j,false⟩]

/-- Actual historical raw CNF conjunction using disjoint witness blocks.
One final tautology forces the physical exact-width convention even when
one or both original formulae have width zero. -/
def join (f g : CNF) : CNF :=
  f ++ shiftCNF (formulaWidth f) g ++ [pad (formulaWidth f+formulaWidth g)]

theorem join_width (f g : CNF) :
    formulaWidth (join f g)=formulaWidth f+formulaWidth g+1 := by
  apply Nat.le_antisymm
  · apply width_le
    intro c hc l hl
    simp only [join,List.mem_append,List.mem_singleton,shiftCNF,List.mem_map] at hc
    rcases hc with (hf|⟨c,hc,rfl⟩)|rfl
    · have h:=literal_lt_width hf hl
      omega
    · obtain ⟨l0,hl0,he⟩:=List.mem_map.mp hl
      subst l
      have h:=literal_lt_width hc hl0
      simp [shiftLit]
      omega
    · simp [pad] at hl
      rcases hl with rfl|rfl <;> exact Nat.le_refl _
  · have hc : pad (formulaWidth f+formulaWidth g) ∈ join f g := by simp [join]
    exact literal_lt_width hc (show (⟨formulaWidth f+formulaWidth g,true⟩:Literal)∈pad _ by simp [pad])

theorem shift_lit_drop (a : Word) (d : Nat) (l : Literal) :
    litTrue a (shiftLit d l)=litTrue (a.drop d) l := by
  simp [litTrue,shiftLit,List.getElem?_drop]

theorem shift_body (a : Word) (d : Nat) (f : CNF) :
    bodyTrue (shiftCNF d f) a ↔ bodyTrue f (a.drop d) := by
  constructor
  · intro h c hc
    obtain ⟨t,ht,hv⟩:=h _ (List.mem_map.mpr ⟨c,hc,rfl⟩)
    obtain ⟨l,hl,rfl⟩:=List.mem_map.mp ht
    exact ⟨l,hl,(shift_lit_drop a d l).symm.trans hv⟩
  · intro h c hc
    obtain ⟨c0,hc0,he⟩:=List.mem_map.mp hc
    subst c
    obtain ⟨l,hl,hv⟩:=h c0 hc0
    exact ⟨shiftLit d l,List.mem_map.mpr ⟨l,hl,rfl⟩,(shift_lit_drop a d l).trans hv⟩

theorem body_append (a : Word) (f g : CNF) :
    bodyTrue (f++g) a ↔ bodyTrue f a ∧ bodyTrue g a := by
  simp [bodyTrue,List.mem_append,or_imp,forall_and]

theorem join_extract (f g : CNF) (a : Word)
    (h : semanticVerify (join f g) a = true) :
    semanticVerify f (a.take (formulaWidth f)) = true ∧
    semanticVerify g ((a.drop (formulaWidth f)).take (formulaWidth g)) = true := by
  have hh: a.length=formulaWidth f+formulaWidth g+1 := by
    rw [←join_width]; exact ((semantic_iff _ _).mp h).1
  have hb:=((semantic_iff _ _).mp h).2
  unfold join at hb
  rw [body_append,body_append,shift_body] at hb
  constructor
  · exact restrict_verifies f a (by omega) hb.1.1
  · apply restrict_verifies g (a.drop (formulaWidth f)) _ hb.1.2
    simp [List.length_drop,hh]
    omega

theorem body_extend (f : CNF) (a b : Word)
    (h : semanticVerify f a=true) : bodyTrue f (a++b) := by
  obtain ⟨hlen,hbody⟩:=(semantic_iff _ _).mp h
  intro c hc
  obtain ⟨l,hl,hv⟩:=hbody c hc
  have hi : l.zeroBasedName<a.length := by rw [hlen]; exact literal_lt_width hc hl
  exact ⟨l,hl,by simp [litTrue,List.getElem?_append_left hi] at *; exact hv⟩

theorem join_inject (f g : CNF) (a b : Word)
    (ha : semanticVerify f a=true) (hb : semanticVerify g b=true) :
    semanticVerify (join f g) (a++b++[false])=true := by
  have hlenA:=((semantic_iff _ _).mp ha).1
  have hlenB:=((semantic_iff _ _).mp hb).1
  apply (semantic_iff _ _).mpr
  constructor
  · simp [join_width,hlenA,hlenB,Nat.add_assoc]
  · unfold join
    rw [body_append,body_append,shift_body]
    constructor
    · constructor
      · rw [List.append_assoc]
        exact body_extend f a _ ha
      · rw [←hlenA,List.append_assoc,List.drop_left]
        exact body_extend g b _ hb
    · intro c hc
      simp only [List.mem_singleton] at hc
      subst c
      refine ⟨⟨formulaWidth f+formulaWidth g,false⟩,by simp [pad],?_⟩
      have hsize:(a++b).length=formulaWidth f+formulaWidth g := by simp [hlenA,hlenB]
      change (match ((a++b)++[false])[formulaWidth f+formulaWidth g]? with | none => false | some bit => bit == false)=true
      rw [List.getElem?_append_right (by omega),hsize]
      simp

inductive VerifiedRows : List CNF → List Word → Prop
  | nil : VerifiedRows [] []
  | cons {f fs a as} : semanticVerify f a=true → VerifiedRows fs as → VerifiedRows (f::fs) (a::as)

def compilePath : List CNF→CNF
  | []=>[]
  | f::fs=>join f (compilePath fs)

def packPath : List Word→Word
  | []=>[]
  | a::as=>a++packPath as++[false]

theorem compilePath_inject (fs : List CNF) (ws : List Word)
    (h : VerifiedRows fs ws) :
    semanticVerify (compilePath fs) (packPath ws)=true := by
  induction h with
  | nil => rfl
  | cons h htail ih =>
    exact join_inject _ _ _ _ h ih

def unpackPath : List CNF→Word→List Word
  | [],_=>[]
  | f::fs,a=>
    a.take (formulaWidth f)::
    unpackPath fs ((a.drop (formulaWidth f)).take (formulaWidth (compilePath fs)))

theorem compilePath_project (fs : List CNF) (a : Word)
    (h : semanticVerify (compilePath fs) a=true) :
    VerifiedRows fs (unpackPath fs a) := by
  induction fs generalizing a with
  | nil => exact .nil
  | cons f fs ih =>
    have hv:=join_extract f (compilePath fs) a h
    exact .cons hv.1 (ih _ hv.2)

/-- Arbitrarily many finite paths, each an arbitrary finite roster of
literal Cook receipt CNFs, compiled by actual historical selector family. -/
def compileGuard (paths : List (List CNF)) : CNF := family (paths.map compilePath)

theorem guard_inject (paths : List (List CNF)) (j : Nat) (fs : List CNF)
    (hj : paths[j]?=some fs) (ws : List Word)
    (hw : VerifiedRows fs ws) :
    RawParser.verify (encodeCNF (compileGuard paths))
      (familyInject (paths.map compilePath) j (packPath ws)++[true])=true := by
  rw [marked_exact]
  apply family_inject _ j (compilePath fs)
  · simp [List.getElem?_map,hj]
  · exact compilePath_inject fs ws hw

theorem guard_project (paths : List (List CNF)) (a : Word)
    (h : RawParser.verify (encodeCNF (compileGuard paths)) (a++[true])=true) :
    ∃ j fs w, paths[j]?=some fs ∧
      project (paths.map compilePath) a=some (j,w) ∧
      VerifiedRows fs (unpackPath fs w) := by
  rw [marked_exact] at h
  obtain ⟨j,f,w,hp,hf,hw⟩:=family_project _ a h
  have he : (paths.map compilePath)[j]?=some f:=hf
  rw [List.getElem?_map] at he
  cases hj:paths[j]? with
  | none => simp [hj] at he
  | some fs =>
    simp [hj] at he
    subst f
    exact ⟨j,fs,w,hj,hp,compilePath_project fs w hw⟩

/-- Explicit physical budget for arbitrarily many rows and paths.
The cost is paid in original unary literal strokes, not a binary count. -/
def litCount : CNF → Nat
  | [] => 0
  | c::fs => c.length + litCount fs

theorem litCount_append (f g : CNF) : litCount (f++g)=litCount f+litCount g := by
  induction f with
  | nil => simp [litCount]
  | cons c f ih => simp [litCount,ih,Nat.add_assoc]

theorem litCount_shift (d : Nat) (f : CNF) : litCount (shiftCNF d f)=litCount f := by
  induction f with
  | nil => rfl
  | cons c fs ih => simpa [litCount,shiftCNF] using congrArg (c.length+·) ih

theorem listLiteral_len_ge (c : List Literal) : c.length ≤ ((c.map encodeLiteral).flatten).length := by
  induction c with
  | nil => simp
  | cons l cs ih =>
    simp [RawParser.literal_length] at *
    omega

theorem litCount_raw (f : CNF) : litCount f≤rawLength f := by
  induction f with
  | nil => decide
  | cons c f ih =>
    have h:=listLiteral_len_ge c
    simp only [litCount,rawLength,List.map_cons,List.flatten_cons,List.length_append] at *
    simp [encodeClause] at *
    omega

theorem clause_len_bound (c : List Literal) (N : Nat)
    (hc : ∀ l∈c,l.zeroBasedName+1≤N) :
    ((c.map encodeLiteral).flatten).length≤c.length*(3*N+6) := by
  induction c with
  | nil => simp
  | cons l cs ih =>
    have hl:=hc l (by simp)
    have htail:=ih (fun t ht=>hc t (by simp [ht]))
    have hle : (encodeLiteral l).length≤3*N+6 := by
      rw [RawParser.literal_length]; omega
    simp only [List.map_cons,List.flatten_cons,List.length_append,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

theorem raw_upper (f : CNF) (N : Nat) (h : formulaWidth f≤N) :
    rawLength f≤6*f.length+(3*N+6)*litCount f := by
  have hall : ∀ c∈f, ∀ l∈c,l.zeroBasedName+1≤N :=
    fun c hc l hl=>Nat.le_trans (literal_lt_width hc hl) h
  clear h
  induction f with
  | nil => simp [rawLength,litCount]
  | cons c fs ih =>
    have hc:=clause_len_bound c N (hall c (by simp))
    have ht:=ih (fun c hc=>hall c (by simp [hc]))
    have he : rawLength (c::fs)=((c.map encodeLiteral).flatten).length+6+rawLength fs := by
      simp [rawLength,encodeClause,tokenOpen,tokenClose]
      omega
    rw [he]
    simp only [litCount,List.length_cons,Nat.mul_add,Nat.mul_one]
    rw [Nat.mul_comm (3*N+6) c.length]
    omega

theorem path_width_paid (fs : List CNF) : formulaWidth (compilePath fs)≤budget fs := by
  induction fs with
  | nil => decide
  | cons f fs ih =>
    rw [compilePath,join_width,budget]
    have hf:=RawParser.formulaWidth_bound f
    omega

theorem path_clause_paid (fs : List CNF) : (compilePath fs).length≤2*budget fs := by
  induction fs with
  | nil => decide
  | cons f fs ih =>
    have hf:=clause_count_bound f
    have hlen:=encode_length f
    simp [compilePath,join,shiftCNF,budget]
    omega

theorem path_lit_paid (fs : List CNF) : litCount (compilePath fs)≤3*budget fs := by
  induction fs with
  | nil => decide
  | cons f fs ih =>
    have hf:=litCount_raw f
    have hlen:=encode_length f
    simp [compilePath,join,budget,litCount_append,litCount_shift,litCount,pad]
    omega

theorem path_size_paid (fs : List CNF) :
    (encodeCNF (compilePath fs)).length≤
      12*budget fs + (3*budget fs+6)*(3*budget fs)+1 := by
  have h:=raw_upper (compilePath fs) (budget fs) (path_width_paid fs)
  have hc:=Nat.mul_le_mul_left 6 (path_clause_paid fs)
  have hl:=Nat.mul_le_mul_left (3*budget fs+6) (path_lit_paid fs)
  rw [encode_length]
  omega

def pathsBudget : List (List CNF) → Nat
  | []=>0
  | fs::ps=>budget fs+1+pathsBudget ps

def pathBound (B : Nat) : Nat := 12*B+(3*B+6)*(3*B)+1

theorem pathBound_mono {a b : Nat} (h : a≤b) : pathBound a≤pathBound b := by
  have h1 : 3*a+6≤3*b+6 := by omega
  have h2 : 3*a≤3*b := by omega
  have h3 := Nat.mul_le_mul h1 h2
  unfold pathBound
  omega

theorem path_count (paths : List (List CNF)) : paths.length≤pathsBudget paths := by
  induction paths with
  | nil => decide
  | cons fs ps ih => simp [pathsBudget]; omega

theorem compiled_budget (paths : List (List CNF)) (B : Nat)
    (h : pathsBudget paths≤B) :
    budget (paths.map compilePath)≤paths.length*pathBound B := by
  induction paths with
  | nil => simp [budget]
  | cons fs ps ih =>
    have hb : budget fs≤B := by simp [pathsBudget] at h; omega
    have ht : pathsBudget ps≤B := by simp [pathsBudget] at h; omega
    have hsize : (encodeCNF (compilePath fs)).length≤pathBound B :=
      Nat.le_trans (path_size_paid fs) (pathBound_mono hb)
    have ih' := ih ht
    simp only [List.map_cons,budget,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

def guardBound (B : Nat) := B+7+B*((B+3)*(3*(B+1)+6)+6)

/-- Entire literal path-family guard has one exterior polynomial bound,
even when numbers of paths and rows are variable and paid in unary
literal stroke encoding. -/
theorem guard_size_paid (paths : List (List CNF)) :
    (encodeCNF (compileGuard paths)).length≤
    guardBound (pathsBudget paths*pathBound (pathsBudget paths)) := by
  let B:=pathsBudget paths
  let C:=B*pathBound B
  have h:=compiled_budget paths B (Nat.le_refl _)
  have hc : budget (paths.map compilePath)≤C :=
    Nat.le_trans h (Nat.mul_le_mul_right _ (path_count paths))
  have hr := family_resource (paths.map compilePath) C hc
  have hn : (paths.map compilePath).length≤C :=
    Nat.le_trans (family_length_count _) hc
  have hm := Nat.mul_le_mul_right ((C+3)*(3*(C+1)+6)+6) hn
  unfold compileGuard
  rw [encode_length]
  change _≤guardBound C
  unfold guardBound
  omega

def clauseTrue (a : Word) (c : List Literal) : Prop :=
  ∃ l∈c, litTrue a l=true

theorem clauseTrue_append (a : Word) (c d : List Literal) :
    clauseTrue a (c++d)↔clauseTrue a c∨clauseTrue a d := by
  constructor
  · rintro ⟨l,h,hv⟩
    rcases List.mem_append.mp h with hp|hq
    · exact Or.inl ⟨l,hp,hv⟩
    · exact Or.inr ⟨l,hq,hv⟩
  · rintro (⟨l,h,hv⟩|⟨l,h,hv⟩)
    · exact ⟨l,List.mem_append_left _ h,hv⟩
    · exact ⟨l,List.mem_append_right _ h,hv⟩

/-- Guarded local resolution is still literal resolution after a
disjoint-variable shift; same selector prefix T is retained. -/
theorem guarded_resolve (a : Word) (T C D : List Literal) (p : Nat)
    (hC : clauseTrue a (T++⟨p,true⟩::C))
    (hD : clauseTrue a (T++⟨p,false⟩::D)) :
    clauseTrue a (T++C++D) := by
  rw [List.append_assoc,clauseTrue_append,clauseTrue_append]
  by_cases ht : clauseTrue a T
  · exact Or.inl ht
  · right
    have hc:clauseTrue a (⟨p,true⟩::C) :=
      ((clauseTrue_append _ _ _).mp hC).resolve_left ht
    have hd:clauseTrue a (⟨p,false⟩::D) :=
      ((clauseTrue_append _ _ _).mp hD).resolve_left ht
    obtain ⟨u,hu,hv⟩:=hc
    obtain ⟨v,hv',hw⟩:=hd
    rcases List.mem_cons.mp hu with rfl|h
    · rcases List.mem_cons.mp hv' with rfl|h'
      · unfold litTrue at hv hw
        cases he:a[p]? with
        | none => simp [he] at hv
        | some b => cases b <;> simp_all
      · exact Or.inr ⟨v,h',hw⟩
    · exact Or.inl ⟨u,h,hv⟩

/-- Dropping one selector from the literal negated suffix when the positive
and negative path-blocking clauses have both been derived. -/
theorem eliminate_selector (a : Word) (T : List Literal) (p : Nat)
    (hC : clauseTrue a (T++[⟨p,true⟩]))
    (hD : clauseTrue a (T++[⟨p,false⟩])) :
    clauseTrue a T := by
  simpa using guarded_resolve a T [] [] p hC hD

theorem verified_index {fs : List CNF} {ws : List Word}
    (h : VerifiedRows fs ws) (i : Nat) (f : CNF) (hf : fs[i]?=some f) :
    ∃ w, ws[i]?=some w ∧ RawParser.verify (encodeCNF f) (w++[true])=true := by
  induction h generalizing i with
  | nil => simp at hf
  | @cons g gs a as hg hs ih =>
    cases i with
    | zero =>
      simp at hf
      subst f
      exact ⟨a,rfl,(marked_exact g a).trans hg⟩
    | succ j =>
      exact ih j hf

#print axioms join_width
#print axioms shift_lit_drop
#print axioms shift_body
#print axioms body_append
#print axioms join_extract
#print axioms body_extend
#print axioms join_inject
#print axioms compilePath_inject
#print axioms compilePath_project
#print axioms guard_inject
#print axioms guard_project
#print axioms litCount_raw
#print axioms raw_upper
#print axioms path_width_paid
#print axioms path_clause_paid
#print axioms path_lit_paid
#print axioms path_size_paid
#print axioms compiled_budget
#print axioms guard_size_paid
#print axioms guarded_resolve
#print axioms eliminate_selector
#print axioms verified_index
end PathCompiler2707
