import PaperII

namespace ATG.PaperII.Prefix3323
open Selector

def unitsFrom : Nat → Word → CNF
  | _, [] => []
  | i, b::bs => [[⟨i,b⟩]] ++ unitsFrom (i+1) bs

def restricted (f : CNF) (p : Word) : CNF := f ++ unitsFrom 0 p

def rawQuery (F p : Word) : Word :=
  match RawParser.parse F with
  | none => encodeCNF [[]]
  | some f => if p.length ≤ formulaWidth f then encodeCNF (restricted f p)
              else encodeCNF [[]]

theorem units_bound (i : Nat) (p : Word) (c : List Literal) (hc : c ∈ unitsFrom i p)
    (l : Literal) (hl : l ∈ c) :
    i ≤ l.zeroBasedName ∧ l.zeroBasedName < i+p.length := by
  induction p generalizing i with
  | nil => simp [unitsFrom] at hc
  | cons b bs ih =>
    simp only [unitsFrom,List.singleton_append,List.mem_cons] at hc
    rcases hc with rfl|hc
    · simp at hl
      subst l
      simp
    · have h:=ih (i+1) hc
      simp only [List.length_cons]
      omega

theorem restricted_width (f : CNF) (p : Word) (hp : p.length ≤ formulaWidth f) :
    formulaWidth (restricted f p) = formulaWidth f := by
  apply Nat.le_antisymm
  · apply width_le
    intro c hc l hl
    rcases List.mem_append.mp hc with hf|hu
    · have h:=literal_lt_width hf hl
      omega
    · have h:=units_bound 0 p c hu l hl
      omega
  · apply width_le
    intro c hc l hl
    have h : c ∈ restricted f p := List.mem_append_left _ hc
    have h':=literal_lt_width h hl
    omega

theorem units_body (i : Nat) (p a : Word) :
    bodyTrue (unitsFrom i p) a ↔
      ∀ j, j<p.length → a[i+j]?=p[j]? := by
  induction p generalizing i with
  | nil => simp [unitsFrom,bodyTrue]
  | cons b bs ih =>
    simp only [unitsFrom,List.singleton_append]
    constructor
    · intro h j hj
      cases j with
      | zero =>
        have h0:=h [⟨i,b⟩] (by simp)
        rcases h0 with ⟨l,hl,ht⟩
        simp at hl
        subst l
        cases he:a[i]? <;> simp [litTrue,he] at ht
        simp [he,ht]
      | succ j =>
        have htail : bodyTrue (unitsFrom (i+1) bs) a :=
          fun c hc => h c (by simp [hc])
        have hv := (ih (i+1)).mp htail j (by simpa using hj)
        simpa [Nat.add_assoc,Nat.add_comm 1 j] using hv
    · intro h c hc
      simp only [List.mem_cons] at hc
      rcases hc with rfl|hc
      · refine ⟨⟨i,b⟩,by simp,?_⟩
        have h0:=h 0 (by simp)
        have h0' : a[i]?=some b := by simpa using h0
        simp [litTrue,h0']
      · apply (ih (i+1)).mpr ?_ c hc
        intro j hj
        have hv:=h (j+1) (by simpa using hj)
        change a[i+(j+1)]?=bs[j]? at hv
        simpa only [Nat.add_assoc,Nat.add_comm 1 j] using hv

def prefixEq (p a : Word) : Prop :=
    ∀ j, j<p.length → a[j]?=p[j]?

theorem restricted_semantic (f : CNF) (p a : Word) (hp : p.length ≤ formulaWidth f) :
    semanticVerify (restricted f p) a = true ↔
      semanticVerify f a = true ∧ prefixEq p a := by
  rw [semantic_iff,semantic_iff,restricted_width _ _ hp]
  have hb : bodyTrue (restricted f p) a ↔ bodyTrue f a ∧ bodyTrue (unitsFrom 0 p) a := by
    constructor
    · intro h
      exact ⟨fun c hc=>h c (List.mem_append_left _ hc),
             fun c hc=>h c (List.mem_append_right _ hc)⟩
    · rintro ⟨hf,hu⟩ c hc
      exact (List.mem_append.mp hc).elim (hf c) (hu c)
  rw [hb,units_body]
  simp [prefixEq]
  exact and_assoc.symm

theorem raw_query_exact (f : CNF) (p a : Word) (hp : p.length ≤ formulaWidth f) :
    RawParser.verify (rawQuery (encodeCNF f) p) (a++[true]) = true ↔
      RawParser.verify (encodeCNF f) (a++[true]) = true ∧ prefixEq p a := by
  unfold rawQuery
  simp only [RawParser.parse_complete,hp,if_true]
  simp only [RawParser.verify,RawParser.parse_complete,
    (RawParser.stripMarker_iff _ _).mpr rfl]
  exact restricted_semantic f p a hp

theorem unit_length (i : Nat) (b : Bool) :
    (encodeClause [⟨i,b⟩]).length = 3*(i+1)+12 := by
  simp [encodeClause,tokenOpen,tokenClose,RawParser.literal_length]

theorem unit_budget (i n : Nat) (p : Word) (h : i+p.length ≤ n) :
    (((unitsFrom i p).map encodeClause).flatten).length ≤ p.length*(3*n+12) := by
  induction p generalizing i with
  | nil => simp [unitsFrom]
  | cons b p ih =>
    simp only [unitsFrom,List.singleton_append,List.map_cons,List.flatten_cons,
      List.length_append,List.length_cons]
    rw [unit_length]
    have ht:=ih (i+1) (by simpa [Nat.add_assoc,Nat.add_comm 1 p.length] using h)
    have hi : i+1≤n := by simp at h; omega
    rw [Nat.add_mul, Nat.one_mul]
    omega

theorem raw_query_budget (F p : Word) :
    (rawQuery F p).length ≤ F.length + F.length*(3*F.length+12) + 7 := by
  unfold rawQuery
  split
  · have h : (encodeCNF ([[]] : CNF)).length=7 := by decide
    omega
  · rename_i f hf
    split
    · rename_i hp
      have hs := RawParser.parse_sound hf
      have hwidth:= RawParser.formulaWidth_bound f
      rw [hs] at hwidth
      have hpn : p.length ≤ F.length := by omega
      have hu:=unit_budget 0 F.length p (by simpa using hpn)
      have hm:=Nat.mul_le_mul_right (3*F.length+12) hpn
      have he : (encodeCNF (restricted f p)).length =
        (encodeCNF f).length + (((unitsFrom 0 p).map encodeClause).flatten).length := by
        simp [restricted,encodeCNF,List.map_append,List.flatten_append]
        omega
      rw [he,hs]
      omega
    · have h : (encodeCNF ([[]] : CNF)).length=7 := by decide
      omega

#print axioms units_bound
#print axioms restricted_width
#print axioms units_body
#print axioms restricted_semantic
#print axioms raw_query_exact
#print axioms raw_query_budget
end ATG.PaperII.Prefix3323

namespace ATG.PaperII.Prefix3323
open Selector

theorem prefix_iff_take (p a : Word) : prefixEq p a ↔ a.take p.length = p := by
  constructor
  · intro h
    apply List.ext_getElem?
    intro j
    rw [List.getElem?_take]
    split
    · exact h j (by assumption)
    · symm; apply List.getElem?_eq_none; omega
  · intro h j hj
    have hh:=congrArg (fun x : Word => x[j]?) h
    simpa [List.getElem?_take,hj] using hh

theorem prefix_extend (p a : Word) (h : prefixEq p a) (hlen : p.length<a.length) :
    ∃ b : Bool, prefixEq (p++[b]) a := by
  refine ⟨a[p.length],?_⟩
  intro j hj
  by_cases ht : j<p.length
  · rw [List.getElem?_append_left ht]
    exact h j ht
  · have he : j=p.length := by simp at hj; omega
    subst j
    rw [List.getElem?_append_right (by omega),List.getElem?_eq_getElem hlen]
    simp

theorem prefix_complete (p a : Word) (h : prefixEq p a) (hlen : p.length=a.length) : a=p := by
  have hp := prefix_iff_take p a |>.mp h
  simpa [hlen] using hp

def hasPrefix (f : CNF) (p : Word) : Prop :=
    ∃ a, semanticVerify f a = true ∧ prefixEq p a

theorem hasPrefix_split (f : CNF) (p : Word) (hp : p.length < formulaWidth f)
    (h : hasPrefix f p) : hasPrefix f (p++[false]) ∨ hasPrefix f (p++[true]) := by
  obtain ⟨a,ha,hp'⟩:=h
  obtain ⟨hlen,_⟩:=(semantic_iff _ _).mp ha
  obtain ⟨b,hb⟩:=prefix_extend p a hp' (by omega)
  cases b
  · exact Or.inl ⟨a,ha,hb⟩
  · exact Or.inr ⟨a,ha,hb⟩

theorem raw_exists_iff (f : CNF) (p : Word) (hp : p.length ≤ formulaWidth f) :
    (∃ w, RawParser.verify (rawQuery (encodeCNF f) p) w = true) ↔ hasPrefix f p := by
  constructor
  · rintro ⟨w,hw⟩
    obtain ⟨a,hmark,_,_,_⟩:=(RawParser.verify_iff _ _).mp hw
    rw [←hmark] at hw
    have h:=(raw_query_exact f p a hp).mp hw
    refine ⟨a,?_,h.2⟩
    simpa [RawParser.verify,RawParser.parse_complete,
      (RawParser.stripMarker_iff _ _).mpr rfl] using h.1
  · rintro ⟨a,ha,hpa⟩
    refine ⟨a++[true],(raw_query_exact f p a hp).mpr ⟨?_,hpa⟩⟩
    simpa [RawParser.verify,RawParser.parse_complete,
      (RawParser.stripMarker_iff _ _).mpr rfl] using ha

def greedy (decideSAT : Word → Bool) (F : Word) : Nat → Word → Word
  | 0, p => p
  | n+1, p =>
    let b := !(decideSAT (rawQuery F (p++[false])))
    greedy decideSAT F n (p++[b])

theorem greedy_correct (D : Word → Bool) (f : CNF)
    (hD : ∀ F, D F=true ↔ ∃ w, RawParser.verify F w=true)
    (p : Word) (n : Nat) (hn : p.length+n=formulaWidth f)
    (hp : hasPrefix f p) :
    semanticVerify f (greedy D (encodeCNF f) n p)=true := by
  induction n generalizing p with
  | zero =>
    obtain ⟨a,ha,hpa⟩:=hp
    obtain ⟨hlen,_⟩:=(semantic_iff _ _).mp ha
    have he:=prefix_complete p a hpa (by omega)
    simpa [greedy,he] using ha
  | succ n ih =>
    have hlt : p.length<formulaWidth f := by omega
    have hle : (p++[false]).length≤formulaWidth f := by simp; omega
    have hiff := (hD (rawQuery (encodeCNF f) (p++[false]))).trans
      (raw_exists_iff f _ hle)
    cases hd : D (rawQuery (encodeCNF f) (p++[false]))
    · have hnop : ¬hasPrefix f (p++[false]) := by
        intro h; have hh:=hiff.mpr h; rw [hd] at hh; contradiction
      have hyes : hasPrefix f (p++[true]) := (hasPrefix_split f p hlt hp).resolve_left hnop
      simp only [greedy,hd,Bool.not_false]
      exact ih (p++[true]) (by simp; omega) hyes
    · simp only [greedy,hd,Bool.not_true]
      exact ih (p++[false]) (by simp; omega) (hiff.mp hd)

theorem greedy_length (D : Word → Bool) (F : Word) (n : Nat) (p : Word) :
    (greedy D F n p).length = p.length+n := by
  induction n generalizing p with
  | zero => simp [greedy]
  | succ n ih => simp [greedy,ih]; omega

theorem greedy_marked (D : Word → Bool) (f : CNF)
    (hD : ∀ F, D F=true ↔ ∃ w, RawParser.verify F w=true)
    (hsat : ∃ w, RawParser.verify (encodeCNF f) w=true) :
    RawParser.verify (encodeCNF f) (greedy D (encodeCNF f) (formulaWidth f) [] ++ [true]) = true := by
  obtain ⟨w,hw⟩:=hsat
  obtain ⟨a,hmark,g,hg,ha⟩:=(RawParser.verify_iff _ _).mp hw
  have he : g=f := RawParser.formula_encoding_injective hg
  subst g
  have h:hasPrefix f [] := ⟨a,ha,by simp [prefixEq]⟩
  have hc:=greedy_correct D f hD [] (formulaWidth f) (by simp) h
  simpa [RawParser.verify,RawParser.parse_complete,
    (RawParser.stripMarker_iff _ _).mpr rfl] using hc

#print axioms prefix_iff_take
#print axioms prefix_extend
#print axioms prefix_complete
#print axioms hasPrefix_split
#print axioms raw_exists_iff
#print axioms greedy_correct
#print axioms greedy_length
#print axioms greedy_marked
end ATG.PaperII.Prefix3323

namespace ATG.PaperII.Prefix3323
theorem raw_query_legal_budget (f : CNF) (p : Word) (hp : p.length ≤ formulaWidth f) :
    (rawQuery (encodeCNF f) p).length ≤
      (encodeCNF f).length + (encodeCNF f).length*(3*(encodeCNF f).length+12) := by
  have hw:=RawParser.formulaWidth_bound f
  have hpn : p.length ≤ (encodeCNF f).length := by omega
  have hu:=unit_budget 0 (encodeCNF f).length p (by simpa using hpn)
  have hm:=Nat.mul_le_mul_right (3*(encodeCNF f).length+12) hpn
  simp only [rawQuery,RawParser.parse_complete,hp,if_true]
  have he : (encodeCNF (restricted f p)).length =
    (encodeCNF f).length + (((unitsFrom 0 p).map encodeClause).flatten).length := by
    simp [restricted,encodeCNF,List.map_append,List.flatten_append]
    omega
  omega

theorem cube_bound (n : Nat) : n+n*(3*n+12)+2 ≤ (n+2)^3 := by
  simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul,Nat.mul_add,Nat.add_mul]
  simp only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]
  simp only [← Nat.mul_assoc n n 3, ← Nat.mul_assoc n n 2]
  have h := Nat.le_mul_self n
  omega

theorem raw_query_cube (f : CNF) (p : Word) (hp : p.length ≤ formulaWidth f) :
    (rawQuery (encodeCNF f) p).length+2 ≤ ((encodeCNF f).length+2)^3 := by
  have h:=raw_query_legal_budget f p hp
  exact Nat.le_trans (Nat.add_le_add_right h 2) (cube_bound _)

#print axioms raw_query_legal_budget
#print axioms cube_bound
#print axioms raw_query_cube
end ATG.PaperII.Prefix3323
