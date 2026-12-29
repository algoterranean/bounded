import PaperII

namespace ATG.PaperII.HistoricalCook2429
open ATG.PaperII
open RawParser
open Selector

abbrev Clause3 (n : Nat) := Fin 3 → Fin n × Bool
abbrev CNF3 (n m : Nat) := Fin m → Clause3 n

def lowerLit {n : Nat} (l : Fin n × Bool) : Literal := ⟨l.1.val,l.2⟩
def lowerClause {n : Nat} (c : Clause3 n) : List Literal := List.ofFn (fun j => lowerLit (c j))
def padding (n : Nat) : List Literal := [⟨n,true⟩,⟨n,false⟩]

/-- Historical grammar insists on exact width, not merely upper bound.
    The final tautology makes even unused highest variables legal, without
    changing any assignment or introducing any new variable. -/
def lowerCNF {n m : Nat} (c : CNF3 (n+1) m) : CNF :=
  List.ofFn (fun i => lowerClause (c i)) ++ [padding n]

theorem lowerCNF_width {n m : Nat} (c : CNF3 (n+1) m) :
    formulaWidth (lowerCNF c) = n+1 := by
  apply Nat.le_antisymm
  · apply width_le
    intro cl hc l hl
    simp only [lowerCNF,List.mem_append,List.mem_singleton] at hc
    rcases hc with hc|rfl
    · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hc
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hl
      exact (c i j).1.isLt
    · simp [padding] at hl
      rcases hl with rfl|rfl <;> exact Nat.le_refl _
  · have hh : (⟨n,true⟩ : Literal) ∈ padding n := by simp [padding]
    have hc : padding n ∈ lowerCNF c := by simp [lowerCNF]
    exact literal_lt_width hc hh

def meaning {n : Nat} (a : Fin n → Bool) (l : Fin n × Bool) : Prop :=
  a l.1 = l.2

theorem lowerLit_ofFn {n : Nat} (a : Fin n → Bool) (l : Fin n × Bool) :
    litTrue (List.ofFn a) (lowerLit l) = true ↔ meaning a l := by
  have hh : l.1.val < (List.ofFn a).length := by simp
  rw [litTrue]
  change (match (List.ofFn a)[l.1.val]? with
    | none => false
    | some b => b == l.2) = true ↔ meaning a l
  rw [List.getElem?_eq_getElem hh]
  simp [meaning]

theorem pad_ofFn {n : Nat} (a : Fin (n+1) → Bool) :
    (padding n).any (litTrue (List.ofFn a)) = true := by
  have hh : n < (List.ofFn a).length := by simp
  simp only [padding,List.any_cons,List.any_nil,Bool.or_false,litTrue,
    List.getElem?_eq_getElem hh,List.getElem_ofFn]
  cases a ⟨n,by omega⟩ <;> rfl

theorem lowerCNF_semantic {n m : Nat} (c : CNF3 (n+1) m)
    (a : Fin (n+1) → Bool) :
    semanticVerify (lowerCNF c) (List.ofFn a) = true ↔
      ∀ i : Fin m, ∃ j : Fin 3, meaning a (c i j) := by
  simp only [semanticVerify,lowerCNF_width,List.length_ofFn,beq_self_eq_true,
    Bool.true_and,List.all_eq_true]
  constructor
  · intro h i
    have hc : lowerClause (c i) ∈ lowerCNF c := by
      simp [lowerCNF,List.mem_ofFn]
    obtain ⟨l,hl,hv⟩ := List.any_eq_true.mp (h _ hc)
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hl
    exact ⟨j,(lowerLit_ofFn a _).mp hv⟩
  · intro h cl hc
    simp only [lowerCNF,List.mem_append,List.mem_singleton] at hc
    rcases hc with hc|rfl
    · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hc
      obtain ⟨j,hj⟩ := h i
      exact List.any_eq_true.mpr ⟨lowerLit (c i j),List.mem_ofFn.mpr ⟨j,rfl⟩,
        (lowerLit_ofFn a _).mpr hj⟩
    · exact pad_ofFn a

/-- A genuinely marked historical formula and assignment; actual native
    raw-parser verification, not a stand-in for SAT. -/
theorem historical_verify {n m : Nat} (c : CNF3 (n+1) m)
    (a : Fin (n+1) → Bool) :
    RawParser.verify (encodeCNF (lowerCNF c)) (List.ofFn a ++ [true]) = true ↔
      ∀ i : Fin m, ∃ j : Fin 3, meaning a (c i j) := by
  rw [marked_exact]
  exact lowerCNF_semantic c a

def readBits (n : Nat) (a : Word) : Fin n → Bool :=
  fun j => a.getD j.val false

theorem readBits_ofFn {n : Nat} (a : Fin n → Bool) :
    readBits n (List.ofFn a) = a := by
  funext j
  have hj : j.val < (List.ofFn a).length := by simp
  simp [readBits,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj]

theorem ofFn_readBits (n : Nat) (a : Word) (h : a.length = n) :
    List.ofFn (readBits n a) = a := by
  apply List.ext_get
  · simp [h]
  · intro i hi hj
    simp [readBits,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj]

/-- Decode EVERY accepted raw assignment, not just specially constructed
    tableau extensions. Its actual exact length follows from the historical
    verifier and the last-variable tautology. -/
theorem historical_decode {n m : Nat} (c : CNF3 (n+1) m) (a : Word)
    (h : RawParser.verify (encodeCNF (lowerCNF c)) (a ++ [true]) = true) :
    a.length = n+1 ∧ ∀ i : Fin m, ∃ j : Fin 3, meaning (readBits (n+1) a) (c i j) := by
  have hlen : a.length = n+1 := by
    rw [marked_exact,semanticVerify,Bool.and_eq_true,beq_iff_eq,lowerCNF_width] at h
    exact h.1
  have hv := (historical_verify c (readBits (n+1) a))
  rw [ofFn_readBits _ _ hlen] at hv
  exact ⟨hlen,hv.mp h⟩

/-- The fixed witness extraction ignores the chart bit (variable zero)
    and all internal gate values. The extracted original certificate bits
    are exactly an ordinary contiguous substring of the historical answer. -/
def witnessSlice (d : Nat) (a : Word) : Word := (a.drop 1).take d

theorem witnessSlice_exact (d k : Nat) (a : Word) (h : a.length = d+k+1) :
    witnessSlice d a = List.ofFn (fun i : Fin d =>
      readBits (d+k+1) a ⟨i.val+1,by omega⟩) := by
  apply List.ext_get
  · simp [witnessSlice,h]
  · intro i hi hj
    have hb : i+1 < a.length := by
      have hh : i < d := by simpa using hj
      omega
    simp [witnessSlice,readBits,List.get_eq_getElem,List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hb,Nat.add_comm]

private theorem flatten_map_bound {α β : Type} (xs : List α) (f : α → List β)
    (b : Nat) (h : ∀ a ∈ xs, (f a).length ≤ b) :
    ((xs.map f).flatten).length ≤ xs.length * b := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons,List.flatten_cons,List.length_append,List.length_cons,
      Nat.add_mul,Nat.one_mul]
    have ha := h a (by simp)
    have hs := ih (fun a ha => h a (by simp [ha]))
    omega

theorem lowerCNF_poly_size {n m : Nat} (c : CNF3 (n+1) m) :
    (encodeCNF (lowerCNF c)).length ≤ (m+1)*(3*(3*(n+1)+6)+6)+1 := by
  have hClauses : ∀ cl ∈ lowerCNF c, cl.length ≤ 3 := by
    intro cl h
    simp only [lowerCNF,List.mem_append,List.mem_singleton] at h
    rcases h with h|rfl
    · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
      simp [lowerClause]
    · simp [padding]
  have hWidth : ∀ cl ∈ lowerCNF c, ∀ l ∈ cl, l.zeroBasedName+1 ≤ n+1 := by
    intro cl hc l hl
    have hh := literal_lt_width hc hl
    rw [lowerCNF_width] at hh
    omega
  have hCl : ∀ cl ∈ lowerCNF c, (encodeClause cl).length ≤ 3*(3*(n+1)+6)+6 := by
    intro cl hc
    have hh := flatten_map_bound cl encodeLiteral (3*(n+1)+6) (fun l hl => by
      rw [literal_length]
      have hw := hWidth cl hc l hl
      omega)
    have hmul := Nat.mul_le_mul_right (3*(n+1)+6) (hClauses cl hc)
    simp only [encodeClause,List.length_append,tokenOpen,tokenClose,List.length_cons,List.length_nil]
    omega
  have hMain := flatten_map_bound (lowerCNF c) encodeClause (3*(3*(n+1)+6)+6) hCl
  have hlen : (lowerCNF c).length = m+1 := by simp [lowerCNF]
  rw [hlen] at hMain
  simp only [encodeCNF,List.length_append,List.length_cons,List.length_nil]
  omega

#print axioms lowerCNF_poly_size
#print axioms witnessSlice_exact
#print axioms lowerCNF_width
#print axioms lowerLit_ofFn
#print axioms pad_ofFn
#print axioms lowerCNF_semantic
#print axioms historical_verify
#print axioms readBits_ofFn
#print axioms ofFn_readBits
#print axioms historical_decode
end ATG.PaperII.HistoricalCook2429
