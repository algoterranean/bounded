import PromiseSchema3647
import PaperIIIInterpreterCode

namespace ROOT3647.Loader
open PaperI.Native ATGPaperIIIModNative ATGPaperIIIInterpreterCode
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

-- Prefix writes a framed binary parameter on work tape A, then rewinds A
-- and enters the shifted fixed template. Input and output are untouched.
def offset (p : Bits) : Nat := 2*p.length+1
def loadRow (p : Bits) (s a b : Nat) : Row :=
  if s<p.length then ⟨s+1,[bitNat (p.getD s false)+1,b,1,2,1,0]⟩
  else if s<2*p.length then ⟨s+1,[a,b,1,0,1,0]⟩
  else ⟨s+1,[a,b,1,1,1,0]⟩
def shiftRow (k : Nat) (r : Row) : Row := ⟨k+r.dest,r.actions⟩
def prefixRows (p : Bits) : List Row :=
  (List.range (offset p*36)).map fun i => loadRow p (i/36) (i/3%3) (i%3)
def specialize (C : Code) (p : Bits) : Code :=
  ⟨offset p+C.q, prefixRows p ++ C.rows.map (shiftRow (offset p))⟩
def word (C : Code) (p : Bits) : Bits :=
  let S := specialize C p
  mark (List.replicate S.q true ++ false :: S.rows.flatMap (rowWord S.q))

theorem prefix_len (p : Bits) : (prefixRows p).length=offset p*36 := by simp [prefixRows]
theorem load_legal (C : Code) (p : Bits) (s a b : Nat)
    (hs : s<offset p) (ha : a<3) (hb : b<3) :
    rowOK .search (offset p+C.q) (loadRow p s a b)=true := by
  apply (rowOK_iff .search _ _).mpr
  have hbit : bitNat (p.getD s false)+1<3 := by
    cases p.getD s false <;> decide
  by_cases h0 : s<p.length
  · rw [loadRow,if_pos h0]
    refine ⟨by simp; omega,rfl,?_⟩
    intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with h|h|h|h|h|h <;> subst z <;> omega
  · by_cases h1 : s<2*p.length
    · rw [loadRow,if_neg h0,if_pos h1]
      simp [fields,ha,hb]; omega
    · rw [loadRow,if_neg h0,if_neg h1]
      simp [fields,ha,hb]; omega
theorem shift_legal (C : Code) (p : Bits) (r : Row)
    (h : rowOK .search C.q r=true) :
    rowOK .search (offset p+C.q) (shiftRow (offset p) r)=true := by
  rcases (rowOK_iff .search C.q r).mp h with ⟨hd,hl,ha⟩
  exact (rowOK_iff .search _ _).mpr ⟨by simp [shiftRow]; omega,hl,ha⟩
theorem table_len (C : Code) (p : Bits) (hl : C.rows.length=C.q*36) :
    (specialize C p).rows.length=(specialize C p).q*scans .search := by
  simp [specialize,prefix_len,hl,search_scans,Nat.add_mul]
theorem table_legal (C : Code) (p : Bits) (h : ∀ r∈C.rows,rowOK .search C.q r=true) :
    ∀ r∈(specialize C p).rows,rowOK .search (specialize C p).q r=true := by
  intro r hr
  simp only [specialize,List.mem_append] at hr
  rcases hr with hpre | hpost
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hpre
    have hi' := List.mem_range.mp hi
    exact load_legal C p _ _ _ (by omega) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
  · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hpost
    exact shift_legal C p r (h r hr)
theorem parse_specialize (C : Code) (p : Bits) (hl : C.rows.length=C.q*36)
    (h : ∀ r∈C.rows,rowOK .search C.q r=true) :
    parseMarked .search (word C p)=some (specialize C p) := by
  unfold word
  apply fixed_table_valid
  · simp [specialize,offset]
  · exact table_len C p hl
  · exact table_legal C p h
theorem parse_from_actual (E : Bits) (C : Code) (p : Bits)
    (h : parseMarked .search E=some C) :
    parseMarked .search (word C p)=some (specialize C p) := by
  have ⟨hl,hr⟩ := parseMarked_rows h
  exact parse_specialize C p (by simpa [search_scans] using hl)
    (fun r hm => (rowOK_iff .search C.q r).mpr (hr r hm))
theorem prefix_lookup (C : Code) (p : Bits) (s i a b : Nat)
    (hs : s<offset p) (hi : i<4) (ha : a<3) (hb : b<3) :
    (specialize C p).rows.getD (36*s+9*i+3*a+b) (defaultRow (specialize C p).q)=loadRow p s a b := by
  have hh : 36*s+9*i+3*a+b < (prefixRows p).length := by rw [prefix_len]; omega
  have h0 : (36*s+9*i+3*a+b)/36=s := by omega
  have h1 : (36*s+9*i+3*a+b)/3%3=a := by omega
  have h2 : (36*s+9*i+3*a+b)%3=b := by omega
  change (prefixRows p ++ C.rows.map (shiftRow (offset p))).getD
    (36*s+9*i+3*a+b) (defaultRow (specialize C p).q) = _
  rw [List.getD_eq_getElem?_getD,List.getElem?_append_left hh]
  simp [prefixRows,List.getElem?_map,List.getElem?_range (by simpa [prefix_len] using hh),h0,h1,h2]
theorem shifted_lookup (C : Code) (p : Bits) (j : Nat) (hj : j<C.rows.length) :
    (specialize C p).rows.getD (offset p*36+j) (defaultRow (specialize C p).q)=
      shiftRow (offset p) (C.rows.getD j (defaultRow C.q)) := by
  simp [specialize,List.getD_eq_getElem?_getD,List.getElem?_append_right,
    prefix_len,hj,Nat.add_sub_cancel_left,List.getElem?_map]
theorem q_linear (C : Code) (p : Bits) : (specialize C p).q=2*p.length+1+C.q := rfl
theorem physical_word_size (C : Code) (p : Bits) (hl : C.rows.length=C.q*36)
    (h : ∀ r∈C.rows,rowOK .search C.q r=true) :
    let q := (specialize C p).q
    (word C p).length ≤ q+2+36*q*(q+14) := by
  dsimp only
  rw [parseMarked_length (parse_specialize C p hl h)]
  have hw : width (specialize C p).q ≤ (specialize C p).q+2 := by
    unfold width
    exact Nat.add_le_add_right (Nat.log2_le_self _) 1
  unfold rowWidth
  simp only [search_scans,fields]
  have hh : (specialize C p).q*36*(width (specialize C p).q+2*6) ≤
      ((specialize C p).q*36)*((specialize C p).q+14) := by
    apply Nat.mul_le_mul_left
    omega
  rw [Nat.mul_comm 36 (specialize C p).q]
  omega
#print axioms prefix_len
#print axioms load_legal
#print axioms shift_legal
#print axioms table_len
#print axioms table_legal
#print axioms parse_specialize
#print axioms parse_from_actual
#print axioms prefix_lookup
#print axioms shifted_lookup
#print axioms q_linear
#print axioms physical_word_size
end ROOT3647.Loader
