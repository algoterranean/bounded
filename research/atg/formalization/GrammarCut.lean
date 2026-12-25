import GrammarRecords
import PowerGrammarHorizon

/-! Genuine retained literal G_J grammar code and agreement of its
coordinate standard language with the literal P2 predicate in the actual cut.
The remaining old-language record/parse checker correspondence is separate. -/
namespace ATG.GrammarCut
open ATG.TwoSorted ATG.NonstandardArithmetic ATG.NonstandardStrings ATG.CanonicalStrings
open ATG.PowerGrammarHorizon ATG.GrammarRecords Filter
noncomputable section

theorem code_canon (J : Nat) : Canon (code J) := by
  right
  simp [code,encodeGrammar,List.getLast?_append,List.getLast?_cons]

theorem code_size_bound (J : Nat) (hJ : 1≤J) :
    (code J).length ≤ J+4 + (2*J+1)*(3*(J+2)+2) := by
  rw [code_length J hJ]
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_left
  unfold ruleWidth width
  have h := Nat.log2_le_self (J+1)
  omega

theorem poly_add_seq (f g : Nat → Nat) (hf : Poly (ofSeq f)) (hg : Poly (ofSeq g)) :
    Poly (ofSeq fun i => f i+g i) := by
  have h := poly_add hf hg
  rwa [addM_seq] at h

theorem poly_mul_seq (f g : Nat → Nat) (hf : Poly (ofSeq f)) (hg : Poly (ofSeq g)) :
    Poly (ofSeq fun i => f i*g i) := by
  have h := poly_mul hf hg
  rwa [mulM_seq] at h

theorem literal_grammar_retained :
    Poly (Len (ofStrings fun i => code (depth i))) := by
  have hj : Poly (ofSeq depth) := ⟨2,leM_refl _⟩
  have h1 := poly_add_seq depth (fun _ => 4) hj (std_poly 4)
  have h2 := poly_add_seq (fun i => 2*depth i) (fun _=>1)
    (poly_mul_seq (fun _=>2) depth (std_poly 2) hj) (std_poly 1)
  have h3 := poly_add_seq (fun i => 3*(depth i+2)) (fun _=>2)
    (poly_mul_seq (fun _=>3) (fun i=>depth i+2) (std_poly 3)
      (poly_add_seq depth (fun _=>2) hj (std_poly 2))) (std_poly 2)
  have hbound := poly_add_seq _ _ h1 (poly_mul_seq _ _ h2 h3)
  apply poly_initial hbound
  exact (leM_seq _ _).mpr (Filter.Eventually.of_forall fun i =>
    code_size_bound (depth i) (by unfold depth; exact Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by omega))))

def literalGrammar : canonicalCut.Str :=
  ⟨ofStrings (fun i => code (depth i)),
    (canonS_rep _).mpr (Filter.Eventually.of_forall fun i => code_canon (depth i)),
    literal_grammar_retained⟩

/-- Canonical marker and absence of data bits give exactly the raw zero word. -/
theorem marked_zero_word (n : Nat) (F : List Bool) (hl : F.length=n+1)
    (hm : rawBit n F) (hz : ∀ i<n, ¬rawBit i F) :
    F = List.replicate n false ++ [true] := by
  have hlen : F.length=(List.replicate n false ++ [true]).length := by simpa using hl
  apply List.ext_getElem hlen
  intro i hi hj
  have hin : i≤n := by omega
  by_cases h : i=n
  · subst i
    have hbit := hm
    simp only [rawBit,List.getElem?_eq_getElem hi,Option.getD_some] at hbit
    rw [hbit]
    have hget : (List.replicate n false ++ [true])[n]?=some true := by
      rw [List.getElem?_append_right (by simp)]
      simp
    exact Option.some.inj (hget.symm.trans (List.getElem?_eq_getElem hj))
  · have hlt : i<n := by omega
    have hn := hz i hlt
    simp only [rawBit,List.getElem?_eq_getElem hi,Option.getD_some] at hn
    have he : F[i]=false := by cases hF : F[i] <;> simp_all
    rw [he]
    have hget : (List.replicate n false ++ [true])[i]?=some false := by
      rw [List.getElem?_append_left (by simpa using hlt)]
      simp [List.getElem?_replicate,hlt]
    exact Option.some.inj (hget.symm.trans (List.getElem?_eq_getElem hj))

theorem zero_marked_bits (n : Nat) :
    (List.replicate n false ++ [true]).length=n+1 ∧
      rawBit n (List.replicate n false ++ [true]) ∧
      ∀ i<n, ¬rawBit i (List.replicate n false ++ [true]) := by
  refine ⟨by simp,?_ ,?_⟩
  · unfold rawBit
    rw [List.getElem?_append_right (by simp)]
    simp
  · intro i h
    unfold rawBit
    rw [List.getElem?_append_left (by simpa using h)]
    simp [List.getElem?_replicate,h]

/-- Actual standard recognition by the ordinary decoded grammar, on a
marked raw word at its stated length. -/
def recognizes (G F : List Bool) (n : Nat) : Prop :=
  F.length=n+1 ∧ rawBit n F ∧
    ∃ q eps rules, decodeGrammar G = some (q,eps,rules) ∧
      ((n=0 ∧ eps=true) ∨ Derive rules 0 (F.take n))

theorem grammar_recognition (J n : Nat) (F : List Bool) (hJ : 1≤J) :
    recognizes (code J) F n ↔
      F.length=n+1 ∧ rawBit n F ∧
      (∃ k≤J, n=2^k) ∧ ∀ j<n, ¬rawBit j F := by
  constructor
  · rintro ⟨hlen,hm,q,eps,rules,hdecode,hmem⟩
    rw [code_decodes J hJ] at hdecode
    simp only [Option.some.injEq,Prod.mk.injEq] at hdecode
    obtain ⟨rfl,rfl,rfl⟩ := hdecode
    simp at hmem
    obtain ⟨k,hk,hw⟩ := (grammar_exact J hJ (F.take n)).mp hmem
    have hnl : n=2^k := by
      have h := congrArg List.length hw
      simpa [List.length_take,Nat.min_eq_left (by omega : n≤F.length)] using h
    have hz : ∀ i<n, ¬rawBit i F := by
      intro i hi
      have hib : i<(F.take n).length := by simp [List.length_take,Nat.min_eq_left (by omega : n≤F.length),hi]
      have hh : (F.take n)[i]?=some false := by rw [hw]; simp [List.getElem?_replicate,← hnl,hi]
      have hh' : F[i]?=some false := by
        rw [List.getElem?_take] at hh
        simpa [hi] using hh
      simp [rawBit,hh']
    exact ⟨hlen,hm,⟨k,hk,hnl⟩,hz⟩
  · rintro ⟨hlen,hm,⟨k,hk,hn⟩,hz⟩
    have he := marked_zero_word n F hlen hm hz
    refine ⟨hlen,hm,J+1,false,gRules J,code_decodes J hJ,Or.inr ?_⟩
    apply (grammar_exact J hJ _).mpr
    refine ⟨k,hk,?_⟩
    rw [he,List.take_append_of_le_length (by simp)]
    rw [List.take_of_length_le (by simp),hn]

/-- The actual represented grammar code is correct on every represented
marked raw input, at the coordinate semantic language level. -/
theorem actual_code_horizon (a : canonicalCut.Num) (F : canonicalCut.Str)
    (f : Nat → Nat) (g : Nat → List Bool) (hf : ofSeq f=a.val) (hg : ofStrings g=F.val) :
    Eval canonicalCut (fun _=>a) (fun _=>F) P2Raw ↔
      ∀ᶠ i in (U : Filter Nat), recognizes (code (depth i)) (g i) (f i) := by
  rw [P2Raw_cut_horizon a F f g hf hg]
  constructor
  · intro h
    exact h.mono fun i hi => (grammar_recognition _ _ _ (by
      unfold depth; exact Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by omega)))).mpr hi
  · intro h
    exact h.mono fun i hi => (grammar_recognition _ _ _ (by
      unfold depth; exact Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by omega)))).mp hi

#print axioms code_canon
#print axioms code_size_bound
#print axioms poly_add_seq
#print axioms poly_mul_seq
#print axioms literal_grammar_retained
#print axioms marked_zero_word
#print axioms zero_marked_bits
#print axioms grammar_recognition
#print axioms actual_code_horizon
end
end ATG.GrammarCut
