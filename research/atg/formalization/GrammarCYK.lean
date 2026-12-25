import GrammarCut

/-! Actual complete polynomial-size CYK bit arrays and their unique
standard correctness with ordinary finite CNF derivations. -/
namespace ATG.GrammarCYK
open ATG.GrammarRecords ATG.GrammarCut ATG.MonotoneTV0
open ATG.NonstandardArithmetic ATG.NonstandardStrings ATG.CanonicalStrings Filter
noncomputable section

def slice (F : List Bool) (i j : Nat) : List Bool :=
  (F.drop i).take (j-i)

theorem slice_length (F : List Bool) (i j : Nat) (h : j≤F.length) :
    (slice F i j).length=j-i := by
  simp [slice,List.length_take,Nat.min_eq_left (show j-i≤F.length-i by omega)]

theorem slice_split (F : List Bool) (i k j : Nat) (hi : i≤k) (hk : k≤j) :
    slice F i j = slice F i k ++ slice F k j := by
  unfold slice
  rw [show j-i=k-i+(j-k) by omega,List.take_add,List.drop_drop]
  rw [show i+(k-i)=k by omega]

theorem derive_positive {rules : List Rule} {a : Nat} {w : List Bool}
    (h : Derive rules a w) : 0<w.length := by
  induction h with
  | leaf => simp
  | branch hr h1 h2 ih1 ih2 => simp; omega

theorem split_derive {rules : List Rule} {a : Nat} {F : List Bool} {i j : Nat}
    (hi : i<j) (hj : j≤F.length) (h : Derive rules a (slice F i j)) :
    (j=i+1 ∧ ∃ b : Bool, slice F i j=[b] ∧ .terminal a b ∈ rules) ∨
    (∃ b c k, i<k ∧ k<j ∧ .binary a b c ∈ rules ∧
      Derive rules b (slice F i k) ∧ Derive rules c (slice F k j)) := by
  generalize hs : slice F i j = w at h
  cases h with
  | @leaf a b hr =>
    have hlen := congrArg List.length hs
    rw [slice_length _ _ _ hj] at hlen
    exact Or.inl ⟨by simp at hlen; omega, b,rfl,hr⟩
  | @branch a b c u v hr hu hv =>
    have hlen := congrArg List.length hs
    rw [slice_length _ _ _ hj,List.length_append] at hlen
    have hup := derive_positive hu
    have hvp := derive_positive hv
    let k := i+u.length
    have hik : i<k := by dsimp [k]; omega
    have hkj : k<j := by dsimp [k]; omega
    have hsplit := slice_split F i k j (by omega) (by omega)
    have hlen1 := slice_length F i k (by omega)
    have he : (slice F i k).length=u.length := by rw [hlen1]; dsimp [k]; omega
    have happ : slice F i k ++ slice F k j = u++v := hsplit.symm.trans hs
    have he1 : slice F i k=u := by
      have hh := congrArg (List.take u.length) happ
      rw [List.take_append_of_le_length (by omega : u.length≤(slice F i k).length),
          List.take_append_of_le_length (Nat.le_refl _),
          List.take_length] at hh
      rwa [List.take_of_length_le (by omega : (slice F i k).length≤u.length)] at hh
    have he2 : slice F k j=v := by
      rw [he1] at happ
      exact List.append_cancel_left happ
    exact Or.inr ⟨b,c,k,hik,hkj,hr,he1.symm ▸ hu,he2.symm ▸ hv⟩

def idx (a i j : Nat) : Nat := pairN (pairN a i) j

def bitAt (C : List Bool) (a i j : Nat) : Prop := rawBit (idx a i j) C

/-- Complete standard CYK certificate array, with every in-range bit
filled, not a partial accepting trace. The proof below checks the complete
local OR recurrence; this construction is not yet a claimed FP implementation. -/
def table (q n : Nat) (rules : List Rule) (F : List Bool) : List Bool := by
  classical
  exact trim (List.ofFn (fun t : Fin (idx q n n+1) =>
    if ∃ a<q, ∃ i< n, ∃ j≤n, i<j ∧ t.val=idx a i j ∧ Derive rules a (slice F i j)
    then true else false))

theorem table_length (q n : Nat) (rules : List Rule) (F : List Bool) :
    (table q n rules F).length ≤ idx q n n+1 := by
  unfold table
  exact (trim_length _).trans (le_of_eq List.length_ofFn)

theorem table_value (q n : Nat) (rules : List Rule) (F : List Bool) (a i j : Nat)
    (ha : a<q) (hij : i<j) (hj : j≤n) :
    bitAt (table q n rules F) a i j ↔ Derive rules a (slice F i j) := by
  classical
  have hlen : idx a i j < idx q n n+1 := by
    have h := pair_monotone (pair_monotone (Nat.le_of_lt ha) (by omega : i≤n)) hj
    unfold idx
    omega
  unfold bitAt table
  rw [trim_bit]
  unfold rawBit
  rw [List.getElem?_ofFn]
  simp only [hlen,dif_pos,Option.getD_some]
  simp
  constructor
  · rintro ⟨a',ha',i',hi',j',hj',hij',he,hd⟩
    obtain ⟨hpair,rfl⟩ := pair_injective he
    obtain ⟨rfl,rfl⟩ := pair_injective hpair
    exact hd
  · intro h
    exact ⟨a,ha,i,by omega,j,hj,hij,rfl,h⟩

/-- Literal complete-table semantics in ordinary finite arithmetic.
Each nonempty span either has its genuine terminal rule or some genuine
binary rule and proper split of two child bits. Empty membership is a
separate epsilon flag (false in the constructed G_J). -/
def Check (q n : Nat) (rules : List Rule) (F C : List Bool) : Prop :=
  ∀ a<q, ∀ i j, i<j → j≤n →
    (bitAt C a i j ↔
      (j=i+1 ∧ ∃ b : Bool, slice F i j=[b] ∧ .terminal a b ∈ rules) ∨
      (∃ b<q, ∃ c<q, ∃ k, i<k ∧ k<j ∧ .binary a b c ∈ rules ∧
        bitAt C b i k ∧ bitAt C c k j))

theorem table_check (q n : Nat) (rules : List Rule) (F : List Bool)
    (hn : n≤F.length) (hv : ∀ r∈rules, ValidRule q r) :
    Check q n rules F (table q n rules F) := by
  intro a ha i j hij hj
  rw [table_value q n rules F a i j ha hij hj]
  constructor
  · intro hd
    rcases split_derive hij (hj.trans hn) hd with h | ⟨b,c,k,hik,hkj,hr,hb,hc⟩
    · exact Or.inl h
    · have hv' := hv _ hr
      change a<q ∧ b<q ∧ c<q at hv'
      exact Or.inr ⟨b,hv'.2.1,c,hv'.2.2,k,hik,hkj,hr,
        (table_value q n rules F b i k hv'.2.1 hik (by omega)).mpr hb,
        (table_value q n rules F c k j hv'.2.2 hkj hj).mpr hc⟩
  · rintro (⟨he,b,hb,hr⟩ | ⟨b,hb,c,hc,k,hik,hkj,hr,hl,hh⟩)
    · exact hb.symm ▸ Derive.leaf hr
    · rw [slice_split F i k j (by omega) (by omega)]
      exact Derive.branch hr
        ((table_value q n rules F b i k hb hik (by omega)).mp hl)
        ((table_value q n rules F c k j hc hkj hj).mp hh)

/-- The actual quotient contains the entire CYK array for every
represented input length. The certificate can have false/negative entries,
and is not limited to accepted words. -/
theorem complete_table_retained (a : M) (ha : Poly a) (f : Nat → Nat) (g : Nat → List Bool)
    (hf : ofSeq f=a) :
    Poly (Len (ofStrings fun i => table (ATG.PowerGrammarHorizon.depth i+1)
      (f i) (gRules (ATG.PowerGrammarHorizon.depth i)) (g i))) := by
  have hf' : Poly (ofSeq f) := hf.symm ▸ ha
  have hj : Poly (ofSeq ATG.PowerGrammarHorizon.depth) := ⟨2,leM_refl _⟩
  have hq := poly_add_seq _ (fun _=>1) hj (std_poly 1)
  have hidx := ATG.PowerGrammarHorizon.poly_pair_seq _
    f (ATG.PowerGrammarHorizon.poly_pair_seq _ f hq hf') hf'
  have hbound := poly_add_seq _ (fun _=>1) hidx (std_poly 1)
  apply poly_initial hbound
  exact (leM_seq _ _).mpr (Filter.Eventually.of_forall fun i => table_length _ _ _ _)

/-- The complete quotient certificate at these actual input representatives
has all local standard recurrence checks on a large set of indices; it also
has genuine membership root correctness. This is still a coordinate
semantic statement, not a translation of Check to old-language FOL. -/
theorem coordinate_complete_check (f : Nat → Nat) (g : Nat → List Bool)
    (h : ∀ᶠ i in (U : Filter Nat), f i≤(g i).length) :
    ∀ᶠ i in (U : Filter Nat),
      Check (ATG.PowerGrammarHorizon.depth i+1) (f i)
        (gRules (ATG.PowerGrammarHorizon.depth i)) (g i)
        (table (ATG.PowerGrammarHorizon.depth i+1) (f i)
          (gRules (ATG.PowerGrammarHorizon.depth i)) (g i)) :=
  h.mono fun i hi => table_check _ _ _ _ hi
    (fun r hr => gRules_valid _ r hr (by
      unfold ATG.PowerGrammarHorizon.depth
      exact Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by omega))))

theorem coordinate_root_correct (J n : Nat) (F : List Bool) (hJ : 1≤J)
    (hlen : F.length=n+1) (hm : rawBit n F) :
    recognizes (code J) F n ↔
      0<n ∧ bitAt (table (J+1) n (gRules J) F) 0 0 n := by
  constructor
  · rintro ⟨_,_,q,e,rules,hd,hm'⟩
    rw [code_decodes J hJ] at hd
    simp only [Option.some.injEq,Prod.mk.injEq] at hd
    obtain ⟨rfl,rfl,rfl⟩ := hd
    simp at hm'
    have hn := derive_positive hm'
    have hn' : 0<n := by
      simpa [List.length_take,Nat.min_eq_left (by omega : n≤F.length)] using hn
    exact ⟨hn',(table_value _ _ _ _ 0 0 n (by omega) hn' (Nat.le_refl _)).mpr hm'⟩
  · rintro ⟨hn,hbit⟩
    exact ⟨hlen,hm,J+1,false,gRules J,code_decodes J hJ,
      Or.inr ((table_value _ _ _ _ 0 0 n (by omega) hn (Nat.le_refl _)).mp hbit)⟩

theorem cut_P2_complete_root (a : canonicalCut.Num) (F : canonicalCut.Str)
    (f : Nat → Nat) (g : Nat → List Bool)
    (hf : ofSeq f=a.val) (hg : ofStrings g=F.val)
    (hvalid : ∀ᶠ i in (U : Filter Nat), (g i).length=f i+1 ∧ rawBit (f i) (g i)) :
    ATG.TwoSorted.Eval canonicalCut (fun _=>a) (fun _=>F) ATG.PowerGrammarHorizon.P2Raw ↔
      ∀ᶠ i in (U : Filter Nat), 0<f i ∧
        bitAt (table (ATG.PowerGrammarHorizon.depth i+1) (f i)
          (gRules (ATG.PowerGrammarHorizon.depth i)) (g i)) 0 0 (f i) := by
  rw [actual_code_horizon a F f g hf hg]
  constructor
  · intro h
    exact (h.and hvalid).mono fun i hi =>
      (coordinate_root_correct _ _ _ (by
        unfold ATG.PowerGrammarHorizon.depth
        exact Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by omega))) hi.2.1 hi.2.2).mp hi.1
  · intro h
    exact (h.and hvalid).mono fun i hi =>
      (coordinate_root_correct _ _ _ (by
        unfold ATG.PowerGrammarHorizon.depth
        exact Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by omega))) hi.2.1 hi.2.2).mpr hi.1

#print axioms coordinate_root_correct
#print axioms cut_P2_complete_root
#print axioms complete_table_retained
#print axioms coordinate_complete_check
#print axioms slice_length
#print axioms slice_split
#print axioms derive_positive
#print axioms split_derive
#print axioms table_length
#print axioms table_value
#print axioms table_check
end
end ATG.GrammarCYK
