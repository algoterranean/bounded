import GrammarCYK

/-! Literal bounded CYK check for the exact indexed doubling grammar.
The grammar's rule membership is expressed arithmetically, not via decoding
the separate binary record string. -/
namespace ATG.GrammarBounded
open ATG.TwoSorted ATG.GrammarRecords ATG.GrammarCYK ATG.MonotoneTV0
open ATG.NonstandardStrings ATG.CanonicalStrings

def indexTerm (a i j : NTerm) : NTerm := pairT (pairT a i) j

/-- Number slots J=0,n=1; string slots C=0,F=1. -/
def matrix : Formula :=
  .allLE (.var 0) (.allLE (.var 2) (.allLE (.var 3)
    (.implies (V0.lt (.var 1) (.var 0))
      (V0.iffB (.bit (indexTerm (.var 2) (.var 1) (.var 0)) 0)
        (.or
          (.and (.eq (.var 0) (.add (.var 1) .one))
            (.and (.or (.eq (.var 2) .zero) (.eq (.var 2) .one))
              (.not (.bit (.var 1) 1))))
          (.someLE (.var 3) (.someLE (.var 5)
            (.and (V0.lt .zero (.var 1))
              (.and (.or (.eq (.var 4) .zero)
                    (.eq (.var 4) (.add (.var 1) .one)))
                (.and (V0.lt (.var 3) (.var 0))
                  (.and (V0.lt (.var 0) (.var 2))
                    (.and (.bit (indexTerm (.var 1) (.var 3) (.var 0)) 0)
                          (.bit (indexTerm (.var 1) (.var 0) (.var 2)) 0)))))))))))))

/-- For a length-one span within F, the ordinary terminal word is [false]
exactly when the data bit is absent. -/
theorem singleton_false_iff (F : List Bool) (i : Nat) (h : i<F.length) :
    slice F i (i+1)=[false] ↔ ¬rawBit i F := by
  have hl : (slice F i (i+1)).length=1 := by rw [slice_length _ _ _ (by omega)]; omega
  have he : slice F i (i+1)=[F[i]] := by
    obtain ⟨x,hx⟩ := List.length_eq_one_iff.mp hl
    have hh := congrArg (fun l : List Bool => l[0]?) hx
    simp [slice,List.getElem?_take,List.getElem?_drop,h] at hh
    simpa [hh] using hx
  rw [he]
  simp [rawBit,List.getElem?_eq_getElem h]

theorem matrix_standard (J n : Nat) (F C : List Bool) (hn : n≤F.length) :
    Eval stdModel (fun i => if i=0 then J else n)
      (fun i => if i=0 then C else F) matrix ↔ Check (J+1) n (gRules J) F C := by
  simp only [matrix,V0.lt,V0.iffB,Eval,indexTerm]
  simp only [eval_pair]
  simp only [evalTerm,stdModel,push,if_pos,if_neg, Nat.zero_ne_one, Nat.one_ne_zero]
  unfold Check bitAt idx
  simp only [terminal_rule,binary_rule]
  change (∀ a≤J, ∀ i≤n, ∀ j≤n, (i≤j ∧ i≠j) →
      (rawBit (pairN (pairN a i) j) C →
        (j=i+1 ∧ (a=0 ∨ a=1) ∧ ¬rawBit i F) ∨
          (∃ b≤J, ∃ k≤n, (0≤b ∧ 0≠b) ∧ (a=0 ∨ a=b+1) ∧
            (i≤k ∧ i≠k) ∧ (k≤j ∧ k≠j) ∧
            rawBit (pairN (pairN b i) k) C ∧ rawBit (pairN (pairN b k) j) C)) ∧
      (((j=i+1 ∧ (a=0 ∨ a=1) ∧ ¬rawBit i F) ∨
          (∃ b≤J, ∃ k≤n, (0≤b ∧ 0≠b) ∧ (a=0 ∨ a=b+1) ∧
            (i≤k ∧ i≠k) ∧ (k≤j ∧ k≠j) ∧
            rawBit (pairN (pairN b i) k) C ∧ rawBit (pairN (pairN b k) j) C)) →
        rawBit (pairN (pairN a i) j) C)) ↔ _
  constructor
  · intro h a ha i j hij hj
    have h' := h a (by omega) i (by omega) j hj (Nat.lt_iff_le_and_ne.mp hij)
    constructor
    · intro hb
      rcases h'.1 hb with ⟨he, ht, hf⟩ | ⟨b,hb',k,hk,hpos,ht,hik,hkj,hl,hr⟩
      · exact Or.inl ⟨he,false,he.symm ▸ (singleton_false_iff F i (by omega)).mpr hf,ht,rfl⟩
      · exact Or.inr ⟨b,by omega,b,by omega,k,
          Nat.lt_iff_le_and_ne.mpr hik,Nat.lt_iff_le_and_ne.mpr hkj,
          ⟨rfl,Nat.lt_iff_le_and_ne.mpr hpos,hb',ht.imp id (fun e=>⟨e,by omega⟩)⟩,hl,hr⟩
    · intro hb
      apply h'.2
      rcases hb with ⟨he,b,hf,ht,rfl⟩ | ⟨b,hb,c,hc,k,hik,hkj,⟨rfl,hpos,hb',ht⟩,hl,hr⟩
      · exact Or.inl ⟨he,ht,(singleton_false_iff F i (by omega)).mp (he ▸ hf)⟩
      · exact Or.inr ⟨b,hb',k,by omega,Nat.lt_iff_le_and_ne.mp hpos,
          ht.imp id And.left,Nat.lt_iff_le_and_ne.mp hik,Nat.lt_iff_le_and_ne.mp hkj,hl,hr⟩
  · intro h a ha i hi j hj hij
    have hh := h a (by omega) i j (Nat.lt_iff_le_and_ne.mpr hij) hj
    constructor
    · intro hb
      rcases hh.mp hb with ⟨he,b,hf,ht,rfl⟩ | ⟨b,hb,c,hc,k,hik,hkj,⟨rfl,hpos,hb',ht⟩,hl,hr⟩
      · exact Or.inl ⟨he,ht,(singleton_false_iff F i (by omega)).mp (he ▸ hf)⟩
      · exact Or.inr ⟨b,hb',k,by omega,Nat.lt_iff_le_and_ne.mp hpos,
          ht.imp id And.left,Nat.lt_iff_le_and_ne.mp hik,Nat.lt_iff_le_and_ne.mp hkj,hl,hr⟩
    · intro hb
      apply hh.mpr
      rcases hb with ⟨he,ht,hf⟩ | ⟨b,hb',k,hk,hpos,ht,hik,hkj,hl,hr⟩
      · exact Or.inl ⟨he,false,he.symm ▸ (singleton_false_iff F i (by omega)).mpr hf,ht,rfl⟩
      · exact Or.inr ⟨b,by omega,b,by omega,k,
          Nat.lt_iff_le_and_ne.mpr hik,Nat.lt_iff_le_and_ne.mpr hkj,
          ⟨rfl,Nat.lt_iff_le_and_ne.mpr hpos,hb',ht.imp id (fun e=>⟨e,by omega⟩)⟩,hl,hr⟩

/-- No arbitrary supplied CYK table can manufacture a root: proper span
length gives a genuine well-founded induction in standard arithmetic. -/
theorem Check.unique {q n : Nat} {rules : List Rule} {F C D : List Bool}
    (hC : Check q n rules F C) (hD : Check q n rules F D)
    (a i j : Nat) (ha : a<q) (hij : i<j) (hj : j≤n) :
    bitAt C a i j ↔ bitAt D a i j := by
  let P (l : Nat) := ∀ a i j, a<q → i<j → j≤n → j-i=l →
    (bitAt C a i j ↔ bitAt D a i j)
  have hP (l : Nat) : P l := by
    induction l using Nat.strong_induction_on with
    | h l ih =>
      intro a i j ha hij hj hlen
      rw [hC a ha i j hij hj,hD a ha i j hij hj]
      constructor
      · rintro (hl | ⟨b,hb,c,hc,k,hik,hkj,hr,hleft,hright⟩)
        · exact Or.inl hl
        · exact Or.inr ⟨b,hb,c,hc,k,hik,hkj,hr,
            (ih (k-i) (by omega) b i k hb hik (by omega) rfl).mp hleft,
            (ih (j-k) (by omega) c k j hc hkj hj rfl).mp hright⟩
      · rintro (hl | ⟨b,hb,c,hc,k,hik,hkj,hr,hleft,hright⟩)
        · exact Or.inl hl
        · exact Or.inr ⟨b,hb,c,hc,k,hik,hkj,hr,
            (ih (k-i) (by omega) b i k hb hik (by omega) rfl).mpr hleft,
            (ih (j-k) (by omega) c k j hc hkj hj rfl).mpr hright⟩
  exact hP (j-i) a i j ha hij hj rfl

theorem supplied_root (J n : Nat) (F C : List Bool) (hJ : 1≤J)
    (hn : 0<n) (hF : n≤F.length)
    (hC : Eval stdModel (fun i => if i=0 then J else n)
      (fun i => if i=0 then C else F) matrix) :
    bitAt C 0 0 n ↔ Derive (gRules J) 0 (F.take n) := by
  have h := (matrix_standard J n F C hF).mp hC
  have ht := ATG.GrammarCYK.table_check (J+1) n (gRules J) F hF
    (fun r hr=>gRules_valid J r hr hJ)
  rw [Check.unique h ht 0 0 n (by omega) hn (Nat.le_refl _)]
  simpa [slice] using ATG.GrammarCYK.table_value (J+1) n (gRules J) F 0 0 n (by omega) hn (Nat.le_refl _)

open ATG.NonstandardArithmetic ATG.GrammarCut ATG.PowerGrammarHorizon Filter
noncomputable section

def depthCut : canonicalCut.Num := ⟨ofSeq depth,⟨2,leM_refl _⟩⟩

def numEnv (a : canonicalCut.Num) : NEnv canonicalCut :=
  fun i => if i=0 then depthCut else a

def strEnv (C F : canonicalCut.Str) : SEnv canonicalCut :=
  fun i => if i=0 then C else F

theorem formula_cut_coordinates (p : Formula) (a : canonicalCut.Num) (C F : canonicalCut.Str)
    (f : Nat → Nat) (c g : Nat → List Bool)
    (hf : ofSeq f=a.val) (hc : ofStrings c=C.val) (hg : ofStrings g=F.val) :
    Eval canonicalCut (numEnv a) (strEnv C F) p ↔
      ∀ᶠ i in (U : Filter Nat),
        Eval stdModel (fun j => if j=0 then depth i else f i)
          (fun j => if j=0 then c i else g i) p := by
  rw [canonical_absoluteness p]
  have he : canonicalInclusion.nImage (numEnv a) =
      Nrep (fun j => if j=0 then depth else f) := by
    funext j
    by_cases hj : j=0 <;> simp [numEnv,depthCut,canonicalInclusion,InitialEmbedding.nImage,Nrep,hj,hf]
  have hs : canonicalInclusion.sImage (strEnv C F) =
      Srep (fun j => if j=0 then c else g) := by
    funext j
    by_cases hj : j=0 <;> simp [strEnv,canonicalInclusion,InitialEmbedding.sImage,Srep,hj,hc,hg]
  rw [he,hs,bounded_los]
  have hp (i : Nat) : Eval stdModel (natAt (fun j => if j=0 then depth else f) i)
      (strAt (fun j => if j=0 then c else g) i) p ↔
      Eval stdModel (fun j => if j=0 then depth i else f i)
        (fun j => if j=0 then c i else g i) p := by
    have hn : natAt (fun j => if j=0 then depth else f) i =
        (fun j => if j=0 then depth i else f i) := by
      funext j; by_cases hj : j=0 <;> simp [natAt,hj]
    have hs' : strAt (fun j => if j=0 then c else g) i =
        (fun j => if j=0 then c i else g i) := by
      funext j; by_cases hj : j=0 <;> simp [strAt,hj]
    rw [hn,hs']
  exact ⟨fun h => h.mono fun i hi => (hp i).mp hi,
    fun h => h.mono fun i hi => (hp i).mpr hi⟩

theorem matrix_cut_exists (a : canonicalCut.Num) (F : canonicalCut.Str)
    (f : Nat → Nat) (g : Nat → List Bool) (hf : ofSeq f=a.val)
    (hg : ofStrings g=F.val)
    (hn : ∀ᶠ i in (U : Filter Nat), f i≤(g i).length) :
    ∃ C : canonicalCut.Str, Eval canonicalCut (numEnv a) (strEnv C F) matrix := by
  let c : Nat → List Bool := fun i =>
    ATG.GrammarCYK.table (depth i+1) (f i) (gRules (depth i)) (g i)
  have hcanon : ∀ i, Canon (c i) := by intro i; exact trim_canon _
  let C : canonicalCut.Str := ⟨ofStrings c,(canonS_rep _).mpr (Filter.Eventually.of_forall hcanon),
    complete_table_retained a.val a.property f g hf⟩
  refine ⟨C,(formula_cut_coordinates matrix a C F f c g hf rfl hg).mpr ?_⟩
  exact ((coordinate_complete_check f g hn).and hn).mono fun i h =>
    (matrix_standard (depth i) (f i) (g i) (c i) h.2).mpr h.1

def accept : Formula :=
  .and matrix (.and (V0.lt .zero (.var 1)) (.bit (indexTerm .zero .zero (.var 1)) 0))

theorem accept_standard (J n : Nat) (F C : List Bool) (hJ : 1≤J)
    (hF : F.length=n+1) (hmark : rawBit n F) :
    Eval stdModel (fun i => if i=0 then J else n)
      (fun i => if i=0 then C else F) accept ↔
    (Eval stdModel (fun i => if i=0 then J else n)
      (fun i => if i=0 then C else F) matrix ∧ recognizes (code J) F n) := by
  simp only [accept,V0.lt,Eval,indexTerm]
  simp only [eval_pair]
  simp only [evalTerm,stdModel,if_neg,if_pos,Nat.one_ne_zero]
  change (_ ∧ (0≤n ∧ 0≠n) ∧ bitAt C 0 0 n) ↔ _
  constructor
  · rintro ⟨hm,hpos,hbit⟩
    have hn : 0<n := Nat.lt_iff_le_and_ne.mpr hpos
    have hd := (supplied_root J n F C hJ hn (by omega) hm).mp hbit
    exact ⟨hm,hF,hmark,J+1,false,gRules J,code_decodes J hJ,Or.inr hd⟩
  · rintro ⟨hm,hr⟩
    have hh := (coordinate_root_correct J n F hJ hF hmark).mp hr
    have hd := (ATG.GrammarCYK.table_value (J+1) n (gRules J) F 0 0 n
      (by omega) hh.1 (Nat.le_refl _)).mp hh.2
    exact ⟨hm,Nat.lt_iff_le_and_ne.mp hh.1,
      (supplied_root J n F C hJ hh.1 (by omega) hm).mpr hd⟩

theorem cut_accept_iff (a : canonicalCut.Num) (F : canonicalCut.Str)
    (f : Nat → Nat) (g : Nat → List Bool)
    (hf : ofSeq f=a.val) (hg : ofStrings g=F.val)
    (hn : ∀ᶠ i in (U : Filter Nat), (g i).length=f i+1 ∧ rawBit (f i) (g i)) :
    (∃ C : canonicalCut.Str, Eval canonicalCut (numEnv a) (strEnv C F) accept) ↔
      Eval canonicalCut (fun _=>a) (fun _=>F) P2Raw := by
  rw [actual_code_horizon a F f g hf hg]
  constructor
  · rintro ⟨C,hC⟩
    obtain ⟨c,hc⟩ := Quotient.exists_rep C.val
    change ofStrings c=C.val at hc
    have he := (formula_cut_coordinates accept a C F f c g hf hc hg).mp hC
    exact (he.and hn).mono fun i h => ((accept_standard _ _ _ _
      (by unfold depth; exact Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by omega))) h.2.1 h.2.2).mp h.1).2
  · intro hp
    let c : Nat → List Bool := fun i =>
      ATG.GrammarCYK.table (depth i+1) (f i) (gRules (depth i)) (g i)
    have hcanon : ∀ i, Canon (c i) := by intro i; exact trim_canon _
    let C : canonicalCut.Str := ⟨ofStrings c,(canonS_rep _).mpr (Filter.Eventually.of_forall hcanon),
      complete_table_retained a.val a.property f g hf⟩
    refine ⟨C,(formula_cut_coordinates accept a C F f c g hf rfl hg).mpr ?_⟩
    have htable := coordinate_complete_check f g (hn.mono fun i h=>by omega)
    exact ((hp.and hn).and htable).mono fun i h =>
      (accept_standard _ _ _ _ (by unfold depth; exact Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by omega))) h.1.2.1 h.1.2.2).mpr
        ⟨(matrix_standard _ _ _ _ (by omega)).mpr h.2,h.1.1⟩

def marked : Formula :=
  .and (.eq (.length 1) (.add (.var 1) .one)) (.bit (.var 1) 1)

def acceptsMarked : Formula := .and marked accept

/-- Entire old-language acceptance body with the marked-input checks, in
the actual polynomial cut. No coordinate hypothesis remains. -/
theorem cut_literal_P2 (a : canonicalCut.Num) (F : canonicalCut.Str) :
    (∃ C : canonicalCut.Str, Eval canonicalCut (numEnv a) (strEnv C F) acceptsMarked) ↔
      Eval canonicalCut (fun _=>a) (fun _=>F) P2Raw := by
  obtain ⟨f,hf⟩ := exists_seq a.val
  obtain ⟨g,hg⟩ := Quotient.exists_rep F.val
  change ofStrings g=F.val at hg
  have markEquiv (C : canonicalCut.Str) :
      Eval canonicalCut (numEnv a) (strEnv C F) marked ↔
        ∀ᶠ i in (U : Filter Nat), (g i).length=f i+1 ∧ rawBit (f i) (g i) := by
    obtain ⟨c,hc⟩ := Quotient.exists_rep C.val
    change ofStrings c=C.val at hc
    rw [formula_cut_coordinates marked a C F f c g hf hc hg]
    rfl
  constructor
  · rintro ⟨C,hC⟩
    change Eval canonicalCut (numEnv a) (strEnv C F) marked ∧
      Eval canonicalCut (numEnv a) (strEnv C F) accept at hC
    exact (cut_accept_iff a F f g hf hg ((markEquiv C).mp hC.1)).mp ⟨C,hC.2⟩
  · intro hp
    have hv := (actual_code_horizon a F f g hf hg).mp hp
    have hm : ∀ᶠ i in (U : Filter Nat), (g i).length=f i+1 ∧ rawBit (f i) (g i) := hv.mono fun i h=>⟨h.1,h.2.1⟩
    obtain ⟨C,hC⟩ := (cut_accept_iff a F f g hf hg hm).mpr hp
    exact ⟨C,(markEquiv C).mpr hm,hC⟩

#print axioms cut_literal_P2
#print axioms accept_standard
#print axioms cut_accept_iff
#print axioms formula_cut_coordinates
#print axioms matrix_cut_exists
end
#print axioms Check.unique
#print axioms supplied_root
#print axioms singleton_false_iff
#print axioms matrix_standard
end ATG.GrammarBounded
