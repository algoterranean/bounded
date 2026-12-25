import GrammarListCheck

/-! Literal CYK recurrence for arbitrary ordinary CNF rule relation arrays.
The parser bridge supplies arrays for the decoded literal record list;
the dense array is an auxiliary representation, not a replacement for
the manuscript's binary grammar code. -/
namespace ATG.GrammarArbitraryCYK
open ATG.TwoSorted ATG.GrammarRecords ATG.GrammarCYK ATG.GrammarLowerStandard
open ATG.MonotoneTV0 ATG.NonstandardStrings ATG.CanonicalStrings

def terminalBit (T : List Bool) (a : Nat) (b : Bool) : Prop :=
  rawBit (pairN a (if b then 1 else 0)) T

def binaryBit (B : List Bool) (a b c : Nat) : Prop := rawBit (idx a b c) B

def RuleRelation (q : Nat) (rs : List Rule) (T B : List Bool) : Prop :=
  (∀ a<q, ∀ b, terminalBit T a b ↔ Rule.terminal a b∈rs) ∧
  (∀ a<q, ∀ b<q, ∀ c<q, binaryBit B a b c ↔ Rule.binary a b c∈rs)

/-- Free q=0,n=1; strings C=0,F=1,T=2,B=3. Exact terminal/binary
rule membership, proper child split, complete positive and negative bits. -/
def cykMatrix : Formula :=
  .allLE (.var 0) (.implies (V0.lt (.var 0) (.var 1))
    (.allLE (.var 2) (.allLE (.var 3) (.implies (V0.lt (.var 1) (.var 0))
      (V0.iffB (.bit (ATG.GrammarBounded.indexTerm (.var 2) (.var 1) (.var 0)) 0)
        (.or
          (.and (.eq (.var 0) (.add (.var 1) .one))
            (.or (.and (.bit (.var 1) 1) (.bit (pairT (.var 2) .one) 2))
              (.and (.not (.bit (.var 1) 1)) (.bit (pairT (.var 2) .zero) 2))))
          (.someLE (.var 3) (.and (V0.lt (.var 0) (.var 4))
            (.someLE (.var 4) (.and (V0.lt (.var 0) (.var 5))
              (.someLE (.var 6)
                (.and (V0.lt (.var 4) (.var 0))
                  (.and (V0.lt (.var 0) (.var 3))
                    (.and (.bit (ATG.GrammarBounded.indexTerm (.var 5) (.var 2) (.var 1)) 3)
                      (.and (.bit (ATG.GrammarBounded.indexTerm (.var 2) (.var 4) (.var 0)) 0)
                        (.bit (ATG.GrammarBounded.indexTerm (.var 1) (.var 0) (.var 3)) 0))))))))))))))))

def numEnv (q n : Nat) : NEnv stdModel := fun j=>if j=0 then q else n
def strEnv (C F T B : List Bool) : SEnv stdModel :=
  fun j=>if j=0 then C else if j=1 then F else if j=2 then T else B

theorem terminal_span_iff (F T : List Bool) (a i : Nat) (hi : i<F.length) :
    (rawBit i F ∧ rawBit (pairN a 1) T) ∨
      (¬rawBit i F ∧ rawBit (pairN a 0) T) ↔
    ∃ b : Bool, slice F i (i+1)=[b] ∧ terminalBit T a b := by
  have hlen : (slice F i (i+1)).length=1 := by rw [slice_length _ _ _ (by omega)]; omega
  obtain ⟨b,hb⟩ := List.length_eq_one_iff.mp hlen
  have he := congrArg (fun l : List Bool => l[0]?) hb
  simp [slice,hi] at he
  rw [hb]
  cases b <;> simp_all [terminalBit,rawBit,List.getElem?_eq_getElem hi]

theorem cykMatrix_standard (q n : Nat) (rs : List Rule) (C F T B : List Bool)
    (hn : n≤F.length) (hR : RuleRelation q rs T B) :
    Eval stdModel (numEnv q n) (strEnv C F T B) cykMatrix ↔ Check q n rs F C := by
  simp only [cykMatrix,V0.lt,V0.iffB,Eval,ATG.GrammarBounded.indexTerm]
  simp only [eval_pair]
  simp only [evalTerm,stdModel,push,numEnv,strEnv,if_pos,Nat.one_ne_zero,if_false]
  unfold Check bitAt idx
  change (∀ a≤q, (a≤q ∧ a≠q) → ∀ i≤n, ∀ j≤n, (i≤j ∧ i≠j) →
      (rawBit (pairN (pairN a i) j) C →
        (j=i+1 ∧ ((rawBit i F ∧ rawBit (pairN a 1) T) ∨
          (¬rawBit i F ∧ rawBit (pairN a 0) T))) ∨
        (∃ b≤q, (b≤q ∧ b≠q) ∧ ∃ c≤q, (c≤q ∧ c≠q) ∧ ∃ k≤n,
          (i≤k ∧ i≠k) ∧ (k≤j ∧ k≠j) ∧ rawBit (pairN (pairN a b) c) B ∧
          rawBit (pairN (pairN b i) k) C ∧ rawBit (pairN (pairN c k) j) C)) ∧
      (((j=i+1 ∧ ((rawBit i F ∧ rawBit (pairN a 1) T) ∨
          (¬rawBit i F ∧ rawBit (pairN a 0) T))) ∨
        (∃ b≤q, (b≤q ∧ b≠q) ∧ ∃ c≤q, (c≤q ∧ c≠q) ∧ ∃ k≤n,
          (i≤k ∧ i≠k) ∧ (k≤j ∧ k≠j) ∧ rawBit (pairN (pairN a b) c) B ∧
          rawBit (pairN (pairN b i) k) C ∧ rawBit (pairN (pairN c k) j) C)) →
        rawBit (pairN (pairN a i) j) C)) ↔ _
  have hlocal (a i j : Nat) (ha : a<q) (hi : i<j) (hj : j≤n) :
    ((j=i+1 ∧ ((rawBit i F ∧ rawBit (pairN a 1) T) ∨
          (¬rawBit i F ∧ rawBit (pairN a 0) T))) ∨
        (∃ b≤q, (b≤q ∧ b≠q) ∧ ∃ c≤q, (c≤q ∧ c≠q) ∧ ∃ k≤n,
          (i≤k ∧ i≠k) ∧ (k≤j ∧ k≠j) ∧ rawBit (pairN (pairN a b) c) B ∧
          rawBit (pairN (pairN b i) k) C ∧ rawBit (pairN (pairN c k) j) C)) ↔
      ((j=i+1 ∧ ∃ b : Bool, slice F i j=[b] ∧ Rule.terminal a b∈rs) ∨
        (∃ b<q, ∃ c<q, ∃ k, i<k ∧ k<j ∧ Rule.binary a b c∈rs ∧
          rawBit (pairN (pairN b i) k) C ∧ rawBit (pairN (pairN c k) j) C)) := by
      constructor
      · rintro (⟨he,hbit⟩|⟨b,hb,hb',c,hc,hc',k,hk,hik,hkj,hr,hl,hh⟩)
        · obtain ⟨b,hb,hr⟩ := (terminal_span_iff F T a i (by omega)).mp hbit
          exact Or.inl ⟨he,b,he.symm ▸ hb,(hR.1 a ha b).mp hr⟩
        · have hb'' := Nat.lt_iff_le_and_ne.mpr hb'
          have hc'' := Nat.lt_iff_le_and_ne.mpr hc'
          exact Or.inr ⟨b,hb'',c,hc'',k,Nat.lt_iff_le_and_ne.mpr hik,
            Nat.lt_iff_le_and_ne.mpr hkj,(hR.2 a ha b hb'' c hc'').mp hr,hl,hh⟩
      · rintro (⟨he,b,hb,hr⟩|⟨b,hb,c,hc,k,hik,hkj,hr,hl,hh⟩)
        · exact Or.inl ⟨he,(terminal_span_iff F T a i (by omega)).mpr
            ⟨b,he ▸ hb,(hR.1 a ha b).mpr hr⟩⟩
        · exact Or.inr ⟨b,Nat.le_of_lt hb,Nat.lt_iff_le_and_ne.mp hb,c,Nat.le_of_lt hc,
            Nat.lt_iff_le_and_ne.mp hc,k,by omega,Nat.lt_iff_le_and_ne.mp hik,
            Nat.lt_iff_le_and_ne.mp hkj,(hR.2 a ha b hb c hc).mpr hr,hl,hh⟩
  constructor
  · intro h a ha i j hi hj
    have he := h a (Nat.le_of_lt ha) (Nat.lt_iff_le_and_ne.mp ha) i (by omega) j hj
      (Nat.lt_iff_le_and_ne.mp hi)
    exact (Iff.intro he.1 he.2).trans (hlocal a i j ha hi hj)
  · intro h a ha ha' i hi j hj hij
    have ha'' := Nat.lt_iff_le_and_ne.mpr ha'
    have hij' := Nat.lt_iff_le_and_ne.mpr hij
    have he := (h a ha'' i j hij' hj).trans (hlocal a i j ha'' hij' hj).symm
    exact ⟨he.mp,he.mpr⟩

#print axioms terminal_span_iff
#print axioms cykMatrix_standard
end ATG.GrammarArbitraryCYK
