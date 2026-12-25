import GrammarArbitraryCYK

/-! One polynomial-size shared field certificate addressed by actual
substring offset, prefix position and prefix value. -/
namespace ATG.GrammarPackedFields
open ATG.TwoSorted ATG.GrammarRecords ATG.NonstandardStrings ATG.CanonicalStrings
open ATG.MonotoneTV0 ATG.GrammarCYK ATG.GrammarBounded ATG.GrammarField

/-- q=0,w=1,o=2,v=3; C=0,G=1. Each pval row has exactly one bit,
checked by two bounded universal quantifiers and a bounded existential.
Every field pval is required to be at most q. -/
def packedMatrix : Formula :=
  .and (.le (.add (.var 2) (.var 1)) (.length 1))
    (.and (.le (.var 3) (.var 0))
      (.and (.bit (indexTerm (.var 2) .zero .zero) 0)
        (.and (.bit (indexTerm (.var 2) (.var 1) (.var 3)) 0)
          (.and
            (.allLE (.var 1) (.someLE (.var 1) (.allLE (.var 2)
              (V0.iffB (.bit (indexTerm (.var 5) (.var 2) (.var 0)) 0)
                (.eq (.var 0) (.var 1))))))
            (.allLE (.var 1) (.implies (V0.lt (.var 0) (.var 2))
              (.allLE (.var 1) (.allLE (.var 2)
                (.implies (.and (.bit (indexTerm (.var 5) (.var 2) (.var 1)) 0)
                    (.bit (indexTerm (.var 5) (.add (.var 2) .one) (.var 0)) 0))
                  (.or
                    (.and (.bit (.add (.var 5) (.var 2)) 1)
                      (.eq (.var 0) (.add (.add (.var 1) (.var 1)) .one)))
                    (.and (.not (.bit (.add (.var 5) (.var 2)) 1))
                      (.eq (.var 0) (.add (.var 1) (.var 1))))))))))))))

def PackedLocal (q w o v : Nat) (G C : List Bool) : Prop :=
  o+w≤G.length ∧ v≤q ∧ rawBit (idx o 0 0) C ∧ rawBit (idx o w v) C ∧
  (∀ t≤w, ∃ x≤q, ∀ j≤q, rawBit (idx o t j) C ↔ j=x) ∧
  (∀ t<w, ∀ x≤q, ∀ y≤q, rawBit (idx o t x) C → rawBit (idx o (t+1) y) C →
    y=2*x+digit (G[o+t]?.getD false))

def numEnv (q w o v : Nat) : NEnv stdModel :=
  fun j=> if j=0 then q else if j=1 then w else if j=2 then o else v

def strEnv (G C : List Bool) : SEnv stdModel :=
  fun j=>if j=0 then C else G

theorem packedMatrix_standard (q w o v : Nat) (G C : List Bool) :
    Eval stdModel (numEnv q w o v) (strEnv G C) packedMatrix ↔ PackedLocal q w o v G C := by
  simp only [packedMatrix,V0.lt,V0.iffB,Eval,indexTerm]
  simp only [eval_pair]
  simp only [evalTerm,stdModel,push,numEnv,strEnv,if_pos,Nat.one_ne_zero,if_false]
  unfold PackedLocal idx
  constructor
  · rintro ⟨h1,h2,h3,h4,hrow,hs⟩
    refine ⟨h1,h2,h3,h4,?_,?_⟩
    · intro t ht
      obtain ⟨x,hx,h⟩ := hrow t ht
      exact ⟨x,hx,fun j hj=>⟨(h j hj).1,(h j hj).2⟩⟩
    · intro t ht x hx y hy hh1 hh2
      have h := hs t (Nat.le_of_lt ht) (Nat.lt_iff_le_and_ne.mp ht) x hx y hy ⟨hh1,hh2⟩
      rcases h with ⟨hb,he⟩|⟨hb,he⟩
      · have hb' : G[o+t]?.getD false=true := hb
        simp [hb',digit]
        change y=x+x+1 at he
        omega
      · have hb' : G[o+t]?.getD false=false := by
          cases he' : G[o+t]?.getD false <;> simp_all [rawBit]
        simp [hb',digit]
        change y=x+x at he
        omega
  · rintro ⟨h1,h2,h3,h4,hrow,hs⟩
    refine ⟨h1,h2,h3,h4,?_,?_⟩
    · intro t ht
      obtain ⟨x,hx,h⟩ := hrow t ht
      exact ⟨x,hx,fun j hj=>⟨(h j hj).mp,(h j hj).mpr⟩⟩
    · intro t ht ht' x hx y hy h
      have he := hs t (Nat.lt_iff_le_and_ne.mpr ht') x hx y hy h.1 h.2
      cases hb : G[o+t]?.getD false
      · right
        refine ⟨by simp [rawBit,hb],?_⟩
        simp [hb,digit] at he
        change y=x+x
        omega
      · left
        refine ⟨by simp [rawBit,hb],?_⟩
        simp [hb,digit] at he
        change y=x+x+1
        omega

theorem PackedLocal.correct {q w o v : Nat} {G C : List Bool}
    (h : PackedLocal q w o v G C) :
    o+w≤G.length ∧ pval G o w=v ∧ v≤q := by
  obtain ⟨hl,hv,hz,he,hr,hs⟩ := h
  have hp : ∀ t≤w, pval G o t≤q ∧ rawBit (idx o t (pval G o t)) C := by
    intro t
    induction t with
    | zero => intro; simpa [prefix_zero] using (show 0≤q ∧ rawBit (idx o 0 0) C from ⟨by omega,hz⟩)
    | succ t ih =>
      intro ht
      obtain ⟨hx,hbit⟩ := ih (by omega)
      obtain ⟨y,hy,hrow⟩ := hr (t+1) ht
      have hybit := (hrow y hy).mpr rfl
      have heq := hs t (by omega) _ hx _ hy hbit hybit
      rw [← prefix_step G o t (by omega)] at heq
      rw [← heq]
      exact ⟨hy,hybit⟩
  obtain ⟨hf,hbit⟩ := hp w (Nat.le_refl _)
  obtain ⟨y,hy,hrow⟩ := hr w (Nat.le_refl _)
  have h1 := (hrow _ hf).mp hbit
  have h2 := (hrow v hv).mp he
  exact ⟨hl,h1.trans h2.symm,hv⟩


noncomputable def packedTable (q w : Nat) (G : List Bool) : List Bool := by
  classical
  exact trim (List.ofFn fun j : Fin (idx G.length w q+1) =>
    if ∃ o≤G.length, ∃ t≤w, pval G o t≤q ∧ j.val=idx o t (pval G o t)
    then true else false)

theorem packedTable_length (q w : Nat) (G : List Bool) :
    (packedTable q w G).length≤ idx G.length w q+1 := by
  unfold packedTable
  exact (trim_length _).trans (le_of_eq List.length_ofFn)

theorem packedTable_bit (q w o t x : Nat) (G : List Bool)
    (ho : o≤G.length) (ht : t≤w) (hx : x≤q) :
    rawBit (idx o t x) (packedTable q w G) ↔ x=pval G o t := by
  classical
  have hb : idx o t x< idx G.length w q+1 := by
    have he := pair_monotone (pair_monotone ho ht) hx
    unfold idx
    omega
  unfold packedTable
  rw [trim_bit]
  unfold rawBit
  rw [List.getElem?_ofFn]
  simp only [hb,dif_pos,Option.getD_some]
  simp
  constructor
  · rintro ⟨o',ho',t',ht',hv,he⟩
    obtain ⟨hpair,hv'⟩ := pair_injective he
    obtain ⟨rfl,rfl⟩ := pair_injective hpair
    exact hv'
  · intro he
    exact ⟨o,ho,t,ht,by omega,by rw [he]⟩

theorem packedTable_valid {q w o v : Nat} {G : List Bool}
    (hl : o+w≤G.length) (hv : pval G o w=v) (hq : v≤q) :
    PackedLocal q w o v G (packedTable q w G) := by
  have hb := hv ▸ hq
  have hp (t : Nat) (ht : t≤w) := (prefix_monotone G o w t hl ht).trans hb
  have hf (t x : Nat) (ht : t≤w) (hx : x≤q) := packedTable_bit q w o t x G (by omega) ht hx
  refine ⟨hl,hq,?_ ,?_ ,?_ ,?_⟩
  · exact (hf 0 0 (by omega) (by omega)).mpr (prefix_zero _ _).symm
  · exact (hf w v (Nat.le_refl _) hq).mpr hv.symm
  · intro t ht
    exact ⟨pval G o t,hp t ht,fun j hj=>hf t j ht hj⟩
  · intro t ht x hx y hy hx' hy'
    have h1 := (hf t x (by omega) hx).mp hx'
    have h2 := (hf (t+1) y (by omega) hy).mp hy'
    rw [h1,h2,prefix_step G o t (by omega)]

#print axioms packedMatrix_standard
#print axioms PackedLocal.correct
#print axioms packedTable_length
#print axioms packedTable_bit
#print axioms packedTable_valid
end ATG.GrammarPackedFields
