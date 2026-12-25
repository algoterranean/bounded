import GrammarProjection

namespace ATG.GrammarRuleProjection
open ATG.TwoSorted ATG.GrammarRecords ATG.NonstandardStrings ATG.CanonicalStrings
open ATG.MonotoneTV0 ATG.GrammarCYK ATG.GrammarWholeFormula ATG.GrammarBounded
open ATG.GrammarPackedFields ATG.GrammarProjection ATG.GrammarArbitraryCYK

def ProjectionLocal (q w m : Nat) (D G T B : List Bool) : Prop :=
  (∀ a<q, ∀ t : Bool, terminalBit T a t ↔ ∃ r<m,RuleAt q w r D G (.terminal a t)) ∧
  (∀ a<q, ∀ b<q, ∀ c<q, binaryBit B a b c ↔ ∃ r<m,RuleAt q w r D G (.binary a b c))

/-- q,w,m free number slots 0,1,2; D,G,T,B strings 0,1,2,3. -/
def terminalProjection (t : Bool) : Formula :=
  .allLE (.var 0) (.implies (V0.lt (.var 0) (.var 1))
    (V0.iffB (.bit (pairT (.var 0) (if t then .one else .zero)) 2)
      (.someLE (.var 3) (.and (V0.lt (.var 0) (.var 4))
        (.and (.not (.bit (startT (.var 2) (.var 3) (.var 0)) 1))
          (.and (.bit (indexTerm (offsetT (.var 2) (.var 3) (.var 0) .zero) (.var 3) (.var 1)) 0)
            (if t then .bit (endT (.var 2) (.var 3) (.var 0)) 1
              else .not (.bit (endT (.var 2) (.var 3) (.var 0)) 1))))))))

def binaryProjection : Formula :=
  .allLE (.var 0) (.implies (V0.lt (.var 0) (.var 1))
    (.allLE (.var 1) (.implies (V0.lt (.var 0) (.var 2))
      (.allLE (.var 2) (.implies (V0.lt (.var 0) (.var 3))
        (V0.iffB (.bit (indexTerm (.var 2) (.var 1) (.var 0)) 3)
          (.someLE (.var 5) (.and (V0.lt (.var 0) (.var 6))
            (.and (.bit (startT (.var 4) (.var 5) (.var 0)) 1)
              (.and (.bit (indexTerm (offsetT (.var 4) (.var 5) (.var 0) .zero) (.var 5) (.var 3)) 0)
                (.and (.bit (indexTerm (offsetT (.var 4) (.var 5) (.var 0) .one) (.var 5) (.var 2)) 0)
                  (.bit (indexTerm (offsetT (.var 4) (.var 5) (.var 0) two) (.var 5) (.var 1)) 0))))))))))))

def projectionMatrix : Formula := .and (terminalProjection false)
  (.and (terminalProjection true) binaryProjection)

def numEnv (q w m : Nat) : NEnv stdModel :=
  fun i=>if i=0 then q else if i=1 then w else m

def strEnv (D G T B : List Bool) : SEnv stdModel :=
  fun i=>if i=0 then D else if i=1 then G else if i=2 then T else B

theorem terminalProjection_standard (q w m : Nat) (D G T B : List Bool) (t : Bool) :
    Eval stdModel (numEnv q w m) (strEnv D G T B) (terminalProjection t) ↔
      ∀ a<q, terminalBit T a t ↔ ∃ r<m,RuleAt q w r D G (.terminal a t) := by
  cases t <;>
    simp only [terminalProjection,V0.lt,V0.iffB,Eval,indexTerm,if_false,if_true]
  all_goals
    simp only [eval_pair]
    simp only [Eval,evalTerm,stdModel,push,numEnv,strEnv,if_pos,Nat.one_ne_zero,if_false,
      startT,endT,offsetT,strideT,two,three]
    unfold terminalBit RuleAt fieldBit idx start stride offset
    constructor
    · intro h a ha
      have hh := h a (Nat.le_of_lt ha) (Nat.lt_iff_le_and_ne.mp ha)
      constructor
      · intro hb
        obtain ⟨r,hr,hr',ht,hf,he⟩ := hh.1 hb
        refine ⟨r,Nat.lt_iff_le_and_ne.mpr hr',ht,hf,?_⟩
        first | change ¬rawBit (q+2+r*(3*w+2)+1+3*w) G at he | change rawBit (q+2+r*(3*w+2)+1+3*w) G at he
        simp [rawBit] at he ⊢
        exact he
      · rintro ⟨r,hr,ht,hf,he⟩
        apply hh.2
        exact ⟨r,Nat.le_of_lt hr,Nat.lt_iff_le_and_ne.mp hr,ht,hf,by
          first | change ¬rawBit (q+2+r*(3*w+2)+1+3*w) G | change rawBit (q+2+r*(3*w+2)+1+3*w) G
          simp [rawBit] at he ⊢; exact he⟩
    · intro h a ha ha'
      have hh := h a (Nat.lt_iff_le_and_ne.mpr ha')
      constructor
      · intro hb
        obtain ⟨r,hr,ht,hf,he⟩ := hh.mp hb
        exact ⟨r,Nat.le_of_lt hr,Nat.lt_iff_le_and_ne.mp hr,ht,hf,by
          first | change ¬rawBit (q+2+r*(3*w+2)+1+3*w) G | change rawBit (q+2+r*(3*w+2)+1+3*w) G
          simp [rawBit] at he ⊢; exact he⟩
      · rintro ⟨r,hr,hr',ht,hf,he⟩
        exact hh.mpr ⟨r,Nat.lt_iff_le_and_ne.mpr hr',ht,hf,by
          first | change ¬rawBit (q+2+r*(3*w+2)+1+3*w) G at he | change rawBit (q+2+r*(3*w+2)+1+3*w) G at he
          simp [rawBit] at he ⊢; exact he⟩

theorem binaryProjection_standard (q w m : Nat) (D G T B : List Bool) :
    Eval stdModel (numEnv q w m) (strEnv D G T B) binaryProjection ↔
      ∀ a<q,∀ b<q,∀ c<q,binaryBit B a b c ↔ ∃ r<m,RuleAt q w r D G (.binary a b c) := by
  simp only [binaryProjection,V0.lt,V0.iffB,Eval,indexTerm]
  simp only [eval_pair]
  simp only [Eval,evalTerm,stdModel,push,numEnv,strEnv,if_pos,Nat.one_ne_zero,if_false,
    startT,offsetT,strideT,two,three]
  unfold binaryBit RuleAt fieldBit idx start stride offset
  constructor
  · intro h a ha b hb c hc
    have hh := h a (Nat.le_of_lt ha) (Nat.lt_iff_le_and_ne.mp ha) b
      (Nat.le_of_lt hb) (Nat.lt_iff_le_and_ne.mp hb) c
      (Nat.le_of_lt hc) (Nat.lt_iff_le_and_ne.mp hc)
    constructor
    · intro hb'
      obtain ⟨r,hr,hr',ht,hA,hB,hC⟩ := hh.1 hb'
      exact ⟨r,Nat.lt_iff_le_and_ne.mpr hr',ht,hA,hB,hC⟩
    · rintro ⟨r,hr,ht,hA,hB,hC⟩
      exact hh.2 ⟨r,Nat.le_of_lt hr,Nat.lt_iff_le_and_ne.mp hr,ht,hA,hB,hC⟩
  · intro h a ha ha' b hb hb' c hc hc'
    have hh := h a (Nat.lt_iff_le_and_ne.mpr ha') b (Nat.lt_iff_le_and_ne.mpr hb') c (Nat.lt_iff_le_and_ne.mpr hc')
    constructor
    · intro hb'
      obtain ⟨r,hr,ht,hA,hB,hC⟩ := hh.mp hb'
      exact ⟨r,Nat.le_of_lt hr,Nat.lt_iff_le_and_ne.mp hr,ht,hA,hB,hC⟩
    · rintro ⟨r,hr,hr',ht,hA,hB,hC⟩
      exact hh.mpr ⟨r,Nat.lt_iff_le_and_ne.mpr hr',ht,hA,hB,hC⟩

theorem projectionMatrix_standard (q w m : Nat) (D G T B : List Bool) :
    Eval stdModel (numEnv q w m) (strEnv D G T B) projectionMatrix ↔
      ProjectionLocal q w m D G T B := by
  simp only [projectionMatrix,Eval,terminalProjection_standard,binaryProjection_standard]
  constructor
  · rintro ⟨h0,h1,hB⟩
    exact ⟨fun a ha t=>by cases t; exact h0 a ha; exact h1 a ha,hB⟩
  · intro h
    exact ⟨fun a ha=>h.1 a ha false,fun a ha=>h.1 a ha true,h.2⟩

theorem projection_exact {q m e : Nat} {G D T B : List Bool} {rs : List Rule}
    (hh : HeaderLocal q (width q) m e G)
    (hr : ∀ r<m,RecordLocal q (width q) e r G D)
    (hd : decodeGrammar G=some (q,decide (e=1),rs)) :
    ProjectionLocal q (width q) m D G T B ↔ RuleRelation q rs T B := by
  have hR (R : Rule) (hvalid : ValidRule q R) :
      (∃ r<m,RuleAt q (width q) r D G R) ↔ R∈rs := by
    rw [decoded_index_iff hh hd]
    exact ⟨fun ⟨r,hR,h⟩=>⟨r,hR,(rowRule_iff hh hR (hr r hR) hvalid).mp h⟩,
      fun ⟨r,hR,h⟩=>⟨r,hR,(rowRule_iff hh hR (hr r hR) hvalid).mpr h⟩⟩
  constructor
  · intro hp
    exact ⟨fun a ha t=>(hp.1 a ha t).trans (hR (.terminal a t) ha),
      fun a ha b hb c hc=>(hp.2 a ha b hb c hc).trans (hR (.binary a b c) ⟨ha,hb,hc⟩)⟩
  · intro hp
    exact ⟨fun a ha t=>(hp.1 a ha t).trans (hR (.terminal a t) ha).symm,
      fun a ha b hb c hc=>(hp.2 a ha b hb c hc).trans (hR (.binary a b c) ⟨ha,hb,hc⟩).symm⟩

noncomputable def terminalTable (q : Nat) (rs : List Rule) : List Bool := by
  classical
  exact trim (List.ofFn fun j : Fin (pairN q 1+1) =>
    if ∃ a<q, ∃ t : Bool, j.val=pairN a (if t then 1 else 0) ∧ Rule.terminal a t∈rs
    then true else false)

noncomputable def binaryTable (q : Nat) (rs : List Rule) : List Bool := by
  classical
  exact trim (List.ofFn fun j : Fin (idx q q q+1) =>
    if ∃ a<q,∃ b<q,∃ c<q,j.val=idx a b c ∧ Rule.binary a b c∈rs
    then true else false)

theorem terminalTable_length (q : Nat) (rs : List Rule) :
    (terminalTable q rs).length≤ pairN q 1+1 := by
  unfold terminalTable; exact (trim_length _).trans (le_of_eq List.length_ofFn)

theorem binaryTable_length (q : Nat) (rs : List Rule) :
    (binaryTable q rs).length≤ idx q q q+1 := by
  unfold binaryTable; exact (trim_length _).trans (le_of_eq List.length_ofFn)

theorem ruleTables_correct (q : Nat) (rs : List Rule) :
    RuleRelation q rs (terminalTable q rs) (binaryTable q rs) := by
  classical
  constructor
  · intro a ha t
    have hlen : pairN a (if t then 1 else 0)< pairN q 1+1 := by
      have h := pair_monotone (Nat.le_of_lt ha) (show (if t then 1 else 0)≤1 by cases t <;> decide)
      omega
    unfold terminalBit terminalTable
    rw [trim_bit]
    unfold rawBit
    rw [List.getElem?_ofFn]
    simp only [hlen,dif_pos,Option.getD_some]
    by_cases h : ∃ a'<q,∃ t' : Bool,
        pairN a (if t then 1 else 0)=pairN a' (if t' then 1 else 0) ∧ Rule.terminal a' t'∈rs
    · rw [if_pos h]
      simp only [true_iff]
      obtain ⟨a',ha',t',he,hr⟩ := h
      obtain ⟨rfl,ht⟩ := pair_injective he
      have ht' : t=t' := by cases t <;> cases t' <;> simp_all
      subst t'
      exact hr
    · rw [if_neg h]
      simp only [Bool.false_eq_true, false_iff]
      intro hr
      apply h
      exact ⟨a,ha,t,rfl,hr⟩
  · intro a ha b hb c hc
    have hlen : idx a b c< idx q q q+1 := by
      have h := pair_monotone (pair_monotone (Nat.le_of_lt ha) (Nat.le_of_lt hb)) (Nat.le_of_lt hc)
      unfold idx
      omega
    unfold binaryBit binaryTable
    rw [trim_bit]
    unfold rawBit
    rw [List.getElem?_ofFn]
    simp only [hlen,dif_pos,Option.getD_some]
    simp
    constructor
    · rintro ⟨a',ha',b',hb',c',hc',he,hr⟩
      obtain ⟨hpair,rfl⟩ := pair_injective he
      obtain ⟨rfl,rfl⟩ := pair_injective hpair
      exact hr
    · intro hr; exact ⟨a,ha,b,hb,c,hc,rfl,hr⟩

#print axioms terminalTable_length
#print axioms binaryTable_length
#print axioms ruleTables_correct
#print axioms terminalProjection_standard
#print axioms binaryProjection_standard
#print axioms projectionMatrix_standard
#print axioms projection_exact
end ATG.GrammarRuleProjection
