import GrammarPackedFields

/-! Literal whole marked-grammar header and universally checked row
formula using the shared polynomial field array. -/
namespace ATG.GrammarWholeFormula
open ATG.TwoSorted ATG.GrammarRecords ATG.NonstandardStrings ATG.CanonicalStrings
open ATG.GrammarPackedFields

def stride (w : Nat) := 3*w+2
def start (q w r : Nat) := q+2+r*stride w
def offset (q w r f : Nat) := start q w r+1+f*w

def two : NTerm := .add .one .one
def three : NTerm := .add two .one
def strideT (w : NTerm) : NTerm := .add (.mul three w) two
def startT (q w r : NTerm) : NTerm := .add (.add q two) (.mul r (strideT w))
def offsetT (q w r f : NTerm) : NTerm := .add (.add (startT q w r) .one) (.mul f w)
def endT (q w r : NTerm) : NTerm := .add (.add (startT q w r) .one) (.mul three w)

def args (q w o v : NTerm) : NSub :=
  fun i=>if i=0 then q else if i=1 then w else if i=2 then o else v

def fieldAt (q w o v : NTerm) : Formula := subBound (args q w o v) id packedMatrix

theorem fieldAt_standard (q w o v : NTerm) (n : NEnv stdModel) (s : SEnv stdModel) :
    Eval stdModel n s (fieldAt q w o v) ↔
      PackedLocal (evalTerm stdModel n s q) (evalTerm stdModel n s w)
        (evalTerm stdModel n s o) (evalTerm stdModel n s v) (s 1) (s 0) := by
  rw [fieldAt,eval_subBound]
  have hn : subNEnv stdModel n s (args q w o v) =
      ATG.GrammarPackedFields.numEnv (evalTerm stdModel n s q)
        (evalTerm stdModel n s w) (evalTerm stdModel n s o) (evalTerm stdModel n s v) := by
    funext i
    by_cases h0 : i=0 <;> by_cases h1 : i=1 <;> by_cases h2 : i=2 <;>
      simp [subNEnv,args,ATG.GrammarPackedFields.numEnv,h0,h1,h2]
  have hs : Agree 2 (subSEnv stdModel s id) (ATG.GrammarPackedFields.strEnv (s 1) (s 0)) := by
    intro i hi
    cases i with
    | zero => rfl
    | succ i =>
      cases i with
      | zero => rfl
      | succ i => omega
  have hscope : formulaScoped 4 2 packedMatrix := by
    simp [packedMatrix,V0.lt,V0.iffB,ATG.GrammarBounded.indexTerm,
      ATG.MonotoneTV0.pairT,formulaScoped,termScoped]
  rw [hn]
  exact (formula_local packedMatrix hscope (fun _ _=>rfl) hs).trans (packedMatrix_standard _ _ _ _ _ _)

def HeaderLocal (q w m e : Nat) (G : List Bool) : Prop :=
  0<q ∧ e≤1 ∧ G.length=start q w m+1 ∧
  (∀ i<q, rawBit i G) ∧ ¬rawBit q G ∧
  (rawBit (q+1) G ↔ e=1) ∧ rawBit (start q w m) G

/-- q=0,w=1,m=2,e=3; raw grammar G at string slot 1. -/
def headerMatrix : Formula :=
  .and (V0.lt .zero (.var 0))
    (.and (.le (.var 3) .one)
      (.and (.eq (.length 1) (.add (startT (.var 0) (.var 1) (.var 2)) .one))
        (.and (.allLE (.var 0) (.implies (V0.lt (.var 0) (.var 1)) (.bit (.var 0) 1)))
          (.and (.not (.bit (.var 0) 1))
            (.and (V0.iffB (.bit (.add (.var 0) .one) 1) (.eq (.var 3) .one))
              (.bit (startT (.var 0) (.var 1) (.var 2)) 1))))))

def numEnv (q w m e : Nat) : NEnv stdModel :=
  fun j => if j=0 then q else if j=1 then w else if j=2 then m else e

theorem headerMatrix_standard (q w m e : Nat) (D G : List Bool) :
    Eval stdModel (numEnv q w m e) (strEnv G D) headerMatrix ↔ HeaderLocal q w m e G := by
  simp only [headerMatrix,V0.lt,V0.iffB,Eval,startT,strideT,two,three,evalTerm,stdModel,push,numEnv,strEnv,
    if_pos,Nat.one_ne_zero,if_false]
  unfold HeaderLocal start stride
  change ((0≤q ∧ 0≠q) ∧ e≤1 ∧ G.length=q+2+m*(3*w+2)+1 ∧
    (∀ i≤q,(i≤q ∧ i≠q)→ rawBit i G) ∧ ¬rawBit q G ∧
    ((rawBit (q+1) G→e=1) ∧ (e=1→ rawBit (q+1) G)) ∧ rawBit (q+2+m*(3*w+2)) G) ↔ _
  constructor
  · rintro ⟨hq,he,hl,hh,hd,⟨h1,h2⟩,hm⟩
    exact ⟨Nat.lt_iff_le_and_ne.mpr hq,he,hl,
      fun i hi=>hh i (Nat.le_of_lt hi) (Nat.lt_iff_le_and_ne.mp hi),hd,⟨h1,h2⟩,hm⟩
  · rintro ⟨hq,he,hl,hh,hd,hb,hm⟩
    exact ⟨Nat.lt_iff_le_and_ne.mp hq,he,hl,
      fun i _ hi=>hh i (Nat.lt_iff_le_and_ne.mpr hi),hd,⟨hb.mp,hb.mpr⟩,hm⟩

/-- The exact row names and tag checks at the actual physical offset.
Field witnesses are shared across all records, rather than chosen externally. -/
def RecordLocal (q w e r : Nat) (G D : List Bool) : Prop :=
  ∃ a≤q, ∃ b≤q, ∃ c≤q,
    a<q ∧ PackedLocal q w (offset q w r 0) a G D ∧
    PackedLocal q w (offset q w r 1) b G D ∧
    PackedLocal q w (offset q w r 2) c G D ∧
    ((rawBit (start q w r) G ∧ b<q ∧ c<q ∧
      ¬rawBit (start q w r+1+3*w) G ∧
      (e=0 ∨ b≠0 ∧ c≠0)) ∨
    (¬rawBit (start q w r) G ∧ b=0 ∧ c=0))

/-- q=0,w=1,e=2,r=3; D=0,G=1. -/
def recordMatrix : Formula :=
  .someLE (.var 0) (.someLE (.var 1) (.someLE (.var 2)
    (.and (V0.lt (.var 2) (.var 3))
      (.and (fieldAt (.var 3) (.var 4) (offsetT (.var 3) (.var 4) (.var 6) .zero) (.var 2))
        (.and (fieldAt (.var 3) (.var 4) (offsetT (.var 3) (.var 4) (.var 6) .one) (.var 1))
          (.and (fieldAt (.var 3) (.var 4) (offsetT (.var 3) (.var 4) (.var 6) two) (.var 0))
            (.or
              (.and (.bit (startT (.var 3) (.var 4) (.var 6)) 1)
                (.and (V0.lt (.var 1) (.var 3))
                  (.and (V0.lt (.var 0) (.var 3))
                    (.and (.not (.bit (endT (.var 3) (.var 4) (.var 6)) 1))
                      (.or (.eq (.var 5) .zero)
                        (.and (.not (.eq (.var 1) .zero)) (.not (.eq (.var 0) .zero))))))))
              (.and (.not (.bit (startT (.var 3) (.var 4) (.var 6)) 1))
                (.and (.eq (.var 1) .zero) (.eq (.var 0) .zero))))))))))

theorem recordMatrix_standard (q w e r : Nat) (D G : List Bool) :
    Eval stdModel (numEnv q w e r) (strEnv G D) recordMatrix ↔ RecordLocal q w e r G D := by
  simp only [recordMatrix,Eval, V0.lt, fieldAt_standard]
  simp only [offsetT,startT,endT,strideT,two,three,evalTerm,stdModel,push,numEnv,strEnv,
    if_pos,Nat.one_ne_zero,if_false]
  unfold RecordLocal offset start stride
  change (∃ a≤q, ∃ b≤q, ∃ c≤q, (a≤q ∧ a≠q) ∧
    PackedLocal q w (q+2+r*(3*w+2)+1+0*w) a G D ∧
    PackedLocal q w (q+2+r*(3*w+2)+1+1*w) b G D ∧
    PackedLocal q w (q+2+r*(3*w+2)+1+2*w) c G D ∧
    ((rawBit (q+2+r*(3*w+2)) G ∧ (b≤q ∧ b≠q) ∧ (c≤q ∧ c≠q) ∧
      ¬rawBit (q+2+r*(3*w+2)+1+3*w) G ∧ (e=0 ∨ b≠0 ∧ c≠0)) ∨
      (¬rawBit (q+2+r*(3*w+2)) G ∧ b=0 ∧ c=0))) ↔ _
  constructor
  · rintro ⟨a,ha,b,hb,c,hc,ha',hA,hB,hC,h⟩
    refine ⟨a,ha,b,hb,c,hc,Nat.lt_iff_le_and_ne.mpr ha',hA,hB,hC,?_⟩
    rcases h with ⟨ht,hb',hc',hm,he⟩|h
    · exact Or.inl ⟨ht,Nat.lt_iff_le_and_ne.mpr hb',Nat.lt_iff_le_and_ne.mpr hc',hm,he⟩
    · exact Or.inr h
  · rintro ⟨a,ha,b,hb,c,hc,ha',hA,hB,hC,h⟩
    refine ⟨a,ha,b,hb,c,hc,Nat.lt_iff_le_and_ne.mp ha',hA,hB,hC,?_⟩
    rcases h with ⟨ht,hb',hc',hm,he⟩|h
    · exact Or.inl ⟨ht,Nat.lt_iff_le_and_ne.mp hb',Nat.lt_iff_le_and_ne.mp hc',hm,he⟩
    · exact Or.inr h

/-- Shared whole grammar validator: q,w,m,e parameters. Width certificate
is separate; this body combines literal header and every actual row. -/
def grammarMatrix : Formula :=
  .and headerMatrix (.allLE (.var 2) (.implies (V0.lt (.var 0) (.var 3))
    (subBound (args (.var 1) (.var 2) (.var 4) (.var 0)) id recordMatrix)))

theorem grammarMatrix_standard (q w m e : Nat) (D G : List Bool) :
    Eval stdModel (numEnv q w m e) (strEnv G D) grammarMatrix ↔
      HeaderLocal q w m e G ∧ ∀ r<m,RecordLocal q w e r G D := by
  simp only [grammarMatrix,Eval,headerMatrix_standard,V0.lt]
  constructor
  · rintro ⟨hh,hr⟩
    refine ⟨hh,fun r h=>?_⟩
    have he := hr r (Nat.le_of_lt h) (Nat.lt_iff_le_and_ne.mp h)
    rw [eval_subBound] at he
    have hn : subNEnv stdModel (push r (numEnv q w m e)) (strEnv G D)
        (args (.var 1) (.var 2) (.var 4) (.var 0)) = numEnv q w e r := by
      funext i
      by_cases h0 : i=0 <;> by_cases h1 : i=1 <;> by_cases h2 : i=2 <;>
        simp [subNEnv,args,numEnv,evalTerm,push,h0,h1,h2]
    rw [hn] at he
    exact (recordMatrix_standard _ _ _ _ _ _).mp he
  · rintro ⟨hh,hr⟩
    refine ⟨hh,fun r _ h=>?_⟩
    rw [eval_subBound]
    have hn : subNEnv stdModel (push r (numEnv q w m e)) (strEnv G D)
        (args (.var 1) (.var 2) (.var 4) (.var 0)) = numEnv q w e r := by
      funext i
      by_cases h0 : i=0 <;> by_cases h1 : i=1 <;> by_cases h2 : i=2 <;>
        simp [subNEnv,args,numEnv,evalTerm,push,h0,h1,h2]
    rw [hn]
    exact (recordMatrix_standard _ _ _ _ _ _).mpr (hr r (Nat.lt_iff_le_and_ne.mpr h))

#print axioms fieldAt_standard
#print axioms headerMatrix_standard
#print axioms recordMatrix_standard
#print axioms grammarMatrix_standard
end ATG.GrammarWholeFormula
