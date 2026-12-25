import GrammarPhysicalRows

/-! Exact terminal/binary rule membership projection from the actual
physical record offsets and final bits of the shared checked field array. -/
namespace ATG.GrammarProjection
open ATG.TwoSorted ATG.GrammarRecords ATG.NonstandardStrings ATG.CanonicalStrings
open ATG.GrammarCYK ATG.GrammarWholeFormula ATG.GrammarPackedFields
open ATG.GrammarPhysicalRows ATG.GrammarRecordCheck ATG.GrammarField
open ATG.GrammarArbitraryCYK ATG.MonotoneTV0

def fieldBit (q w r f x : Nat) (D : List Bool) : Prop :=
  rawBit (idx (offset q w r f) w x) D

def RuleAt (q w r : Nat) (D G : List Bool) : Rule → Prop
  | .terminal a t =>
    ¬rawBit (start q w r) G ∧ fieldBit q w r 0 a D ∧
      G[start q w r+1+3*w]?.getD false=t
  | .binary a b c =>
    rawBit (start q w r) G ∧ fieldBit q w r 0 a D ∧
      fieldBit q w r 1 b D ∧ fieldBit q w r 2 c D

theorem PackedLocal.final_iff {q w o v : Nat} {G D : List Bool}
    (h : PackedLocal q w o v G D) (x : Nat) (hx : x≤q) :
    rawBit (idx o w x) D ↔ x=v := by
  obtain ⟨y,hy,hr⟩ := h.2.2.2.2.1 w (Nat.le_refl _)
  have he := (hr v h.2.1).mp h.2.2.2.1
  rw [← he] at hr
  exact hr x hx

theorem rowRule_iff {q m e r : Nat} {G D : List Bool} {R : Rule}
    (hh : HeaderLocal q (width q) m e G) (hr : r<m)
    (hrow : RecordLocal q (width q) e r G D) (hvalid : ValidRule q R) :
    RuleAt q (width q) r D G R ↔
      decodeRule q (physical G q (width q) r)=some R := by
  classical
  obtain ⟨a,ha,b,hb,c,hc,ha',hA,hB,hC,htag⟩ := hrow
  let w := width q
  let W := physical G q w r
  have hl : W.length=ruleWidth q := physical_length hh hr
  have hA' : pval W 1 w=a := by
    simpa [W] using (physical_value G q w r 0 (by omega)).trans hA.correct.2.1
  have hB' : pval W (1+w) w=b := by
    simpa [W] using (physical_value G q w r 1 (by omega)).trans hB.correct.2.1
  have hC' : pval W (1+2*w) w=c :=
    (physical_value G q w r 2 (by omega)).trans hC.correct.2.1
  have htag' : rawBit 0 W ↔ rawBit (start q w r) G := by
    unfold W physical
    simpa using slice_bit G (start q w r) (stride w) 0 (by unfold stride; omega)
  have hlast : W[1+3*w]?.getD false=G[start q w r+1+3*w]?.getD false := by
    unfold W physical
    simpa [Nat.add_assoc] using slice_digit G (start q w r) (stride w) (1+3*w)
      (by unfold stride; omega)
  change RuleAt q w r D G R ↔ decodeRule q W=some R
  rw [decodeRule_view,if_neg (not_not.mpr hl)]
  rw [hA',hB',hC',hlast]
  have hbit (x : Nat) (hx : x≤q) : fieldBit q w r 0 x D ↔ x=a :=
    PackedLocal.final_iff hA x hx
  have hbitB (x : Nat) (hx : x≤q) : fieldBit q w r 1 x D ↔ x=b :=
    PackedLocal.final_iff hB x hx
  have hbitC (x : Nat) (hx : x≤q) : fieldBit q w r 2 x D ↔ x=c :=
    PackedLocal.final_iff hC x hx
  rcases htag with ⟨ht,hb',hc',htail,he⟩|⟨ht,rfl,rfl⟩
  · have ht' := htag'.mpr ht
    change rawBit (start q w r) G at ht
    have ht'' : ¬ rawBit (1+3*w) W := by
      unfold rawBit at htail ⊢
      rw [hlast]
      exact htail
    simp only [ht',if_true,ha',hb',hc',ht'',not_false_eq_true,true_and]
    cases R with
    | terminal x t => simp [RuleAt,ht]
    | binary x y z =>
      change x<q ∧ y<q ∧ z<q at hvalid
      simp [RuleAt,ht,hbit x (by omega),hbitB y (by omega),hbitC z (by omega)]
      grind
  · have ht' : ¬rawBit 0 W := fun h=>ht (htag'.mp h)
    change ¬rawBit (start q w r) G at ht
    simp only [ht',if_false,ha',and_true]
    cases R with
    | terminal x t =>
      change x<q at hvalid
      simp [RuleAt,ht,hbit x (by omega)]
      grind
    | binary x y z => simp [RuleAt,ht]

theorem rows_index_iff {q : Nat} {body : List Bool} {rs : List Rule} {R : Rule}
    (h : ATG.GrammarListCheck.RowsLocal q body rs) :
    R∈rs ↔ ∃ i<rs.length, decodeRule q ((body.drop (i*ruleWidth q)).take (ruleWidth q))=some R := by
  induction rs generalizing body with
  | nil => simp
  | cons r rs ih =>
    obtain ⟨hh,ht⟩ := h
    constructor
    · intro hR
      rcases List.mem_cons.mp hR with rfl|hR
      · exact ⟨0,by simp,by simpa using (decodeRule_certificate _ _ _).mpr hh⟩
      · obtain ⟨i,hi,he⟩ := (ih ht).mp hR
        rw [List.drop_drop] at he
        exact ⟨i+1,by simp; omega,by simpa [Nat.succ_mul,Nat.add_comm] using he⟩
    · rintro ⟨i,hi,he⟩
      cases i with
      | zero =>
        simp at he
        have hd := (decodeRule_certificate _ _ _).mpr hh
        rw [hd] at he
        exact List.mem_cons.mpr (Or.inl (Option.some.inj he).symm)
      | succ i =>
        apply List.mem_cons_of_mem
        apply (ih ht).mpr
        refine ⟨i,by simpa using hi,?_⟩
        rw [List.drop_drop]
        simpa [Nat.succ_mul,Nat.add_comm] using he

theorem decoded_index_iff {q m e : Nat} {G : List Bool} {rs : List Rule} {R : Rule}
    (hh : HeaderLocal q (width q) m e G)
    (hd : decodeGrammar G=some (q,decide (e=1),rs)) :
    R∈rs ↔ ∃ r<m,decodeRule q (physical G q (width q) r)=some R := by
  classical
  obtain ⟨hq,body,hG,hrows,hno⟩ := (ATG.GrammarListCheck.decodeGrammar_certificate _ _ _ _).mp hd
  have hl := ATG.GrammarListCheck.rowsLocal_length _ _ _ hrows
  have hG' : G=List.replicate q true++[false,decide (e=1)]++body++[true] := by
    simpa [List.append_assoc] using hG
  have hlen := congrArg List.length hG'
  simp [List.length_append] at hlen
  have hh' := hh.2.2.1
  unfold start stride at hh'
  have hmul : rs.length*ruleWidth q=m*ruleWidth q := by
    unfold ruleWidth at *
    omega
  have hpos : 0<ruleWidth q := by unfold ruleWidth; omega
  have hm := Nat.mul_right_cancel hpos hmul
  subst m
  rw [rows_index_iff hrows]
  constructor
  · rintro ⟨r,hr,he⟩
    exact ⟨r,hr,by rw [physical_body hl hG' hr]; exact he⟩
  · rintro ⟨r,hr,he⟩
    rw [physical_body hl hG' hr] at he
    exact ⟨r,hr,he⟩

#print axioms PackedLocal.final_iff
#print axioms rowRule_iff
#print axioms rows_index_iff
#print axioms decoded_index_iff
end ATG.GrammarProjection
