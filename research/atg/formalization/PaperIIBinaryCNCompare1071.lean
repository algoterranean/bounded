import PaperIIBinaryCNShift1071

namespace ATG.PaperII.BinaryCNCompare1071
open ATG.PaperII.BinaryCNShift1071
open ATG.BinaryPVCut ATG.BinaryPVGrammarBits
open ATG.GrammarVPVSorted ATG.GrammarVPVSchemes ATG.GrammarVPVFormation
open ATG.GrammarVPVFormedPower ATG.GrammarVPVLanguage ATG.GrammarVPVAxiomSchemas
open ATG.CanonicalStrings ATG.NonstandardStrings
open ATG.GrammarVPVBase
noncomputable section
set_option maxHeartbeats 1000000

def SS (n:Nat):Fin n→Ty := fun _=>.str
def dropT {k:Nat}{ctx:Fin k→Ty}(i:CTerm k ctx .num)(a:CTerm k ctx .str):CTerm k ctx .str :=
  .app dropCode (Fin.cases i (fun _=>a))

theorem divide_step (a j:Nat):msp (a/2) j=msp a (j+1) := by
  simp [msp,Nat.div_div_eq_div_mul,Nat.pow_succ,Nat.mul_comm]

theorem gt_witness (a b:Nat)(h:b<a) :
    ∃ j, j<a.size+b.size ∧ msp a (j+1)=msp b (j+1) ∧ msp a j%2=1 ∧ msp b j%2=0 := by
  by_cases hq:a/2=b/2
  · refine ⟨0,?_,?_,?_,?_⟩
    · have ha:a≠0 := by omega
      have hb := Nat.lt_size_self a
      by_contra hz
      have hsize:a.size=0 := by omega
      simp [hsize] at hb
      omega
    · simpa [msp] using hq
    · simp [msp];omega
    · simp [msp];omega
  · have hlt:b/2<a/2 := by omega
    obtain ⟨j,hj,he,ha,hb⟩:=gt_witness (a/2) (b/2) hlt
    refine ⟨j+1,?_,?_,?_,?_⟩
    · have hsizea : (a/2).size<a.size := by
        rw [←Nat.size_eq_bits_len,←Nat.size_eq_bits_len]
        have he : a/2=a.div2 := (Nat.div2_val a).symm
        rw [he,Nat.div2_bits_eq_tail]
        have hn : a.bits ≠ [] := by
          intro hn
          have hh := congrArg decodeBits hn
          rw [decode_bits] at hh
          change a=0 at hh
          omega
        cases ha:a.bits with
        | nil=>contradiction
        | cons b l=>simp
      have hsizeb : (b/2).size≤b.size := Nat.size_le_size (by omega)
      omega
    · simpa only [divide_step] using he
    · rw [←divide_step];exact ha
    · rw [←divide_step];exact hb
termination_by a+b
decreasing_by omega

theorem gt_of_witness (a b j:Nat)(he:msp a (j+1)=msp b (j+1))(ha:msp a j%2=1)(hb:msp b j%2=0): b<a := by
  have hqa : msp a j / 2=msp a (j+1) := by simp [msp,Nat.div_div_eq_div_mul,Nat.pow_succ]
  have hqb : msp b j / 2=msp b (j+1) := by simp [msp,Nat.div_div_eq_div_mul,Nat.pow_succ]
  have hh:msp b j<msp a j := by omega
  by_contra hn
  have hn' : a≤b := by omega
  exact (not_le_of_gt hh) (Nat.div_le_div_right hn')

def greaterPred : CMatrix 3 (prepend (SS 2)) :=
  cand (.equal (dropT (cplus (.var 0) oT) (.var 1)) (dropT (cplus (.var 0) oT) (.var 2)))
    (cand (.bit (.var 0) (.var 1)) (cneg (.bit (.var 0) (.var 2))))

def gtForm : CMatrix 2 (SS 2) :=
  below greaterPred (.add (.sizeVar 0) (.sizeVar 1)) (cplus (clen (.var 0)) (clen (.var 1)))

theorem gt_exact (a b:Nat) :
    satisfies ![str a,str b] (realizeMatrix gtForm) ↔ b<a := by
  rw [gtForm,sat_below _ _ _ _ (by rfl)]
  constructor
  · rintro ⟨j,hj,hp⟩
    rw [greaterPred,sat_and,sat_and,sat_neg] at hp
    have he : (realizeCode dropCode).run (extend (j+1) (fun _=>str a))=
        (realizeCode dropCode).run (extend (j+1) (fun _=>str b)) := hp.1
    have hb := congrArg Subtype.val he
    rw [drop_exact,drop_exact] at hb
    have hh := congrArg decodeBits hb
    rw [decode_bits,decode_bits] at hh
    have ha : rawBit j a.bits := by simpa only [realizeMatrix,eval_bit,realizeTerm,eval] using hp.2.1
    have hc : ¬rawBit j b.bits := by simpa only [realizeMatrix,eval_bit,realizeTerm,eval] using hp.2.2
    rw [rawBit_numeric] at ha hc
    exact gt_of_witness a b j hh ha (by omega)
  · intro h
    obtain ⟨j,hj,he,ha,hb⟩:=gt_witness a b h
    refine ⟨j,?_,?_⟩
    · change j<a.bits.length+b.bits.length
      simpa only [Nat.size_eq_bits_len] using hj
    rw [greaterPred,sat_and,sat_and,sat_neg]
    refine ⟨?_,?_,?_⟩
    · change (realizeCode dropCode).run (extend (j+1) (fun _=>str a))=
        (realizeCode dropCode).run (extend (j+1) (fun _=>str b))
      apply Subtype.ext
      rw [drop_exact,drop_exact]
      exact congrArg Nat.bits he
    · simp only [realizeMatrix,eval_bit,realizeTerm,eval]
      change rawBit j a.bits
      exact (rawBit_numeric _ _).mpr ha
    · simp only [realizeMatrix,eval_bit,realizeTerm,eval]
      change ¬rawBit j b.bits
      rw [rawBit_numeric,hb]
      decide

#print axioms gt_witness
#print axioms gt_of_witness
#print axioms gt_exact
end
end ATG.PaperII.BinaryCNCompare1071
