import PaperIIBinaryCNPrimitives1071

namespace ATG.PaperII.BinaryCNSuccLenMsp1071
open ATG.PaperII.BinaryCNBase1071 ATG.PaperII.BinaryCNPrimitives1071
open ATG.GrammarVPVSorted ATG.GrammarVPVSchemes ATG.GrammarVPVFormation
open ATG.GrammarVPVLanguage ATG.GrammarVPVAxiomSchemas ATG.GrammarVPVBoundedCompiler
open ATG.GrammarVPVFormedPower ATG.GrammarVPVFormedCYK
open ATG.CanonicalStrings ATG.NonstandardStrings ATG.BinaryPVCut
noncomputable section
set_option maxHeartbeats 1000000

def oneWord : Code 0 (BitsArg 0) .str := bcomp (bEq (.var 0) zT) .one
theorem oneWord_exact (x:Env (BitsArg 0)) : ((realizeCode oneWord).run x).val=(1:Nat).bits := by
  apply canon_ext ((realizeCode oneWord).run x).property (bits_canon _)
  intro i
  rw [oneWord,bcomp_bit,bEq_sat,Nat.one_bits]
  change (i < 1 ∧ i=0) ↔ rawBit i [true]
  cases i <;> simp [rawBit]

def oneT {k:Nat}{ctx:Fin k→Ty}:CTerm k ctx Ty.str := .app oneWord (fun j=>Fin.elim0 j)

def succTerm {k:Nat}{ctx:Fin k→Ty}(a:CTerm k ctx Ty.str):CTerm k ctx Ty.str :=
  .app addCode ![a,oneT]

theorem succTerm_exact {k:Nat}{ctx:Fin k→Ty}(x:Env ctx)(a:CTerm k ctx Ty.str) :
    (eval x (realizeTerm (succTerm a))).val=(decodeBits (eval x (realizeTerm a)).val+1).bits := by
  let v:=eval x (realizeTerm a)
  have hv:(args ![decodeBits v.val,1])=(fun j=>eval x (realizeTerm (![a,oneT] j))) := by
    funext j
    cases j using Fin.cases with
    | zero=>exact Subtype.ext (decode_canon_bits _ v.property)
    | succ j=>
      have hj:j=0:=Fin.eq_zero j
      subst j
      apply Subtype.ext
      exact (oneWord_exact _).symm
  have h:=add_rep (![decodeBits v.val,1])
  rw [hv] at h
  exact h

def succCode : Code 1 (BitsArg 1) .str :=
  bcomp (bBit (.var 0) (succTerm (.var 1))) (.add (.sizeVar 0) .one)
theorem succ_rep : Rep .succ succCode := by
  intro x
  apply canon_ext ((realizeCode succCode).run (args x)).property (bits_canon _)
  intro i
  rw [succCode,bcomp_bit,bBit_sat,succTerm_exact]
  change (i<(x 0).bits.length+1 ∧ rawBit i (decodeBits (x 0).bits+1).bits) ↔ rawBit i (x 0+1).bits
  rw [decode_bits]
  constructor
  · exact And.right
  · intro h
    refine ⟨?_,h⟩
    have h1:=rawBit_lt h
    simp only [Nat.size_eq_bits_len] at h1 ⊢
    exact h1.trans_le (size_succ_bound _)

abbrev UC : Fin 1→Ty := prepend (BitsArg 0)
abbrev USC := StepCtx (BitsArg 0)
def unaryStep : Code 2 USC .str :=
  bcomp (bBit (.var 0) (succTerm (.var 1))) (.add (.sizeVar 0) .one)

def unaryBinary : Code 1 UC .str := .recursion zeroCode unaryStep (.add (.sizeVar 0) .one)
def unEnv (n:Nat):Env UC := extend n (fun j=>Fin.elim0 j)
def unRun (n:Nat):Car Ty.str := (realizeCode unaryBinary).run (unEnv n)

theorem unaryStep_exact (s:Car Ty.str)(n:Nat):
    ((realizeCode unaryStep).run (extendSort Ty.str s (unEnv n))).val=(decodeBits s.val+1).bits := by
  apply canon_ext ((realizeCode unaryStep).run _).property (bits_canon _)
  intro i
  rw [unaryStep,bcomp_bit,bBit_sat,succTerm_exact]
  change (i < s.val.length+1 ∧ rawBit i (decodeBits s.val+1).bits) ↔ _
  constructor
  · exact And.right
  · intro h
    refine ⟨?_,h⟩
    have h1:=rawBit_lt h
    rw [Nat.size_eq_bits_len] at h1
    rw [←decode_canon_bits _ s.property,Nat.size_eq_bits_len]
    exact h1.trans_le (size_succ_bound _)

theorem unaryBinary_exact (n:Nat): (unRun n).val=n.bits := by
  induction n with
  | zero=>
    change ((realizeCode zeroCode).run (fun j=>Fin.elim0 j)).val=_
    exact zero_rep (fun j=>Fin.elim0 j)
  | succ n ih=>
    have he:=eq82 (realizeCode zeroCode) (callH (realizeCode unaryStep))
      (.add (.sizeVar 0) .one : Base UC).op (fun j=>Fin.elim0 j) n
    change unRun (n+1)=truncate
      ((realizeCode unaryStep).run (extendSort Ty.str (unRun n) (unEnv n))) (n+1) at he
    have hs:=unaryStep_exact (unRun n) n
    rw [ih,decode_bits] at hs
    have hb:((realizeCode unaryStep).run (extendSort Ty.str (unRun n) (unEnv n))).val.length≤n+1:=by
      rw [hs,Nat.size_eq_bits_len]
      exact size_self_le _
    rw [he,trunc_identity _ _ hb,hs]

def unTerm {k:Nat}{ctx:Fin k→Ty}(a:CTerm k ctx Ty.num):CTerm k ctx Ty.str :=
  .app unaryBinary (fun j=>Fin.cases a (fun j=>Fin.elim0 j) j)

theorem unTerm_exact {k:Nat}{ctx:Fin k→Ty}(a:CTerm k ctx Ty.num)(x:Env ctx) :
    eval x (realizeTerm (unTerm a))=unRun (eval x (realizeTerm a)) := by
  change (realizeCode unaryBinary).run _=(realizeCode unaryBinary).run _
  congr 1
  funext j
  cases j using Fin.cases with
  | zero=>rfl
  | succ j=>exact Fin.elim0 j

def lenCode : Code 1 (BitsArg 1) .str :=
  bcomp (bBit (.var 0) (unTerm (clen (.var 1)))) (.sizeVar 0)
theorem len_rep : Rep .len lenCode := by
  intro x
  apply canon_ext ((realizeCode lenCode).run (args x)).property (bits_canon _)
  intro i
  rw [lenCode,bcomp_bit,bBit_sat,unTerm_exact]
  change (i<(x 0).bits.length ∧ rawBit i (unRun (x 0).bits.length).val) ↔ _
  rw [unaryBinary_exact,Nat.size_eq_bits_len]
  change (i<(x 0).size ∧ rawBit i (x 0).size.bits) ↔ rawBit i (x 0).size.bits
  constructor
  · exact And.right
  · intro h
    refine ⟨?_,h⟩
    have h1:=rawBit_lt h
    rw [Nat.size_eq_bits_len] at h1
    exact h1.trans_le (size_self_le _)

def mspForm : BFormula (prepend (BitsArg 2)) :=
  .ex (.add (.sizeVar 1) .one)
    (.and (bEq (unTerm (.var 0)) (.var 3)) (bBit (cplus (.var 0) (.var 1)) (.var 2)))
def mspCode : Code 2 (BitsArg 2) .str := bcomp mspForm (.sizeVar 0)
theorem shift_bit (a i j:Nat) : rawBit i (msp a j).bits ↔ rawBit (i+j) a.bits := by
  rw [ATG.BinaryPVGrammarBits.rawBit_numeric,ATG.BinaryPVGrammarBits.rawBit_numeric]
  unfold msp
  rw [Nat.div_div_eq_div_mul,←pow_add,Nat.add_comm j i]
theorem msp_rep : Rep .msp mspCode := by
  intro x
  apply canon_ext ((realizeCode mspCode).run (args x)).property (bits_canon _)
  intro i
  rw [mspCode,bcomp_bit]
  simp only [mspForm,bsat,bEq_sat,bBit_sat,unTerm_exact]
  change (i<(x 0).bits.length ∧ ∃ j < (x 0).bits.length+1,
    unRun j= args x 1 ∧ rawBit (j+i) (x 0).bits) ↔ rawBit i (msp (x 0) (x 1)).bits
  rw [shift_bit]
  constructor
  · rintro ⟨hi,j,hj,he,hb⟩
    have hv:=congrArg Subtype.val he
    change (unRun j).val=(x 1).bits at hv
    rw [unaryBinary_exact] at hv
    have hjx:j=x 1:=by simpa only [decode_bits] using congrArg decodeBits hv
    simpa [hjx,Nat.add_comm] using hb
  · intro h
    have hh:=rawBit_lt h
    refine ⟨by omega,x 1,by omega,?_,by simpa [Nat.add_comm] using h⟩
    exact Subtype.ext (unaryBinary_exact _)
#print axioms oneWord_exact
#print axioms succTerm_exact
#print axioms succ_rep
#print axioms unaryStep_exact
#print axioms unaryBinary_exact
#print axioms unTerm_exact
#print axioms len_rep
#print axioms shift_bit
#print axioms msp_rep
end
end ATG.PaperII.BinaryCNSuccLenMsp1071
