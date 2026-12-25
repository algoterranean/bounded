import PaperIIBinaryCNSuccLenMsp1071

namespace ATG.PaperII.BinaryCNMul1071
open ATG.PaperII.BinaryCNBase1071 ATG.PaperII.BinaryCNPrimitives1071
open ATG.PaperII.BinaryCNSuccLenMsp1071 ATG.PaperII.BinaryCNAddArithmetic1071
open ATG.GrammarVPVSorted ATG.GrammarVPVSchemes ATG.GrammarVPVFormation
open ATG.GrammarVPVLanguage ATG.GrammarVPVAxiomSchemas ATG.GrammarVPVBoundedCompiler
open ATG.GrammarVPVFormedPower ATG.GrammarVPVFormedCYK
open ATG.CanonicalStrings ATG.NonstandardStrings ATG.BinaryPVCut
noncomputable section
local instance (P:Prop):Decidable P:=Classical.propDecidable P
set_option maxHeartbeats 1000000

def plusTerm {k:Nat}{ctx:Fin k→Ty}(a b:CTerm k ctx .str):CTerm k ctx .str := .app addCode ![a,b]
theorem plusTerm_exact {k:Nat}{ctx:Fin k→Ty}(x:Env ctx)(a b:CTerm k ctx .str):
    (eval x (realizeTerm (plusTerm a b))).val =
    (decodeBits (eval x (realizeTerm a)).val+decodeBits (eval x (realizeTerm b)).val).bits := by
  let u:=eval x (realizeTerm a)
  let v:=eval x (realizeTerm b)
  have he:(args ![decodeBits u.val,decodeBits v.val])=(fun j=>eval x (realizeTerm (![a,b] j))) := by
    funext j
    cases j using Fin.cases with
    | zero=>exact Subtype.ext (decode_canon_bits _ u.property)
    | succ j=>
      have hj:j=0:=Fin.eq_zero j
      subst j
      exact Subtype.ext (decode_canon_bits _ v.property)
  have h:=add_rep (![decodeBits u.val,decodeBits v.val])
  rw [he] at h
  exact h

abbrev Arg := BitsArg 2
abbrev SC := StepCtx Arg
abbrev BC := prepend SC
def highBit : BFormula BC :=
  .ex (.sizeVar 4) (.and (bEq (cplus (cplus (.var 0) (.var 3)) oT) (clen (.var 5)))
    (bBit (.var 0) (.var 5)))
def doubled : CTerm 5 BC .str := plusTerm (.var 1) (.var 1)
def stepForm : BFormula BC :=
  .or (.and highBit (bBit (.var 0) (plusTerm doubled (.var 3))))
      (.and (.neg highBit) (bBit (.var 0) doubled))
def stepCap : Base SC := .add (.sizeVar 2) (.sizeVar 3)
def stepCode : Code 4 SC .str := bcomp stepForm stepCap
def baseCode : Code 2 Arg .str := bcomp (.atom .falsum) .zero
def recCap : Base (prepend Arg) := .add (.sizeVar 1) (.sizeVar 2)
def recCode : Code 3 (prepend Arg) .str := .recursion baseCode stepCode recCap
def run (a b i:Nat):Car Ty.str := (realizeCode recCode).run (extend i (args ![a,b]))

theorem high_exact (a b i j:Nat)(s:Car Ty.str)(hi:i<b.size):
    bsat (extend j (extendSort Ty.str s (extend i (args ![a,b])))) highBit ↔
      rawBit (b.size-i-1) b.bits := by
  simp only [highBit,bsat,bEq_sat,bBit_sat]
  change (∃ z < b.bits.length,z+i+1=b.bits.length ∧ rawBit z b.bits) ↔ _
  simp only [Nat.size_eq_bits_len]
  constructor
  · rintro ⟨z,hz,he,hb⟩
    have hz':z=b.size-i-1:=by omega
    simpa [hz'] using hb
  · intro h
    exact ⟨b.size-i-1,by omega,by omega,h⟩

theorem step_exact (a b i j v:Nat)(hi:i<b.size) :
    rawBit j ((realizeCode stepCode).run (extendSort Ty.str (args ![v] 0) (extend i (args ![a,b])))).val ↔
      j<a.size+b.size ∧ rawBit j (if rawBit (b.size-i-1) b.bits then 2*v+a else 2*v).bits := by
  classical
  rw [stepCode,bcomp_bit]
  simp only [stepForm,bsat_or,bsat,high_exact _ _ _ _ _ hi,bBit_sat,plusTerm_exact,doubled,decode_bits]
  change (j<a.bits.length+b.bits.length ∧
    ((rawBit (b.size-i-1) b.bits ∧ rawBit j (decodeBits v.bits+decodeBits v.bits+decodeBits a.bits).bits) ∨
      (¬rawBit (b.size-i-1) b.bits ∧ rawBit j (decodeBits v.bits+decodeBits v.bits).bits))) ↔ _
  simp only [decode_bits,Nat.size_eq_bits_len]
  rw [show v+v=2*v by omega]
  by_cases h:rawBit (b.size-i-1) b.bits <;> simp [h]

theorem shift_horner (b i:Nat)(hi:i<b.size):
    msp b (b.size-(i+1))=2*msp b (b.size-i)+(if rawBit (b.size-i-1) b.bits then 1 else 0) := by
  classical
  have h:b.size-i=(b.size-(i+1))+1:=by omega
  rw [h,msp_succ,ATG.BinaryPVGrammarBits.rawBit_numeric]
  have e:b.size-i-1=b.size-(i+1):=by omega
  simp only [Nat.add_sub_cancel]
  by_cases hb:msp b (b.size-(i+1))%2=1 <;> simp [hb] <;> omega

theorem run_exact (a b i:Nat)(hi:i≤b.size):
    (run a b i).val=(a*msp b (b.size-i)).bits := by
  induction i with
  | zero=>
    change ((realizeCode baseCode).run (args ![a,b])).val=_
    have h:msp b b.size=0:=Nat.div_eq_of_lt (Nat.lt_size_self _)
    simp only [Nat.sub_zero,h,Nat.mul_zero]
    apply canon_ext ((realizeCode baseCode).run _).property (bits_canon 0)
    intro j
    rw [baseCode,bcomp_bit]
    simp [bsat,rawBit,Base.op,bconst]
  | succ i ih=>
    have hi':i<b.size:=by omega
    have he:=eq82 (realizeCode baseCode) (callH (realizeCode stepCode)) recCap.op (args ![a,b]) i
    change run a b (i+1)=truncate ((realizeCode stepCode).run (extendSort Ty.str (run a b i) (extend i (args ![a,b])))) (a.bits.length+b.bits.length) at he
    have hb:((realizeCode stepCode).run (extendSort Ty.str (run a b i) (extend i (args ![a,b])))).val.length≤a.bits.length+b.bits.length := bcomp_length _ _ _
    rw [he,trunc_identity _ _ hb]
    have hv:run a b i=args ![a*msp b (b.size-i)] 0:=Subtype.ext (ih (by omega))
    rw [hv]
    apply canon_ext ((realizeCode stepCode).run _).property (bits_canon _)
    intro j
    rw [step_exact _ _ _ _ _ hi']
    have hh:(if rawBit (b.size-i-1) b.bits then 2*(a*msp b (b.size-i))+a else 2*(a*msp b (b.size-i))) =
        a*(2*msp b (b.size-i)+(if rawBit (b.size-i-1) b.bits then 1 else 0)) := by
      classical
      by_cases h:rawBit (b.size-i-1) b.bits <;> simp [h,Nat.mul_add] <;> ac_rfl
    rw [hh,←shift_horner _ _ hi']
    constructor
    · exact And.right
    · intro h
      refine ⟨?_,h⟩
      have hh:=rawBit_lt h
      rw [Nat.size_eq_bits_len] at hh
      have hb:msp b (b.size-(i+1))≤b:=Nat.div_le_self _ _
      exact hh.trans_le ((size_mul_bound _ _).trans (Nat.add_le_add_left (Nat.size_le_size hb) _))

def recTerm {k:Nat}{ctx:Fin k→Ty}(a b:CTerm k ctx .str):CTerm k ctx .str :=
  .app recCode (fun j=>Fin.cases (clen b) (fun j=>![a,b] j) j)

theorem recTerm_exact {k:Nat}{ctx:Fin k→Ty}(x:Env ctx)(a b:CTerm k ctx .str):
    eval x (realizeTerm (recTerm a b)) =
    run (decodeBits (eval x (realizeTerm a)).val) (decodeBits (eval x (realizeTerm b)).val) (eval x (realizeTerm b)).val.length := by
  change (realizeCode recCode).run _=(realizeCode recCode).run _
  congr 1
  funext j
  cases j using Fin.cases with
  | zero=>rfl
  | succ j=>
    cases j using Fin.cases with
    | zero=>exact Subtype.ext (decode_canon_bits _ (eval x (realizeTerm a)).property).symm
    | succ j=>
      have hj:j=0:=Fin.eq_zero j
      subst j
      exact Subtype.ext (decode_canon_bits _ (eval x (realizeTerm b)).property).symm

def mulCode : Code 2 Arg .str := bcomp (bBit (.var 0) (recTerm (.var 1) (.var 2))) (.add (.sizeVar 0) (.sizeVar 1))
theorem mul_rep : Rep .mul mulCode := by
  intro x
  apply canon_ext ((realizeCode mulCode).run _).property (bits_canon _)
  intro j
  rw [mulCode,bcomp_bit,bBit_sat,recTerm_exact]
  change (j<(x 0).bits.length+(x 1).bits.length ∧ rawBit j (run (decodeBits (x 0).bits) (decodeBits (x 1).bits) (x 1).bits.length).val) ↔ rawBit j (x 0*x 1).bits
  simp only [decode_bits,Nat.size_eq_bits_len]
  rw [run_exact _ _ _ (Nat.le_refl _)]
  simp only [Nat.sub_self,msp,Nat.pow_zero,Nat.div_one]
  exact ⟨And.right,fun h=>⟨(rawBit_lt h).trans_le (by simpa only [Nat.size_eq_bits_len] using size_mul_bound (x 0) (x 1)),h⟩⟩
#print axioms plusTerm_exact
#print axioms high_exact
#print axioms step_exact
#print axioms shift_horner
#print axioms run_exact
#print axioms recTerm_exact
#print axioms mul_rep
end
end ATG.PaperII.BinaryCNMul1071
