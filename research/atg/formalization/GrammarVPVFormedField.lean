import GrammarVPVBoundedCompiler

/-! Concrete intrinsic CN limited-recursion field reader. Unary strings
store saturated prefix values, never exponential-size numerals. -/
namespace ATG.GrammarVPVFormedField
open ATG.GrammarVPVSorted ATG.GrammarVPVNamed ATG.GrammarVPVSchemes
open ATG.GrammarVPVLanguage ATG.GrammarVPVFormation ATG.GrammarVPVFormedPower
open ATG.GrammarVPVBoundedCompiler ATG.GrammarVPVAxiomSchemas
open ATG.CanonicalStrings ATG.NonstandardStrings ATG.GrammarField
noncomputable section

abbrev Arg : Fin 3→Ty := ![Ty.num,Ty.num,Ty.str]
abbrev Step := StepCtx Arg
abbrev Bit := prepend Step

def initial : Code 3 Arg Ty.str := .comp .falsum .zero

-- Bit: z,previous,y,offset,cap,G.
def dbl : CTerm 6 Bit Ty.num := cplus (clen (.var 1)) (clen (.var 1))
def pBit : CMatrix 6 Bit := .bit (cplus (.var 3) (.var 2)) (.var 5)
def pred : CMatrix 6 Bit :=
  cneg (cand (cneg (clt (.var 0) dbl))
    (cneg (cand pBit (.equal (.var 0) dbl))))

def next : Code 5 Step Ty.str := .comp pred (.sizeVar 3)
def reader : Code 4 (prepend Arg) Ty.str := .recursion initial next (.sizeVar 2)

def args (o cap : Nat) (G : Str) : Env Arg :=
  fun j=>by
    refine Fin.cases ?_ (fun i=>?_) j
    · exact o
    · refine Fin.cases ?_ (fun i=>?_) i
      · exact cap
      · refine Fin.cases ?_ (fun j=>Fin.elim0 j) i
        exact G

def read (o cap : Nat) (G : Str) (y : Nat) : Str :=
  (realizeCode reader).run (extend y (args o cap G))

theorem pred_value (o cap : Nat) (G prev : Str) (y z : Nat) :
    satisfies (extend z (extendSort Ty.str prev (extend y (args o cap G)))) (realizeMatrix pred) ↔
      z<2*prev.val.length+digit (G.val[o+y]?.getD false) := by
  rw [pred,sat_neg,sat_and,sat_neg,sat_neg,sat_lt,sat_and]
  simp only [pBit,realizeMatrix,ATG.GrammarVPVBase.eval_bit,satisfies]
  change (¬(¬z<prev.val.length+prev.val.length ∧
    ¬(rawBit (o+y) G.val ∧ z=prev.val.length+prev.val.length))) ↔ _
  unfold rawBit digit
  cases h : G.val[o+y]?.getD false <;> simp_all <;> omega

theorem next_bit (o cap : Nat) (G prev : Str) (y z : Nat) :
    rawBit z ((realizeCode next).run (extendSort Ty.str prev (extend y (args o cap G)))).val ↔
      z<min cap (2*prev.val.length+digit (G.val[o+y]?.getD false)) := by
  change rawBit z ((comp (predicate (realizeMatrix pred)) (Base.sizeVar 3).op).run
    (extendSort Ty.str prev (extend y (args o cap G)))).val ↔ _
  rw [eq537]
  change z<cap ∧ satisfies (extend z (extendSort Ty.str prev (extend y (args o cap G)))) (realizeMatrix pred) ↔ _
  rw [pred_value]
  exact Nat.lt_min.symm

theorem canonical_prefix_length (X : Str) (n : Nat)
    (h : ∀ z,rawBit z X.val ↔ z<n) : X.val.length=n := by
  apply Nat.le_antisymm
  · by_cases h0 : X.val=[]
    · simp [h0]
    · have hlast:= last_bit_of_canon X.val X.property h0
      have hlen : X.val.length-1<n := (h _).mp hlast
      have hn : 0<X.val.length := List.length_pos_iff.mpr h0
      omega
  · by_contra hn
    have hb := (h X.val.length).mpr (by omega)
    exact (Nat.lt_irrefl _ (rawBit_lt hb))

theorem next_length (o cap : Nat) (G prev : Str) (y : Nat) :
    ((realizeCode next).run (extendSort Ty.str prev (extend y (args o cap G)))).val.length=
      min cap (2*prev.val.length+digit (G.val[o+y]?.getD false)) :=
  canonical_prefix_length _ _ (next_bit o cap G prev y)

theorem truncate_id (s : Str) (t : Nat) (h : s.val.length≤t) : truncate s t=s := by
  apply Subtype.ext
  change trim (s.val.take t)=s.val
  rw [List.take_of_length_le h,trim_of_canon _ s.property]

theorem read_zero (o cap : Nat) (G : Str) : (read o cap G 0).val.length=0 := by
  change ((realizeCode initial).run (args o cap G)).val.length=0
  change (bits 0 (fun _=>False)).val.length=0
  exact Nat.eq_zero_of_le_zero (bits_length 0 (fun _=>False))

theorem read_step (o cap : Nat) (G : Str) (y : Nat) :
    (read o cap G (y+1)).val.length=
      min cap (2*(read o cap G y).val.length+digit (G.val[o+y]?.getD false)) := by
  have he:=eq82 (realizeCode initial) (callH (realizeCode next))
    (Base.sizeVar 2).op (args o cap G) y
  change read o cap G (y+1)=truncate
      ((realizeCode next).run (extendSort Ty.str (read o cap G y) (extend y (args o cap G)))) cap at he
  rw [he,truncate_id _ _ (by rw [next_length]; exact Nat.min_le_left _ _),next_length]

theorem saturated_step (cap a b : Nat) :
    min cap (2*min cap a+b)=min cap (2*a+b) := by
  by_cases h : a≤cap
  · rw [Nat.min_eq_right h]
  · rw [Nat.min_eq_left (by omega : cap≤a)]
    have h1 : cap≤2*cap+b := by omega
    have h2 : cap≤2*a+b := by omega
    rw [Nat.min_eq_left h1,Nat.min_eq_left h2]

theorem read_correct (o cap : Nat) (G : Str) (y : Nat) (h : o+y≤G.val.length) :
    (read o cap G y).val.length=min cap (pval G.val o y) := by
  induction y with
  | zero=>rw [read_zero,prefix_zero];simp
  | succ y ih=>
    rw [read_step,ih (by omega),saturated_step,prefix_step _ _ _ (by omega)]

theorem read_overflow_iff (o cap : Nat) (G : Str) (y : Nat) (h : o+y≤G.val.length) :
    (read o cap G y).val.length<cap ↔ pval G.val o y<cap := by
  rw [read_correct _ _ _ _ h]
  omega

theorem read_exact_of_below (o cap : Nat) (G : Str) (y : Nat) (h : o+y≤G.val.length)
    (hb : (read o cap G y).val.length<cap) :
    (read o cap G y).val.length=pval G.val o y := by
  rw [read_correct _ _ _ _ h]
  exact Nat.min_eq_right (Nat.le_of_lt ((read_overflow_iff _ _ _ _ h).mp hb))

#print axioms pred_value
#print axioms next_bit
#print axioms canonical_prefix_length
#print axioms next_length
#print axioms truncate_id
#print axioms read_zero
#print axioms read_step
#print axioms saturated_step
#print axioms read_correct
#print axioms read_overflow_iff
#print axioms read_exact_of_below
end
end ATG.GrammarVPVFormedField
