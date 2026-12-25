import BinaryPVSortedMin
import BinaryPVRecursion1070
import GrammarVPVFormedRawCYK

/-! Intrinsic translation of every finite CN formed function, term and
open matrix into actual bounded binary notation recursion. Numeric
parameters are length-encoded; strings are ordinary canonical bits. -/
namespace ATG.BinaryPVCNCompiler
open ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVCut ATG.BinaryPVIteration
open ATG.BinaryPVCompare ATG.BinaryPVSelect ATG.BinaryPVNamedPower ATG.BinaryPVGrammarBits
open ATG.BinaryPVSortedRep ATG.BinaryPVSortedMin ATG.BinaryPVSortedComprehension
open ATG.GrammarVPVSorted ATG.GrammarVPVSchemes
open ATG.CanonicalStrings ATG.NonstandardStrings
open ATG.BinaryPVRecursion1070
noncomputable section
local instance (P:Prop):Decidable P:=Classical.propDecidable P
set_option maxHeartbeats 2000000

abbrev SC:=ATG.GrammarVPVFormation.Code
abbrev ST:=ATG.GrammarVPVFormation.CTerm
abbrev SM:=ATG.GrammarVPVFormation.CMatrix
open ATG.GrammarVPVFormation (realizeCode realizeTerm realizeMatrix)

def fsePred:Code 3:=.compose (notT (eqT (bitT (.var 1) (len (.var 0))) (bitT (.var 2) (len (.var 0)))))
def fseCode:Code 2:=minCode fsePred (arg:=fun _=>Ty.str) (.sizeVar 0)

def boolNum (p:Prop):Nat:=(@decide p (Classical.propDecidable _)).toNat

theorem boolNum_if (p:Prop):boolNum p=if p then 1 else 0:=by by_cases h:p <;>simp [boolNum,h]
theorem boolNum_true (p:Prop):boolNum p=1↔p:=by rw [boolNum_if];split <;>simp_all
theorem boolNum_false (p:Prop):boolNum p=0↔¬p:=by rw [boolNum_if];split <;>simp_all
theorem boolNum_le (p:Prop):boolNum p≤1:=by rw [boolNum_if];split <;>omega

theorem raw_bit_bool (a j:Nat):evalCode bitCode ![a,j]=boolNum (rawBit j a.bits):=by
  rw [bitCode_exact,boolNum_if]
  by_cases h:rawBit j a.bits
  · rw [if_pos h];exact (rawBit_numeric a j).mp h
  · rw [if_neg h]
    have hn:msp a j%2≠1:=fun he=>h ((rawBit_numeric a j).mpr he)
    omega

theorem fsePred_exact :
    PredicateRep fsePred (arg:=fun _=>Ty.str)
      (fun j x=>¬(rawBit j (x 0).val↔rawBit j (x 1).val)):=by
  intro y x
  change evalCode notCode (fun _=>evalCode eqCode
    (fun i=>evalTerm (![bitT (.var 1) (len (.var 0)),bitT (.var 2) (len (.var 0))] i) (push y x)))=_
  rw [eval_vec2]
  change evalCode notCode (fun _=>evalCode eqCode ![evalCode bitCode ![x 0,y.size],evalCode bitCode ![x 1,y.size]])=_
  rw [eq_exact,raw_bit_bool,raw_bit_bool,not_exact]
  change _=boolNum (¬(rawBit y.size (x 0).bits↔rawBit y.size (x 1).bits))
  by_cases ha:rawBit y.size (x 0).bits <;>by_cases hb:rawBit y.size (x 1).bits <;>simp [ha,hb,boolNum]

theorem fse_rep:Rep fseCode fSE:=min_rep _ _ fsePred_exact _

def eqBySort {n:Nat}(s:Ty)(a b:Term n):Term n:=
  match s with
  | .num=>eqT (len a) (len b)
  | .str=>eqT a b

mutual
def compileCode : {n:Nat}→{arg:Fin n→Ty}→{s:Ty}→SC n arg s→Code n
  | _,_,_,.zero=>.compose z
  | _,_,_,.one=>.compose one
  | _,_,_,.plus=>clockAdd
  | _,_,_,.times=>clockMul
  | _,_,_,.len=>.compose (.var 0)
  | _,_,_,.pd=>.compose (ms (.var 0) one)
  | _,_,_,.fSE=>fseCode
  | _,_,_,.comp p t=>compCode (.compose (compileMatrix p)) t
  | _,_,_,.mini p t=>minCode (.compose (compileMatrix p)) t
  | _,_,_,.recursion g h t=>recProgram (compileCode g) (compileCode h) t (max (realizeCode g).exponent t.op.exponent)
def compileTerm : {n:Nat}→{arg:Fin n→Ty}→{s:Ty}→ATG.GrammarVPVFormation.CTerm n arg s→Term n
  | _,_,_,@ATG.GrammarVPVFormation.CTerm.var k ctx j=>.var j
  | _,_,_,.app f t=>.app (compileCode f) (fun j=>compileTerm (t j))
def compileMatrix : {n:Nat}→{arg:Fin n→Ty}→SM n arg→Term n
  | _,_,.falsum=>z
  | _,_,@ATG.GrammarVPVFormation.CMatrix.equal _ _ s a b=>eqBySort s (compileTerm a) (compileTerm b)
  | _,_,.le a b=>leT (len (compileTerm a)) (len (compileTerm b))
  | _,_,.bit a b=>bitT (compileTerm b) (len (compileTerm a))
  | _,_,.impl a b=>impT (compileMatrix a) (compileMatrix b)
end

theorem eq_sort_exact {n:Nat}(s:Ty)(a b:Term n)(x:Args n):
    evalTerm (eqBySort s a b) x=boolNum (decode s (evalTerm a x)=decode s (evalTerm b x)):=by
  cases s with
  | num=>
    change evalCode eqCode (fun j=>evalTerm (![len a,len b] j) x)=_
    rw [eval_vec2,eq_exact,boolNum_if]
    have he:(evalTerm (len a) x=evalTerm (len b) x)↔(decode Ty.num (evalTerm a x)=decode Ty.num (evalTerm b x)):=Iff.rfl
    by_cases h:evalTerm (len a) x=evalTerm (len b) x
    · simp [h,he.mp h]
    · rw [if_neg h,if_neg (fun hh=>h (he.mpr hh))]
  | str=>
    change evalCode eqCode (fun j=>evalTerm (![a,b] j) x)=_
    rw [eval_vec2,eq_exact,boolNum_if]
    have he:(evalTerm a x=evalTerm b x)↔decode Ty.str (evalTerm a x)=decode Ty.str (evalTerm b x):=by
      constructor
      · intro h;rw [h]
      · intro h
        have hh:=congrArg (fun s:Car Ty.str=>decodeBits s.val) h
        change decodeBits (evalTerm a x).bits=decodeBits (evalTerm b x).bits at hh
        rwa [decode_bits,decode_bits] at hh
    by_cases h:evalTerm a x=evalTerm b x
    · simp [h,he.mp h]
    · rw [if_neg h,if_neg (fun hh=>h (he.mpr hh))]

theorem decoded_push {n:Nat}{arg:Fin n→Ty}(y:Nat)(x:Args n):
    decodeEnv (prepend arg) (push y x)=ATG.GrammarVPVSchemes.extend y.size (decodeEnv arg x):=by
  funext j;cases j using Fin.cases <;>rfl

mutual
theorem compileCode_rep : {n:Nat}→{arg:Fin n→Ty}→{s:Ty}→(c:SC n arg s)→Rep (compileCode c) (realizeCode c)
  | _,_,_,.zero=>fun _=>Nat.size_zero
  | _,_,_,.one=>fun _=>Nat.size_one
  | _,_,_,.plus=>by
    intro x;change (evalCode clockAdd x).size=(x 0).size+(x 1).size
    have h:x= ![x 0,x 1]:=by funext j;cases j using Fin.cases with
      | zero=>rfl
      | succ j=>rw [Fin.eq_zero j];rfl
    rw [h];exact clockAdd_exact _ _
  | _,_,_,.times=>by
    intro x;change (evalCode clockMul x).size=(x 0).size*(x 1).size
    have h:x= ![x 0,x 1]:=by funext j;cases j using Fin.cases with
      | zero=>rfl
      | succ j=>rw [Fin.eq_zero j];rfl
    rw [h];exact clockMul_exact _ _
  | _,_,_,.len=>fun x=>(Nat.size_eq_bits_len (x 0)).symm
  | _,_,_,.pd=>by
    intro x
    change ((x 0)/2).size=(x 0).size-1
    by_cases h:x 0=0
    · rw [h];simp
    · have he:=size_half (x 0) h
      simp only [msp,pow_one] at he;omega
  | _,_,_,.fSE=>fse_rep
  | _,_,_,.comp p t=>by
    apply comp_rep
    intro y x
    change evalTerm (compileMatrix p) (push y x)=_
    rw [compileMatrix_rep,decoded_push];rfl
  | _,_,_,.mini p t=>by
    apply min_rep
    intro y x
    change evalTerm (compileMatrix p) (push y x)=_
    rw [compileMatrix_rep,decoded_push];rfl
  | _,_,_,.recursion g h t=>rec_rep _ _ _ _ (compileCode_rep g) (compileCode_rep h) t
theorem compileTerm_rep : {n:Nat}→{arg:Fin n→Ty}→{s:Ty}→(t:ATG.GrammarVPVFormation.CTerm n arg s)→(x:Args n)→
    decode s (evalTerm (compileTerm t) x)=eval (decodeEnv arg x) (realizeTerm t)
  | _,_,_,@ATG.GrammarVPVFormation.CTerm.var k ctx j,_=>rfl
  | _,_,_,.app f ts,x=>by
    change decode _ (evalCode (compileCode f) (fun j=>evalTerm (compileTerm (ts j)) x))=_
    rw [compileCode_rep f]
    change (realizeCode f).run _=(realizeCode f).run _
    congr 1
    funext j
    exact compileTerm_rep (ts j) x
theorem compileMatrix_rep : {n:Nat}→{arg:Fin n→Ty}→(p:SM n arg)→(x:Args n)→
    evalTerm (compileMatrix p) x=boolNum (satisfies (decodeEnv arg x) (realizeMatrix p))
  | _,_,.falsum,_=>by simp [compileMatrix,realizeMatrix,satisfies,boolNum,z,evalTerm,evalCode]
  | _,_,@ATG.GrammarVPVFormation.CMatrix.equal _ _ s a b,x=>by
    change evalTerm (eqBySort s (compileTerm a) (compileTerm b)) x=_
    rw [eq_sort_exact,compileTerm_rep,compileTerm_rep]
    rfl
  | _,_,.le a b,x=>by
    change evalCode leCode (fun j=>evalTerm (![len (compileTerm a),len (compileTerm b)] j) x)=_
    rw [eval_vec2,le_exact]
    have he:(evalTerm (len (compileTerm a)) x≤evalTerm (len (compileTerm b)) x)↔
      satisfies (decodeEnv _ x) (realizeMatrix (.le a b)):=by
      change decode Ty.num (evalTerm (compileTerm a) x)≤decode Ty.num (evalTerm (compileTerm b) x)↔_
      rw [compileTerm_rep,compileTerm_rep]
      exact (ATG.GrammarVPVBase.eval_le _ _ _).symm
    rw [boolNum_if]
    by_cases h:evalTerm (len (compileTerm a)) x≤evalTerm (len (compileTerm b)) x
    · simp [h,he.mp h]
    · rw [if_neg h,if_neg (fun hh=>h (he.mpr hh))]
  | _,_,.bit a b,x=>by
    change evalCode bitCode (fun j=>evalTerm (![compileTerm b,len (compileTerm a)] j) x)=_
    rw [eval_vec2,raw_bit_bool]
    change boolNum (rawBit (decode Ty.num (evalTerm (compileTerm a) x)) (decode Ty.str (evalTerm (compileTerm b) x)).val)=_
    rw [compileTerm_rep,compileTerm_rep]
    exact congrArg boolNum (propext (ATG.GrammarVPVBase.eval_bit _ _ _).symm)
  | _,_,.impl a b,x=>by
    change evalCode nzCode (fun _=>evalCode notCode (fun _=>evalTerm (compileMatrix a) x)+evalTerm (compileMatrix b) x)=_
    rw [nz_exact,not_exact,compileMatrix_rep,compileMatrix_rep]
    change _=boolNum (satisfies (decodeEnv _ x) (realizeMatrix a)→satisfies (decodeEnv _ x) (realizeMatrix b))
    by_cases ha:satisfies (decodeEnv _ x) (realizeMatrix a) <;>
      by_cases hb:satisfies (decodeEnv _ x) (realizeMatrix b) <;>simp [ha,hb,boolNum]
end

#print axioms boolNum_if
#print axioms boolNum_true
#print axioms boolNum_false
#print axioms boolNum_le
#print axioms raw_bit_bool
#print axioms fsePred_exact
#print axioms fse_rep
#print axioms eq_sort_exact
#print axioms decoded_push
#print axioms compileCode_rep
#print axioms compileTerm_rep
#print axioms compileMatrix_rep
end
end ATG.BinaryPVCNCompiler
