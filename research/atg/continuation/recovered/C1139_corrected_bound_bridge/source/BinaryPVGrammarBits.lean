import BinaryPVDefiningAxioms
import GrammarClosedTree

/-! Exact numeric bridge needed by the binary presentation of literal
grammar records: every unary-sized number is a binary code length;
every canonical string is an actual binary number. The bit predicate
is a genuinely formed PV notation-recursion code, not an opaque oracle. -/
namespace ATG.BinaryPVGrammarBits
open ATG.BinaryPVCut ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms
open ATG.NonstandardArithmetic ATG.NonstandardStrings ATG.CanonicalStrings Filter
noncomputable section
set_option maxHeartbeats 1000000

def lengthOf (b:BNum):canonicalCut.Num:=⟨sizeM b.val,b.property⟩

theorem lengthOf_exact (b:BNum):canonicalCut.length (toStr b)=lengthOf b:=by
  apply Subtype.ext
  exact bitsM_len b.val

theorem lengthOf_surjective:Function.Surjective lengthOf:=by
  intro a
  obtain ⟨f,hf⟩:=exists_seq a.val
  let w:Nat→List Bool:=fun i=>List.replicate (f i) true
  have hc:∀i,Canon (w i):=by
    intro i
    cases h:f i with
    | zero=>simp [w,h,Canon]
    | succ n=>
      right
      change (List.replicate (f i) true).getLast?=some true
      rw [h]
      clear h
      induction n with
      | zero=>rfl
      | succ n ih=>simpa [List.replicate_succ] using ih
  let g:Nat→Nat:=fun i=>decodeBits (w i)
  have he:∀ i,(g i).size=f i:=by
    intro i
    rw [←Nat.size_eq_bits_len,show (g i).bits=w i from decode_canon_bits _ (hc i)]
    simp [w]
  have hr:Retained g:=by
    unfold Retained
    rw [show (fun i=>(g i).size)=f from funext he,hf]
    exact a.property
  refine ⟨ofRetained g hr,Subtype.ext ?_⟩
  change sizeM (ofSeq g)=a.val
  rw [sizeM_seq,show (fun i=>(g i).size)=f from funext he,hf]

def magnitude (a:canonicalCut.Num):BNum:=
  ⟨a.val,by
    obtain ⟨f,hf⟩:=exists_seq a.val
    rw [←hf,sizeM_seq]
    apply poly_initial (hf ▸ a.property)
    exact (leM_seq _ _).mpr (Filter.Eventually.of_forall fun i=>size_self_le _)⟩

def lsbCode : Code 1 :=
  .notation .zero (.compose z) (.compose one) (.compose one)

theorem lsb_exact (a:Nat) : evalCode lsbCode (fun _=>a)=a%2:=by
  unfold lsbCode
  rw [evalCode]
  rw [recValue]
  by_cases h:a=0
  · subst a
    simp [dif_pos,capValue,z,one,succ,evalCode,evalTerm]
  · simp only [dif_neg h]
    by_cases h2:a%2=0
    · simp [h2,capValue,z,one,succ,evalCode,evalTerm]
    · have he:a%2=1:=by omega
      simp [h2,he,capValue,z,one,succ,evalCode,evalTerm]

def bitCode : Code 2:=.compose (.app lsbCode (fun _=>ms (.var 0) (.var 1)))

theorem bitCode_exact (a j:Nat):evalCode bitCode ![a,j]=(msp a j)%2:=by
  change evalCode lsbCode (fun _=>msp a j)=_
  exact lsb_exact _

theorem rawBit_numeric (a j:Nat):rawBit j a.bits ↔ msp a j%2=1:=by
  induction a using Nat.binaryRec' generalizing j with
  | zero=>simp [rawBit,msp]
  | bit b a hn ih=>
    rw [Nat.bits_append_bit _ _ hn]
    cases j with
    | zero=>
      rw [Nat.bit_val]
      cases b <;> simp [rawBit,msp] <;> omega
    | succ j=>
      have h:msp (Nat.bit b a) (j+1)=msp a j:=by
        unfold msp
        rw [pow_succ,Nat.mul_comm (2^j) 2,←Nat.div_div_eq_div_mul,←Nat.div2_val,Nat.div2_bit]
      rw [h]
      clear h
      exact ih j

theorem bitCode_cut_exact (a:BNum)(j:canonicalCut.Num):
    (cutCode bitCode ![a,magnitude j]).val=standard 1 ↔ canonicalCut.bit j (toStr a):=by
  let f:=rep a.val
  let g:=rep j.val
  have hf:Retained f:=retained_rep a
  have hg:Retained g:=retained_rep (magnitude j)
  have ha:a=ofRetained f hf:=Subtype.ext (rep_exact _).symm
  have hj:magnitude j=ofRetained g hg:=Subtype.ext (rep_exact _).symm
  let env:Fin 2→Nat→Nat:=![f,g]
  have hen:∀k,Retained (env k):=by
    intro k
    cases k using Fin.cases
    · exact hf
    · rename_i k
      have hk:k=0:=Fin.eq_zero k
      subst k;exact hg
  have he:![a,magnitude j]=(fun k=>ofRetained (env k) (hen k)):=by
    funext k
    cases k using Fin.cases
    · exact ha
    · rename_i k
      have hk:k=0:=Fin.eq_zero k
      subst k;exact hj
  rw [he,cutCode_seq,show standard 1=ofSeq (fun _=>1) by rfl,seq_eq]
  change (∀ᶠ i in (U:Filter Nat),evalCode bitCode ![f i,g i]=1) ↔ Bit j.val (bitsM a.val)
  rw [show j.val=ofSeq g from (rep_exact _).symm,show a.val=ofSeq f from (rep_exact _).symm,bitsM_seq]
  change _↔∀ᶠ i in (U:Filter Nat),rawBit (g i) (f i).bits
  exact Filter.eventually_congr (Filter.Eventually.of_forall fun i=>by rw [bitCode_exact,rawBit_numeric])

#print axioms lengthOf_exact
#print axioms lengthOf_surjective
#print axioms lsb_exact
#print axioms bitCode_exact
#print axioms rawBit_numeric
#print axioms bitCode_cut_exact
end
end ATG.BinaryPVGrammarBits
