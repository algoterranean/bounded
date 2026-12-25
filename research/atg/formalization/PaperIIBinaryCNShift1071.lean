import BinaryPVGrammarBits
import GrammarVPVFormedPower

namespace ATG.PaperII.BinaryCNShift1071
open ATG.BinaryPVCut ATG.BinaryPVGrammarBits
open ATG.GrammarVPVSorted ATG.GrammarVPVSchemes ATG.GrammarVPVFormation
open ATG.GrammarVPVFormedPower ATG.GrammarVPVLanguage ATG.GrammarVPVAxiomSchemas
open ATG.CanonicalStrings ATG.NonstandardStrings
open ATG.GrammarVPVBase
noncomputable section
set_option maxHeartbeats 1000000

def str (a:Nat):Car Ty.str:=⟨a.bits,bits_canon a⟩
def NN : Fin 2→Ty := fun _=>.num

def subCode : Code 2 NN .num :=
  .mini (.le (.var 1) (cplus (.var 0) (.var 2))) (.sizeVar 0)

theorem sub_exact (a b:Nat): (realizeCode subCode).run ![a,b]=a-b := by
  simp only [subCode,realizeCode,boundedMin,predicate,Base.op,bvar,realizeMatrix,eval_le,cplus,realizeTerm,eval,addOp,badd,bvar,extend,NN,size]
  change least a (fun z=>a≤z+b)=a-b
  let z := least a (fun z=>a≤z+b)
  have hz := least_spec a (fun z=>a≤z+b) (a-b)
  have h₀ : a-b≤z := by
    by_cases h:z=a
    · omega
    · have hh:=hz.2.1 (by omega)
      omega
  have h₁ : z≤a-b := by
    by_contra h
    exact hz.2.2 (by omega) (by omega)
  omega

def Mix : Fin 2→Ty := Fin.cases .num (fun _=>.str)

def dropCode : Code 2 Mix .str :=
  .comp (.bit (cplus (.var 0) (.var 1)) (.var 2)) (.sizeVar 1)

theorem drop_exact (k a:Nat) :
    ((realizeCode dropCode).run (extend k (fun _=>str a))).val=(a/2^k).bits := by
  apply canon_ext (by exact ((realizeCode dropCode).run _).property) (bits_canon _)
  intro j
  simp only [dropCode,realizeCode,comp,predicate,Base.op,bvar,realizeMatrix,eval_bit,cplus,realizeTerm,eval,addOp,badd,bvar,extend,Mix,size,str]
  change rawBit j (bits a.bits.length (fun p=>rawBit (p+k) a.bits)).val ↔ rawBit j (a/2^k).bits
  rw [bits_spec,rawBit_numeric,rawBit_numeric]
  have hdiv : msp (a/2^k) j=msp a (j+k) := by
    simp only [msp,Nat.div_div_eq_div_mul,←Nat.pow_add]
    rw [Nat.add_comm k j]
  rw [hdiv]
  constructor
  · exact And.right
  · intro h
    refine ⟨?_,h⟩
    by_contra hh
    have ha : a<2^(j+k) := (Nat.lt_size_self a).trans_le (Nat.pow_le_pow_right (by decide) (by rw [←Nat.size_eq_bits_len];omega))
    simp [msp,Nat.div_eq_of_lt ha] at h

#print axioms sub_exact
#print axioms drop_exact
end
end ATG.PaperII.BinaryCNShift1071
