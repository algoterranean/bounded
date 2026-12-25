import BinaryPVComprehensionExact
import BinaryPVGrammarBits
import GrammarVPVLiteralAxioms
set_option maxHeartbeats 700000
namespace ATG.BinaryPVTruncation1070
open BinaryPVFormation BinaryPVCut BinaryPVGrammarBits BinaryPVComprehension BinaryPVComprehensionExact
open ATG.CanonicalStrings ATG.NonstandardStrings ATG.GrammarVPVSchemes

def bitRead:Code 2:=.compose (.app bitCode ![.var 1,.var 0])

theorem bitRead_exact (j a:Nat):evalCode bitRead (push j (fun _=>a))=msp a j%2:=by
  change evalCode bitCode ![a,j]=_
  exact bitCode_exact _ _

theorem bitRead_bound (a j:Nat):evalCode bitRead (push j (fun _=>a))≤1:=by
  rw [bitRead_exact]
  omega

/-- Physically bounded low-bit truncation: the actual unary-length
clock supplies one recursion stage per retained bit. -/
def truncCode:Code 2:=packedCode bitRead

def asStr (a:Nat):ATG.GrammarVPVNamed.Str:=⟨a.bits,bits_canon a⟩

theorem trunc_exact (c a:Nat):
    asStr (evalCode truncCode ![c,a])=truncate (asStr a) c.size:=by
  apply Subtype.ext
  apply canon_ext (asStr _).property (truncate _ _).property
  intro j
  have he:![c,a]=push c (fun _=>a):=by
    funext k
    cases k using Fin.cases
    · rfl
    · rename_i k
      have hk:k=0:=Fin.eq_zero k
      subst k;rfl
  change rawBit j (evalCode truncCode ![c,a]).bits ↔ rawBit j (trim (a.bits.take c.size))
  rw [he,truncCode,packed_bit_exact bitRead (fun _=>a) (bitRead_bound a),bitRead_exact,←rawBit_numeric,trim_bit]
  unfold rawBit
  by_cases h:j<c.size
  · rw [List.getElem?_take_of_lt h];simp [h]
  · rw [List.getElem?_eq_none (by rw [List.length_take];omega : (a.bits.take c.size).length≤j)]
    simp [h]

theorem trunc_length (c a:Nat):(evalCode truncCode ![c,a]).size≤c.size:=by
  rw [←Nat.size_eq_bits_len,show (evalCode truncCode ![c,a]).bits=(asStr (evalCode truncCode ![c,a])).val by rfl,trunc_exact]
  exact truncate_length _ _

#print axioms trunc_exact
end ATG.BinaryPVTruncation1070
