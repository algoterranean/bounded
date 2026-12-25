import BinaryPVComprehension
import GrammarVPVSchemes

/-! The actual packed intrinsic code returns exactly the binary encoding
of the CN bounded-comprehension operation on every standard input. -/
namespace ATG.BinaryPVComprehensionExact
open ATG.BinaryPVFormation ATG.BinaryPVCut ATG.BinaryPVComprehension
open ATG.CanonicalStrings ATG.NonstandardStrings ATG.GrammarVPVSchemes
noncomputable section
set_option maxHeartbeats 1000000

theorem decode_trim (l:List Bool):decodeBits (trim l)=decodeBits l:=by
  induction l with
  | nil=>rfl
  | cons a l ih=>
    cases h:trim l with
    | nil=>
      rw [h] at ih
      cases a <;> simp [trim,h,decodeBits] at ih ⊢ <;> omega
    | cons b r=>
      have he:trim (a::l)=a::b::r:=by simp [trim,h]
      rw [he]
      change 2*decodeBits (b::r)+a.toNat=2*decodeBits l+a.toNat
      rw [←h,ih]

theorem decode_append_bit (l:List Bool)(b:Bool):
    decodeBits (l++[b])=decodeBits l+b.toNat*2^l.length:=by
  induction l with
  | nil=>simp [decodeBits]
  | cons a l ih=>
    simp only [List.cons_append,decodeBits,ih,List.length_cons,pow_succ]
    rw [←Nat.mul_assoc]
    omega

theorem packed_list {n:Nat}(p:Code (n+1))(x:Args n)(hp:∀ j,evalCode p (push j x)≤1)(k:Nat):
    packed p x k=decodeBits (List.ofFn fun j:Fin k=>decide (evalCode p (push j.val x)=1)):=by
  induction k with
  | zero=>rfl
  | succ k ih=>
    rw [packed,List.ofFn_succ_last,decode_append_bit]
    simp only [List.length_ofFn]
    have he:(List.ofFn fun j:Fin k=>decide (evalCode p (push j.castSucc.val x)=1))=
      List.ofFn (fun j:Fin k=>decide (evalCode p (push j.val x)=1)):=rfl
    rw [he,←ih]
    change packed p x k+evalCode p (push k x)*2^k=
      packed p x k+(decide (evalCode p (push k x)=1)).toNat*2^k
    have hb:=hp k
    by_cases h:evalCode p (push k x)=1
    · simp [h]
    · have hz:evalCode p (push k x)=0:=by omega
      simp [hz]

theorem packed_comp_exact {n:Nat}(p:Code (n+1))(x:Args n)(hp:∀ j,evalCode p (push j x)≤1)(c:Nat):
    (evalCode (packedCode p) (push c x)).bits=
      (bits c.size (fun j=>evalCode p (push j x)=1)).val:=by
  rw [packed_exact p x hp,packed_list p x hp]
  unfold bits
  have he:(List.ofFn fun j:Fin c.size=>@decide (evalCode p (push j.val x)=1) (Classical.propDecidable _))=
      (List.ofFn fun j:Fin c.size=>decide (evalCode p (push j.val x)=1)):=by
    congr 1
    funext j
    exact congrArg (fun d : Decidable (evalCode p (push j.val x)=1)=>@decide _ d) (Subsingleton.elim _ _)
  change _=trim (List.ofFn fun j:Fin c.size=>@decide (evalCode p (push j.val x)=1) (Classical.propDecidable _))
  rw [he,←decode_trim]
  exact decode_canon_bits _ (trim_canon _)

theorem packed_bit_exact {n:Nat}(p:Code (n+1))(x:Args n)(hp:∀ j,evalCode p (push j x)≤1)(c j:Nat):
    rawBit j (evalCode (packedCode p) (push c x)).bits↔j<c.size∧evalCode p (push j x)=1:=by
  rw [packed_comp_exact p x hp,bits_spec]

#print axioms decode_trim
#print axioms decode_append_bit
#print axioms packed_list
#print axioms packed_comp_exact
#print axioms packed_bit_exact
end
end ATG.BinaryPVComprehensionExact
