import BinaryPVRawIteration

/-! Sorted CN comprehension: old numeric index is the length of the
actual notation predecessor. The binary output is the exact canonical
set of successful indices, with formed smash weights. -/
namespace ATG.BinaryPVSortedComprehension
open ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVIteration ATG.BinaryPVCut
open ATG.BinaryPVRawIteration ATG.BinaryPVSortedRep ATG.BinaryPVComprehensionExact
open ATG.GrammarVPVSorted ATG.GrammarVPVSchemes ATG.NonstandardStrings ATG.CanonicalStrings
noncomputable section
set_option maxHeartbeats 1200000

def compStep {n:Nat}(p:Code (n+1)):Code (n+2):=
  .compose (add (.var 0) (mul (.app p (fun j=>.var j.succ)) (sh (.var 1) one)))
def compRaw {n:Nat}(p:Code (n+1)):Code (n+1):=
  .notation (.compose z) (compStep p) (compStep p) (.compose (sh (.var 0) one))
def compCode {n:Nat}{arg:Fin n→Ty}(p:Code (n+1))(t:Base arg):Code n:=
  .compose (.app (compRaw p) (Fin.cases (.app (baseCode t) Term.var) Term.var))

def PredicateRep {n:Nat}{arg:Fin n→Ty}(p:Code (n+1))(P:Nat→Env arg→Prop):Prop:=
  ∀ y x,evalCode p (push y x)=(@decide (P y.size (decodeEnv arg x)) (Classical.propDecidable _)).toNat

def boolList (P:Nat→Prop)(k:Nat):List Bool:=List.ofFn fun j:Fin k=>@decide (P j.val) (Classical.propDecidable _)
def pack (P:Nat→Prop)(k:Nat):Nat:=decodeBits (boolList P k)

theorem pack_lt (P:Nat→Prop)(k:Nat):pack P k<2^k:=by
  induction k with
  | zero=>simp [pack,boolList,decodeBits]
  | succ k ih=>
    unfold pack boolList at *
    rw [List.ofFn_succ_last,decode_append_bit,List.length_ofFn]
    have he:∀ b:Bool,b.toNat≤1:=by intro b;cases b <;>decide
    have hle:=Nat.mul_le_mul_right (2^k) (he (@decide (P k) (Classical.propDecidable _)))
    change decodeBits (List.ofFn fun j:Fin k=>@decide (P j.val) (Classical.propDecidable _))+
      (@decide (P k) (Classical.propDecidable _)).toNat*2^k<2^(k+1)
    rw [pow_succ]
    simp only [Nat.one_mul] at hle
    omega

theorem pack_succ (P:Nat→Prop)(k:Nat):
    pack P (k+1)=pack P k+(@decide (P k) (Classical.propDecidable _)).toNat*2^k:=by
  unfold pack boolList
  rw [List.ofFn_succ_last,decode_append_bit,List.length_ofFn]
  rfl

theorem compStep_eval {n:Nat}(p:Code (n+1))(z u:Nat)(x:Args n):
    evalCode (compStep p) (stepArgs z u x)=z+evalCode p (push u x)*2^u.size:=by
  change z+evalCode p (push u x)*2^(u.size*Nat.size 1)=_
  rw [Nat.size_one,Nat.mul_one]

theorem compRaw_exact {n:Nat}{arg:Fin n→Ty}(p:Code (n+1))(P:Nat→Env arg→Prop)(hp:PredicateRep p P)
    (x:Args n)(c:Nat):
    evalCode (compRaw p) (push c x)=pack (fun j=>P j (decodeEnv arg x)) c.size:=by
  apply raw_iter_exact
  · rfl
  · intro u;rw [compStep_eval,hp,pack_succ]
  · intro d
    change pack (fun j=>P j (decodeEnv arg x)) d.size≤2^(d.size*Nat.size 1)
    rw [Nat.size_one,Nat.mul_one]
    exact (pack_lt _ _).le

theorem comp_rep {n:Nat}{arg:Fin n→Ty}(p:Code (n+1))(P:Nat→Env arg→Prop)(hp:PredicateRep p P)(t:Base arg):
    Rep (compCode p t) (comp P t.op):=by
  intro x
  let c:=evalCode (baseCode t) x
  change decode Ty.str (evalCode (compRaw p) (push c x))=_
  rw [compRaw_exact p P hp]
  have hc:c.size=t.op.run (decodeEnv arg x):=base_rep t x
  rw [hc]
  apply Subtype.ext
  change (pack (fun j=>P j (decodeEnv arg x)) (t.op.run (decodeEnv arg x))).bits=
    (bits (t.op.run (decodeEnv arg x)) (fun j=>P j (decodeEnv arg x))).val
  unfold pack boolList bits
  change (decodeBits _).bits=trim _
  rw [←decode_trim]
  exact decode_canon_bits _ (trim_canon _)

#print axioms pack_lt
#print axioms pack_succ
#print axioms compStep_eval
#print axioms compRaw_exact
#print axioms comp_rep
end
end ATG.BinaryPVSortedComprehension
