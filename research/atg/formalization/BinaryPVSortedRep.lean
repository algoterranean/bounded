import BinaryPVComprehensionExact

/-! Common actual unary-number/binary-string representation for translating
the checked sorted CN formation into intrinsic binary PV. -/
namespace ATG.BinaryPVSortedRep
open ATG.BinaryPVFormation ATG.BinaryPVCut ATG.BinaryPVIteration
open ATG.GrammarVPVSorted ATG.GrammarVPVSchemes ATG.CanonicalStrings
noncomputable section
set_option maxHeartbeats 1000000

def decode : (s:Ty)→Nat→Car s
  | .num,a=>a.size
  | .str,a=>⟨a.bits,bits_canon a⟩

def decodeEnv {k:Nat}(arg:Fin k→Ty)(x:Args k):Env arg:=fun j=>decode (arg j) (x j)

def Rep {k:Nat}{arg:Fin k→Ty}{s:Ty}(f:ATG.BinaryPVFormation.Code k)(op:Op k arg s):Prop:=
  ∀ x:Args k,decode s (evalCode f x)=op.run (decodeEnv arg x)

theorem decode_size (s:Ty)(x:Nat):size s (decode s x)=x.size:=by
  cases s with
  | num=>rfl
  | str=>exact Nat.size_eq_bits_len x

def baseClock {k:Nat}{arg:Fin k→Ty}:Base arg→Clock k
  | .zero=>.zero
  | .one=>.one
  | .sizeVar j=>.input j
  | .add a b=>.plus (baseClock a) (baseClock b)
  | .mul a b=>.times (baseClock a) (baseClock b)

def baseCode {k:Nat}{arg:Fin k→Ty}(t:Base arg):ATG.BinaryPVFormation.Code k:=
  .compose (clockTerm (baseClock t))

theorem base_size {k:Nat}{arg:Fin k→Ty}(t:Base arg)(x:Args k):
    clockSize x (baseClock t)=t.op.run (decodeEnv arg x):=by
  induction t with
  | zero=>rfl
  | one=>rfl
  | sizeVar j=>exact (decode_size (arg j) (x j)).symm
  | add a b ha hb=>change clockSize x (baseClock a)+clockSize x (baseClock b)=_;rw [ha,hb];rfl
  | mul a b ha hb=>change clockSize x (baseClock a)*clockSize x (baseClock b)=_;rw [ha,hb];rfl

theorem base_rep {k:Nat}{arg:Fin k→Ty}(t:Base arg):Rep (baseCode t) t.op:=by
  intro x
  change (evalTerm (clockTerm (baseClock t)) x).size=_
  rw [clock_exact,base_size]

#print axioms decode_size
#print axioms base_size
#print axioms base_rep
end
end ATG.BinaryPVSortedRep
