import PaperINativeSATCarry

/-! Exact standard binary enumeration. The candidate machine's actual
carry routine implements this successor, with no missing assignment. -/
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
namespace PaperI.NativeSATEnumeration
open PaperI.Native PaperI.NativeSATCarry

def bitsValue : Bits→Nat
  | []=>0
  | b::a=>bitNat b+2*bitsValue a

theorem bitsValue_bound (a : Bits) : bitsValue a<2^a.length := by
  induction a with
  | nil=>decide
  | cons b a ih=>cases b <;> simp [bitsValue,bitNat,pow_succ] <;> omega

theorem bitsValue_zeros (n : Nat) : bitsValue (List.replicate n false)=0 := by
  induction n with
  | zero=>rfl
  | succ n ih=>simp [List.replicate_succ,bitsValue,bitNat,ih]

theorem bitsValue_inj (a b : Bits) (hl:a.length=b.length) (hv:bitsValue a=bitsValue b) : a=b := by
  induction a generalizing b with
  | nil=>simpa using hl.symm
  | cons x a ih=>
    cases b with
    | nil=>simp at hl
    | cons y b=>
      have hlen:a.length=b.length := by simpa using hl
      cases x <;> cases y <;> simp [bitsValue,bitNat] at hv
      · exact congrArg (List.cons false) (ih b hlen (by omega))
      · omega
      · omega
      · exact congrArg (List.cons true) (ih b hlen (by omega))

theorem next_none_max (a : Bits) (h:nextBits a=none) : bitsValue a+1=2^a.length := by
  induction a with
  | nil=>rfl
  | cons x a ih=>
    cases x
    · simp [nextBits] at h
    · cases hh:nextBits a with
      | some b=>simp [nextBits,hh] at h
      | none=>
        have he:=ih hh
        simp [bitsValue,bitNat,pow_succ]
        omega

theorem next_some_value {a b : Bits} (h:nextBits a=some b) :
    bitsValue b=bitsValue a+1 := by
  induction a generalizing b with
  | nil=>contradiction
  | cons x a ih=>
    cases x
    · simp [nextBits] at h;subst b;simp [bitsValue,bitNat];omega
    · cases hh:nextBits a with
      | none=>simp [nextBits,hh] at h
      | some c=>
        simp [nextBits,hh] at h;subst b
        have hh':=ih hh
        simp [bitsValue,bitNat,hh'];omega

#print axioms bitsValue_bound
#print axioms bitsValue_zeros
#print axioms bitsValue_inj
#print axioms next_none_max
#print axioms next_some_value
end PaperI.NativeSATEnumeration
