import Key2740
import BinaryPVProof
namespace ATG.G2748.Native
open ATG.G2740 ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVFOL ATG.BinaryPVProof
noncomputable section

-- Extract actual key from all-live teacher code. Even arbitrary malformed
-- incoming histories yield a bounded key. No assumption that c was generated
-- by the key-chain sampler is used here.
def getKey (a k n c:Nat):Nat:=evalCode keyCode
  ![n,evalTerm (clockPow k) ![n,c],evalTerm (clockPow a) ![n,c],c]

theorem getKey_bound (a k n c:Nat):getKey a k n c<2^(n.size^a):=by
  unfold getKey
  have h:=key_bound n (evalTerm (clockPow k) ![n,c]) (evalTerm (clockPow a) ![n,c]) c
  rw [clockPow_exact] at h;exact h

def recover (a k:Nat)(build:Code 2):Code 2:=source2 a k build
def move (a k:Nat)(emit:Code 2):Code 2:=source2 a k emit

-- One ordinary fixed keyed circuit builder, with exact actual generator
-- semantics, yields a source-aware inverse of the actual code-sensitive
-- move. The builder theorem is standard compiler-specific; the key
-- adapter is checked on every raw numerical history, not a finite sample.
theorem recover_exact (a k n c:Nat)(gen build emit:Code 2)
    (h:∀ n key:Nat,key<2^(n.size^a)→
      evalCode gen ![n,evalCode build ![n,key]]=evalCode emit ![n,key]):
    evalCode gen ![n,evalCode (recover a k build) ![n,c]]=evalCode (move a k emit) ![n,c]:=by
  unfold recover move
  rw [source2_exact,source2_exact]
  exact h n (getKey a k n c) (getKey_bound a k n c)

theorem recover_cap (a k n c:Nat)(build:Code 2)(cap:Nat→Nat)
    (h:∀ n key:Nat,key<2^(n.size^a)→evalCode build ![n,key]<cap n):
    evalCode (recover a k build) ![n,c]<cap n:=by
  rw [recover,source2_exact]
  exact h n (getKey a k n c) (getKey_bound a k n c)

-- Literal open universal equation for use in a true-universal-open theory.
def identityForm (a k:Nat)(gen build emit:Code 2):Form 2:= .eq
  (.app gen ![.var 0,.app (recover a k build) ![.var 0,.var 1]])
  (.app (move a k emit) ![.var 0,.var 1])

theorem identity_true (a k:Nat)(gen build emit:Code 2)
    (h:∀ n key:Nat,key<2^(n.size^a)→evalCode gen ![n,evalCode build ![n,key]]=evalCode emit ![n,key])
    (n c:Nat):Holds standardStructure ![n,c] (identityForm a k gen build emit):=by
  simp only [identityForm,Holds,standard_value]
  simp only [evalTerm,ATG.BinaryPVCompare.eval_vec2]
  change evalCode gen ![n,evalCode (recover a k build) ![n,c]]=evalCode (move a k emit) ![n,c]
  exact recover_exact _ _ _ _ _ _ _ h

#print axioms getKey_bound
#print axioms recover_exact
#print axioms recover_cap
#print axioms identity_true
end
end ATG.G2748.Native
