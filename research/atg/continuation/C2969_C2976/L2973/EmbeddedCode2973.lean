import PackedCarry2965
import PaperINativeSATCode
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.NativeDynamic2957
open ATG.TwoSorted
open PaperI.Native PaperI.NativeSATCode
set_option maxHeartbeats 3000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "Q" => expanded_half A C
local notation "I" => expanded_induction A C
local notation "B" => expanded_beta A C
local notation "L" => expanded_length_laws A C

-- Binary embed exact standard physical word, using actual model
-- arithmetic, so no reduction of enormous unary native code numeral.
def embedWord2973 : List Bool→A.α
  | []=>A.zero
  | b::bs=>prependBit A (embedWord2973 bs) (if b then oneA A else A.zero)

include P in
theorem numSucc2973(i:Nat):num M (i+1)=A.succ (num M i):=add_one A C _

include P in
theorem zeroBit2973(i:Nat):¬(M).bit (num M i) A.zero:=by
  have hpre:prependBit A A.zero A.zero=A.zero:=by
    unfold prependBit;rw [(C).mul0,(C).add0]
  induction i with
  | zero=>
    intro hb
    have hh:(M).bit A.zero (prependBit A A.zero A.zero):=hpre.symm ▸ hb
    exact (C).noZero _ ((prepend_bit_zero A P _ _ (Or.inl rfl)).mp hh).symm
  | succ i ih=>
    intro hb
    rw [numSucc2973 A P] at hb
    exact ih ((prepend_bit_succ A P _ _ _ (Or.inl rfl)).mp (hpre.symm ▸ hb))

include P in
theorem embedWordBit2973(w:List Bool)(i:Nat):
    (M).bit (num M i) (embedWord2973 A w) ↔ w.getD i false=true:=by
  induction w generalizing i with
  | nil=>simp [embedWord2973,zeroBit2973 A P i]
  | cons b bs ih=>
    cases i with
    | zero=>
      cases b
      · change ((M).bit A.zero (prependBit A (embedWord2973 A bs) A.zero))↔false=true
        rw [prepend_bit_zero A P _ _ (Or.inl rfl)]
        constructor
        · intro he; exact False.elim ((C).noZero _ he.symm)
        · intro hf;cases hf
      · change ((M).bit A.zero (prependBit A (embedWord2973 A bs) (oneA A)))↔true=true
        simp [prepend_bit_zero A P _ _ (Or.inr rfl)]
    | succ i=>
      rw [numSucc2973 A P]
      cases b
      · change ((M).bit (A.succ (num M i)) (prependBit A (embedWord2973 A bs) A.zero))↔bs.getD i false=true
        rw [prepend_bit_succ A P _ _ _ (Or.inl rfl),ih]
      · change ((M).bit (A.succ (num M i)) (prependBit A (embedWord2973 A bs) (oneA A)))↔bs.getD i false=true
        rw [prepend_bit_succ A P _ _ _ (Or.inr rfl),ih]

include P in
theorem embedMarkedHighest2973(raw:List Bool):
    divRel E Q (embedWord2973 A (raw++[true])) (num M raw.length) (oneA A):=by
  induction raw with
  | nil=>
    change divRel E Q (prependBit A A.zero (oneA A)) A.zero (oneA A)
    apply (div_at_zero A P _ _).mpr
    unfold prependBit
    rw [(C).mul0,zero_add A C]
  | cons b bs ih=>
    change divRel E Q (prependBit A (embedWord2973 A (bs++[true]))
      (if b then oneA A else A.zero)) (num M (bs.length+1)) (oneA A)
    rw [numSucc2973 A P]
    apply prepend_highest A P
    · cases b <;> simp
    · exact ih

include P in
theorem embedMarkedLength2973(raw:List Bool):
    (M).length (embedWord2973 A (raw++[true]))=num M (raw.length+1):=by
  rw [numSucc2973 A P]
  exact (((actualWordGraphs E H B I Q L).len_exact _ _).mp
    (Or.inr ⟨num M raw.length,rfl,embedMarkedHighest2973 A P raw⟩)).symm

-- Exact literal historical code word in each PA model.
include P in
theorem embeddedNativeCodeBit2973(i:Nat):
    (M).bit (num M i) (embedWord2973 A nativeWord)↔nativeWord.getD i false=true:=
  embedWordBit2973 A P _ _

#print axioms zeroBit2973
#print axioms embedWordBit2973
#print axioms embedMarkedLength2973
#print axioms embeddedNativeCodeBit2973
end ATG.PAResearch.L2781
