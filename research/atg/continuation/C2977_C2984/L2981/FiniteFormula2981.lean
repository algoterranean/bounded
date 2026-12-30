import FiniteCodeIndex2973
import OtherTapes2973
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.NativeDynamic2957
open ATG.TwoSorted PaperI.NativeFormula
set_option maxHeartbeats 3000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

include P in
theorem numMul2981(a b:Nat):num M (a*b)=A.mul (num M a) (num M b):=by
  induction b with
  | zero=>change A.zero=A.mul (num M a) A.zero;rw [(C).mul0]
  | succ b ih=>
    rw [Nat.mul_succ,numAdd2973 A P,ih,numSucc2973 A P,(C).mulS]

include P in
theorem numInj2981:Function.Injective (num M):=by
  intro a b
  induction a generalizing b with
  | zero=>
    cases b with
    | zero=>intro _;rfl
    | succ b=>intro he;rw [numSucc2973 A P] at he
              exact False.elim ((C).noZero _ he.symm)
  | succ a ih=>
    cases b with
    | zero=>intro he;rw [numSucc2973 A P] at he
            exact False.elim ((C).noZero _ he)
    | succ b=>intro he
              rw [numSucc2973 A P,numSucc2973 A P] at he
              exact congrArg Nat.succ (ih ((C).inj _ _ he))

include P in
theorem numLe2981(a b:Nat):leP A (num M a) (num M b)↔a≤b:=by
  constructor
  · intro h
    obtain ⟨k,hk,he⟩:=finiteIndex2973 A P _ _ h
    exact (numInj2981 A P he).symm ▸ hk
  · exact numMono2965 A P a b

-- Restrict *only* length occurrences, and exclude string equality.
-- The original static formula has lengths only of fixed code and rank
-- header; the latter can be split off while arbitrary packed W is long.
def termAllowed2981(ok:Nat→Prop):NTerm→Prop
  | .var _|.zero|.one=>True
  | .add a b|.mul a b=>termAllowed2981 ok a∧termAllowed2981 ok b
  | .length i=>ok i
def formulaAllowed2981(ok:Nat→Prop):Formula→Prop
  | .falsum|.truth=>True
  | .strEq _ _=>False
  | .eq a b|.le a b=>termAllowed2981 ok a∧termAllowed2981 ok b
  | .bit a _=>termAllowed2981 ok a
  | .not p=>formulaAllowed2981 ok p
  | .and p q|.or p q|.implies p q=>formulaAllowed2981 ok p∧formulaAllowed2981 ok q
  | .allLE a p|.someLE a p=>termAllowed2981 ok a∧formulaAllowed2981 ok p

include P in
theorem termFinite2981(ok:Nat→Prop)(word:Nat→List Bool)(s:SEnv M)
    (hlen:∀i,ok i→(M).length (s i)=num M (word i).length)
    (n:NEnv listModel)(t:NTerm)(ht:termAllowed2981 ok t):
    evalTerm M (fun i=>num M (n i)) s t=
      num M (evalTerm listModel n word t):=by
  induction t with
  | var i=>rfl
  | zero=>rfl
  | one=>change oneA A=A.add A.zero (oneA A);rw [zero_add A C]
  | length i=>exact hlen i ht
  | add a b ih1 ih2=>
    change A.add (evalTerm M (fun i=>num M (n i)) s a)
        (evalTerm M (fun i=>num M (n i)) s b)=_
    rw [ih1 ht.1,ih2 ht.2];exact (numAdd2973 A P _ _).symm
  | mul a b ih1 ih2=>
    change A.mul (evalTerm M (fun i=>num M (n i)) s a)
        (evalTerm M (fun i=>num M (n i)) s b)=_
    rw [ih1 ht.1,ih2 ht.2];exact (numMul2981 A P _ _).symm

-- Exact finite evaluation transfer for ALL bounded old-language
-- formulas with selected standard length terms and standard finite
-- bit data. Quantifier domains are genuinely finite in every PA model.
include P in
theorem evalFinite2981(ok:Nat→Prop)(word:Nat→List Bool)(s:SEnv M)
    (hlen:∀i,ok i→(M).length (s i)=num M (word i).length)
    (hbit:∀i j,(M).bit (num M j) (s i)↔(word i).getD j false=true)
    (n:NEnv listModel)(f:Formula)(hf:formulaAllowed2981 ok f):
    Eval M (fun i=>num M (n i)) s f ↔Eval listModel n word f:=by
  induction f generalizing n with
  | falsum=>rfl
  | truth=>rfl
  | strEq i j=>exact False.elim hf
  | eq a b=>
    change (evalTerm M (fun i=>num M (n i)) s a=evalTerm M (fun i=>num M (n i)) s b)↔_
    rw [termFinite2981 A P ok word s hlen n a hf.1,termFinite2981 A P ok word s hlen n b hf.2]
    exact ⟨fun h=>numInj2981 A P h,fun h=>congrArg (num M) h⟩
  | le a b=>
    change leP A (evalTerm M (fun i=>num M (n i)) s a) (evalTerm M (fun i=>num M (n i)) s b)↔_
    rw [termFinite2981 A P ok word s hlen n a hf.1,termFinite2981 A P ok word s hlen n b hf.2]
    exact numLe2981 A P _ _
  | bit a j=>
    change ((M).bit (evalTerm M (fun i=>num M (n i)) s a) (s j))↔_
    rw [termFinite2981 A P ok word s hlen n a hf]
    exact hbit j _
  | not f ih=>exact not_congr (ih n hf)
  | and f g ih1 ih2=>exact and_congr (ih1 n hf.1) (ih2 n hf.2)
  | or f g ih1 ih2=>exact or_congr (ih1 n hf.1) (ih2 n hf.2)
  | implies f g ih1 ih2=>exact imp_congr (ih1 n hf.1) (ih2 n hf.2)
  | allLE t f ih=>
    change (∀x,leP A x (evalTerm M (fun i=>num M (n i)) s t)→
      Eval M (ATG.TwoSorted.push x (fun i=>num M (n i))) s f)↔_
    rw [termFinite2981 A P ok word s hlen n t hf.1]
    have hs(k:Nat):ATG.TwoSorted.push (num M k) (fun i=>num M (n i))=
      (fun i=>num M (ATG.TwoSorted.push k n i)):=by funext i;cases i <;> rfl
    constructor
    · intro h k hk
      have h':=h (num M k) ((numLe2981 A P _ _).mpr hk)
      rw [hs] at h'
      exact (ih (ATG.TwoSorted.push k n) hf.2).mp h'
    · intro h x hx
      obtain ⟨k,hk,he⟩:=finiteIndex2973 A P _ _ hx
      rw [he,hs]
      exact (ih (ATG.TwoSorted.push k n) hf.2).mpr (h k hk)
  | someLE t f ih=>
    change (∃x,leP A x (evalTerm M (fun i=>num M (n i)) s t)∧
      Eval M (ATG.TwoSorted.push x (fun i=>num M (n i))) s f)↔_
    rw [termFinite2981 A P ok word s hlen n t hf.1]
    have hs(k:Nat):ATG.TwoSorted.push (num M k) (fun i=>num M (n i))=
      (fun i=>num M (ATG.TwoSorted.push k n i)):=by funext i;cases i <;> rfl
    constructor
    · rintro ⟨x,hx,hh⟩
      obtain ⟨k,hk,he⟩:=finiteIndex2973 A P _ _ hx
      rw [he,hs] at hh
      exact ⟨k,hk,(ih (ATG.TwoSorted.push k n) hf.2).mp hh⟩
    · rintro ⟨k,hk,hh⟩
      refine ⟨num M k,(numLe2981 A P _ _).mpr hk,?_⟩
      rw [hs]
      exact (ih (ATG.TwoSorted.push k n) hf.2).mpr hh

#print axioms numMul2981
#print axioms numInj2981
#print axioms numLe2981
#print axioms termFinite2981
#print axioms evalFinite2981
end ATG.PAResearch.L2781
