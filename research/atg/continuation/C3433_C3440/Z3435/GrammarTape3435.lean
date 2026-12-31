import GrammarQuery3435
import QueryTape3431
namespace ATG.PAResearch.Z3435
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2781
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.Z3395
open ATG.PAResearch.A3377 ATG.PAResearch.A3385 ATG.PAResearch.A3401 ATG.PAResearch.A3409 ATG.PAResearch.A3417 ATG.PAResearch.A3425 ATG.PAResearch.Z3427
open ATG.PAResearch.ROOT3423 ATG.PAResearch.ROOT3431 PaperI.PrefixTokens PaperI.PrefixReverse PaperI.PrefixReverse.Z3331
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
set_option maxHeartbeats 7000000
set_option maxRecDepth 20000
open scoped Classical
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

include P in
theorem queryTapePay3435(m mx n:A.α)(hm:leP A mx m):
    leP A (A.add (queryBase3431 A mx) n) (setupTime A (paidRow A (A.succ m) (tokenBudget A m)) n):=by
  let B:=paidRow A (A.succ m) (tokenBudget A m)
  have h1:leP A (oneA A) (tokenBudget A m):=by
    unfold tokenBudget
    exact (succ_le_lt A C _ _).mpr (succ_pos A C _)
  have h2:=mul_mono_left A C _ _ (A.succ m) h1
  rw [show oneA A=A.succ A.zero from rfl,mul_one A C] at h2
  have h3:leP A (A.succ (A.succ m)) B:=succMono A P _ _ h2
  have h4:leP A (queryBase3431 A mx) B:=
    le_trans A C _ _ _ (succMono A P _ _ (succMono A P _ _ hm)) h3
  have hb:leP A (A.add B n) (backTime A B n):=
    le_trans A C _ _ _ (add_mono_left A C _ _ _ (lt_le A _ _ (lt_self_succ A C n))) (lt_le A _ _ (lt_self_succ A C _))
  have hc:leP A (backTime A B n) (copyTime A B n):=
    le_trans A C _ _ _ (add_ge_left A _ _) (lt_le A _ _ (lt_self_succ A C _))
  have ht:leP A (copyTime A B n) (setupTime A B n):=
    le_trans A C _ _ _ (add_ge_left A _ _) (lt_le A _ _ (lt_self_succ A C _))
  have hn:=add_mono_left A C _ _ n h4
  rw [add_comm A C n (queryBase3431 A mx),add_comm A C n B] at hn
  exact le_trans A C _ _ _ hn (le_trans A C _ _ _ hb (le_trans A C _ _ _ hc ht))

include P in
theorem queryWidthValue3435(mx k F sealed p:A.α)(hp:leP A p mx):
    QV A P mx k sealed F (num M 1) p=widthCell A P mx p:=by
  have hlt:ltP A p (A.succ mx):=lt_succ_le A C _ _ |>.mpr hp
  have hright:p≠A.add (queryBase3431 A mx) k:=by
    intro he
    exact lt_not_le A C _ _ (lt_trans A C _ _ _ (lt_self_succ A C mx) (queryBeyond A P mx k)) (he ▸ hp)
  have hhit:¬copyHit3431 A P mx k F p:=by
    rintro ⟨i,_,he,_⟩
    exact lt_not_le A C _ _ (lt_trans A C _ _ _ (lt_self_succ A C mx) (queryBeyond A P mx i)) (he ▸ hp)
  have hne:p≠A.succ mx:=fun he=>lt_irrefl A C _ (he ▸ hlt)
  simp [QV,nOneNe A P,hright,hhit,markedV,scanV,hne]

include P in
theorem queryTailBlank3435(mx k F sealed p:A.α)(hp:ltP A (A.add (queryBase3431 A mx) k) p):
    QV A P mx k sealed F (num M 1) p=A.zero:=by
  have hright:p≠A.add (queryBase3431 A mx) k:=fun he=>lt_irrefl A C _ (he ▸ hp)
  have hhit:¬copyHit3431 A P mx k F p:=by
    rintro ⟨i,hi,he,_⟩
    have hh:=add_lt_mono_left A C _ _ (queryBase3431 A mx) hi
    rw [←he] at hh
    exact lt_irrefl A C _ (lt_trans A C _ _ _ hp hh)
  have hb:=blankBeyond A P mx p (lt_trans A C _ _ _ (queryBeyond A P mx k) hp)
  simp [QV,nOneNe A P,hright,hhit,hb]

-- Explicit physical tape certificate, all relevant fields including
-- unary width, two markers, raw payload and blank suffix.
structure GrammarTape3435(q b n T row mx F W:A.α):Prop where
  paid:leP A (A.add (queryBase3431 A mx) n) T
  width:∀p,leP A p mx→pairAtI M W (sCellAt M q b n T row (num M 1) p) (widthCell A P mx p)
  left:pairAtI M W (sCellAt M q b n T row (num M 1) (A.succ mx)) (num M 2)
  right:pairAtI M W (sCellAt M q b n T row (num M 1) (A.add (queryBase3431 A mx) n)) (num M 2)
  payload:∀i,ltP A i n→pairAtI M W (sCellAt M q b n T row (num M 1) (A.add (queryBase3431 A mx) i)) (if (M).bit i F then num M 1 else A.zero)
  tail:∀p,leP A p T→ltP A (A.add (queryBase3431 A mx) n) p→pairAtI M W (sCellAt M q b n T row (num M 1) p) A.zero
  scratch:∀p,leP A p T→pairAtI M W (sCellAt M q b n T row A.zero p) A.zero
  out:(M).bit (sOutLen M q b n T row A.zero) W

include P in
theorem actualGrammarTape3435(q b n T row mx F W:A.α)
    (hf:QFrame A P q b n T row (num M 13) (A.succ n) (A.succ mx) mx n (oneA A) F W)
    (hpay:leP A (A.add (queryBase3431 A mx) n) T):GrammarTape3435 A P q b n T row mx F W:=by
  obtain ⟨hL,hR,hPayload,hScratch,hOut⟩:=actualQueryTape3431 A P q b n T row (num M 13) (A.succ n) (A.succ mx) mx n F W hf hpay
  obtain ⟨hHead,hHot,hCells⟩:=hf.1.2.2 (num M 1) (numeralLt A P 1 2 (by decide))
  have hmx:leP A mx T:=le_trans A C _ _ _ (lt_le A _ _ (lt_trans A C _ _ _ (lt_self_succ A C mx) (queryBeyond A P mx n))) hpay
  refine ⟨hpay,?_,hL,hR,hPayload,?_,hScratch,hOut⟩
  · intro p hp
    have hh:=hCells p (le_trans A C _ _ _ hp hmx)
    rw [queryWidthValue3435 A P mx n F (oneA A) p hp] at hh
    exact hh
  · intro p hp hlt
    have hh:=hCells p hp
    rw [queryTailBlank3435 A P mx n F (oneA A) p hlt] at hh
    exact hh

-- The next actual static state13 reads the right input sentinel,
-- blank scratch cell and the genuine left query delimiter.
include P in
theorem actualState13Read3435(q b n T row mx F W:A.α)
    (hf:QFrame A P q b n T row (num M 13) (A.succ n) (A.succ mx) mx n (oneA A) F W)
    (hc:GrammarTape3435 A P q b n T row mx F W):
    inputSymbolI M n (A.succ n) (num M 3) F∧
      sRead M q b n T row (num M 0) (num M 0) W∧
      sRead M q b n T row (num M 1) (num M 2) W:=by
  have hsym:inputSymbolI M n (A.succ n) (num M 3) F:=Or.inr (Or.inl ⟨(scEq3005 A P n).symm,rfl⟩)
  have h0:=hf.1.2.2 (num M 0) (numeralLt A P 0 2 (by decide))
  have h1:=hf.1.2.2 (num M 1) (numeralLt A P 1 2 (by decide))
  refine ⟨hsym,⟨A.zero,zero_le A C _,?_,hc.scratch A.zero (zero_le A C _)⟩,
    ⟨A.succ mx,?_,?_,hc.left⟩⟩
  · simpa [scanH,show num M 0=A.zero from rfl] using h0.2.1
  · simpa [scanH,nOneNe A P] using h1.1
  · simpa [scanH,nOneNe A P] using h1.2.1

#print axioms queryTapePay3435
#print axioms queryWidthValue3435
#print axioms queryTailBlank3435
#print axioms actualGrammarTape3435
#print axioms actualState13Read3435
end ATG.PAResearch.Z3435
