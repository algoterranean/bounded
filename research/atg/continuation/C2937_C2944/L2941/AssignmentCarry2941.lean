import UnaryQ2941
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581
open ATG.TwoSorted
open Arithmetic (feval)
set_option maxHeartbeats 2000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "Q" => expanded_half A C
local notation "H" => expanded_base A C
local notation "I" => expanded_induction A C
local notation "B" => expanded_beta A C
local notation "L" => expanded_length_laws A C

-- Actual fixed-width n-bit assignment plus marker: exact internal
-- numerical interval, not a standard Nat/list encoding.
include P in
theorem markedAssignmentRange2941(x n p r:A.α)
    (hp:PowGraph A P (twoA A) n p)
    (hr:PowGraph A P (twoA A) (A.succ n) r):
    ((M).length x=A.succ n)↔leP A p x∧ltP A x r:=by
  constructor
  · intro hl
    have hx:LengthRel E Q x (A.succ n):=
      ((actualWordGraphs E H B I Q L).len_exact _ _).mpr hl.symm
    obtain ⟨j,hj,hone⟩:=hx.resolve_left (fun hz=>(C).noZero n hz.2)
    have he:=(C).inj _ _ hj
    subst j
    refine ⟨not_lt_le A C _ _ (fun hlt=>?_),length_numeric_bound A P x _ r hr
      (hl.symm ▸ le_refl A C (A.succ n))⟩
    have hz:divRel E Q x n A.zero:=(numeric_lt_power_iff A P x n p hp).mp hlt
    exact (C).noZero _ (div_internal_unique E H I Q _ _ _ _ hone hz)
  · rintro ⟨hl,hupper⟩
    have hz:divRel E Q x (A.succ n) A.zero:=(numeric_lt_power_iff A P x _ r hr).mp hupper
    obtain ⟨y,hy,hhalf⟩:=(div_at_succ A P _ _ _).mp hz
    have hyne:y≠A.zero:=by
      intro hzero
      have hlt:ltP A x p:=(numeric_lt_power_iff A P x n p hp).mpr (hzero ▸ hy)
      exact lt_not_le A C _ _ hlt hl
    have hpos:ltP A A.zero y:=(zero_or_pos A C y).resolve_left hyne
    have hone:y=oneA A:=by
      by_contra hne
      have h:=half_positive_except_one A C y hpos hne
      rw [←hhalf] at h
      exact not_lt_zero A C _ h
    exact (((actualWordGraphs E H B I Q L).len_exact _ _).mp
      (Or.inr ⟨n,rfl,hone ▸ hy⟩)).symm

-- The exact all-model internal assignment index domain [0,2^n).
include P in
theorem assignmentIndex2941(n p a:A.α)(hp:PowGraph A P (twoA A) n p)
    (ha:ltP A a p): (M).length (A.add p a)=A.succ n:=by
  obtain ⟨r,hr,_⟩:=pow_graph_total_unique A P (twoA A) (A.succ n)
  obtain ⟨p',hp',he⟩:=power_next_graph A P (twoA A) n r hr
  obtain ⟨b,c,hseq,hval⟩:=hp
  have heq:p'=p:=by
    obtain ⟨u,v,hu,hval'⟩:=hp'
    exact hval'.symm.trans ((actual_pow_unique A P _ _ _ _ _ _ hu hseq).trans hval)
  rw [heq,two_mul A C] at he
  apply (markedAssignmentRange2941 A P _ _ _ _ ⟨b,c,hseq,hval⟩ hr).mpr
  exact ⟨add_ge_left A _ _,he.symm ▸ add_lt_mono_left A C _ _ p ha⟩

-- Numeric effect of one actual work-tape carry, with raw index a.
-- Its potential bound decreases by one; width is preserved until
-- the last assignment, and overflow exactly reaches 2^n.
include P in
theorem assignmentAdvance2941(n p a:A.α)(hp:PowGraph A P (twoA A) n p)
    (ha:ltP A a p):
    (ltP A (A.succ a) p∧
      (M).length (A.succ (A.add p a))=A.succ n)∨
    A.succ a=p:=by
  rcases (le_lt_or_eq A C _ _).mp ((succ_le_lt A C _ _).mpr ha) with hlt|he
  · left
    refine ⟨hlt,?_⟩
    rw [←(C).addS]
    exact assignmentIndex2941 A P n p (A.succ a) hp hlt
  · exact Or.inr he

-- One-bit carry identities: exact little-endian numeric coordinates.
-- 0->1 and stop, or 1->0 and increment high suffix.
include P in
theorem carryZero2941(x:A.α):
    A.succ (prependBit A x A.zero)=prependBit A x (oneA A):=by
  unfold prependBit
  rw [(C).add0,add_one A C]

include P in
theorem carryOne2941(x:A.α):
    A.succ (prependBit A x (oneA A))=prependBit A (A.succ x) A.zero:=by
  unfold prependBit
  rw [(C).add0,(C).mulS,add_one A C]
  change A.succ (A.succ (A.mul (twoA A) x))=A.add (A.mul (twoA A) x) (A.succ (A.succ A.zero))
  rw [(C).addS,(C).addS,(C).add0]

include P in
theorem carryZeroBits2941(x j:A.α):
    (M).bit A.zero (A.succ (prependBit A x A.zero))∧
    ((M).bit (A.succ j) (A.succ (prependBit A x A.zero))↔(M).bit j x):=by
  rw [carryZero2941 A P]
  exact ⟨(prepend_bit_zero A P _ _ (Or.inr rfl)).mpr rfl,
    prepend_bit_succ A P _ _ _ (Or.inr rfl)⟩

include P in
theorem carryOneBits2941(x j:A.α):
    ¬(M).bit A.zero (A.succ (prependBit A x (oneA A)))∧
    ((M).bit (A.succ j) (A.succ (prependBit A x (oneA A)))↔(M).bit j (A.succ x)):=by
  rw [carryOne2941 A P]
  exact ⟨fun h=>(C).noZero _ ((prepend_bit_zero A P _ _ (Or.inl rfl)).mp h).symm,
    prepend_bit_succ A P _ _ _ (Or.inl rfl)⟩

#print axioms markedAssignmentRange2941
#print axioms assignmentIndex2941
#print axioms assignmentAdvance2941
#print axioms carryZeroBits2941
#print axioms carryOneBits2941
end ATG.PAResearch.L2781
