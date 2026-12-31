import RankEnds3353
namespace ATG.PAResearch.A3361
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533
open ATG.PAResearch.L2541 ATG.PAResearch.L2549 ATG.PAResearch.L2781
open ATG.PAResearch.NativeDynamic2957
open ATG.PAResearch.A3353
open ATG.TwoSorted
open Arithmetic (feval)
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "Q" => expanded_half A C
local notation "I" => expanded_induction A C

def LowAll (z k:A.α):Prop := ∀j,ltP A j k→(M).bit j z

def CarryAt (z k:A.α):Prop :=
  (LowAll A P z k→((M).bit k (A.succ z)↔¬(M).bit k z))∧
  (¬LowAll A P z k→((M).bit k (A.succ z)↔(M).bit k z))

-- Literal PA syntax, free [z,k,parameters].
def lowAllD : DFormula := dallBelow (.var 1) (bitD (.var 1) (.var 0))

def carryBodyD : DFormula :=
  dand (.imp lowAllD (iffD (bitD (.succ (.var 0)) (.var 1)) (.neg (bitD (.var 0) (.var 1)))))
    (.imp (.neg lowAllD) (iffD (bitD (.succ (.var 0)) (.var 1)) (bitD (.var 0) (.var 1))))

-- Free [k,parameters]; universally quantify numerical z.
def carryD : DFormula := .neg (.ex (.neg carryBodyD))

include P in
theorem lowAllExact (z k:A.α)(ρ:A.Env):
    feval E (Arithmetic.push z (Arithmetic.push k ρ)) lowAllD ↔ LowAll A P z k:=by
  unfold lowAllD
  rw [Arithmetic.dallBelow_eval E H]
  change (∀j,ltP A j k→feval E (Arithmetic.push j (Arithmetic.push z (Arithmetic.push k ρ))) (bitD (.var 1) (.var 0)))↔_
  simp only [bitD_internal E H Q]
  rfl

include P in
theorem carryBodyExact (z k:A.α)(ρ:A.Env):
    feval E (Arithmetic.push z (Arithmetic.push k ρ)) carryBodyD↔CarryAt A P z k:=by
  let ξ:=Arithmetic.push z (Arithmetic.push k ρ)
  have hI1:feval E ξ (iffD (bitD (.succ (.var 0)) (.var 1)) (.neg (bitD (.var 0) (.var 1)))) ↔
      ((M).bit k (A.succ z)↔¬(M).bit k z):=by
    unfold iffD
    rw [Arithmetic.dand_eval]
    change ((feval E ξ (bitD (.succ (.var 0)) (.var 1))→¬feval E ξ (bitD (.var 0) (.var 1)))∧
      (¬feval E ξ (bitD (.var 0) (.var 1))→feval E ξ (bitD (.succ (.var 0)) (.var 1))))↔_
    simp only [bitD_internal E H Q,←iff_iff_implies_and_implies]
    rfl
  have hI2:feval E ξ (iffD (bitD (.succ (.var 0)) (.var 1)) (bitD (.var 0) (.var 1))) ↔
      ((M).bit k (A.succ z)↔(M).bit k z):=by
    unfold iffD
    rw [Arithmetic.dand_eval]
    change ((feval E ξ (bitD (.succ (.var 0)) (.var 1))→feval E ξ (bitD (.var 0) (.var 1)))∧
      (feval E ξ (bitD (.var 0) (.var 1))→feval E ξ (bitD (.succ (.var 0)) (.var 1))))↔_
    simp only [bitD_internal E H Q,←iff_iff_implies_and_implies]
    rfl
  unfold carryBodyD CarryAt
  rw [Arithmetic.dand_eval]
  change ((feval E ξ lowAllD→feval E ξ (iffD (bitD (.succ (.var 0)) (.var 1)) (.neg (bitD (.var 0) (.var 1)))))∧
    (¬feval E ξ lowAllD→feval E ξ (iffD (bitD (.succ (.var 0)) (.var 1)) (bitD (.var 0) (.var 1)))))↔_
  have hL:feval E ξ lowAllD↔LowAll A P z k:=lowAllExact A P z k ρ
  rw [hI1,hI2,hL]

include P in
theorem carryExact (k:A.α)(ρ:A.Env):
    feval E (Arithmetic.push k ρ) carryD↔∀z,CarryAt A P z k:=by
  classical
  unfold carryD
  change (¬∃z,¬feval E (Arithmetic.push z (Arithmetic.push k ρ)) carryBodyD)↔_
  simp only [not_exists,not_not,carryBodyExact A P]
  rfl

include P in
theorem succLt (x y:A.α):ltP A (A.succ x) (A.succ y)↔ltP A x y:=by
  unfold ltP
  constructor
  · rintro ⟨d,h⟩
    rw [succ_add A C] at h
    exact ⟨d,(C).inj _ _ h⟩
  · rintro ⟨d,h⟩
    exact ⟨d,by rw [succ_add A C,h]⟩

include P in
theorem lowZero (z:A.α):LowAll A P z A.zero:=by
  intro j hj
  exact False.elim (not_lt_zero A C _ hj)

include P in
theorem lowAllStep (z k:A.α):LowAll A P z (A.succ k) ↔ LowAll A P z k∧(M).bit k z:=by
  constructor
  · intro h
    exact ⟨fun j hj=>h j (lt_trans A C _ _ _ hj (lt_self_succ A C k)),h k (lt_self_succ A C k)⟩
  · rintro ⟨h,hk⟩ j hj
    have hle:leP A j k:=(lt_succ_le A C _ _).mp hj
    by_cases he:j=k
    · exact he.symm ▸ hk
    · exact h j ((strictPA3085 A P _ _).mp ⟨hle,he⟩)

include P in
theorem lowEven (x k:A.α):¬LowAll A P (prependBit A x A.zero) (A.succ k):=by
  intro h
  have hb:=h A.zero (succ_pos A C k)
  exact (C).noZero A.zero ((prepend_bit_zero A P _ _ (Or.inl rfl)).mp hb).symm

include P in
theorem lowOdd (x k:A.α):LowAll A P (prependBit A x (oneA A)) (A.succ k)↔LowAll A P x k:=by
  constructor
  · intro h j hj
    exact (prepend_bit_succ A P _ _ _ (Or.inr rfl)).mp (h (A.succ j) ((succLt A P _ _).mpr hj))
  · intro h j hj
    rcases zero_or_succ A C j with rfl|⟨i,rfl⟩
    · exact (prepend_bit_zero A P _ _ (Or.inr rfl)).mpr rfl
    · exact (prepend_bit_succ A P _ _ _ (Or.inr rfl)).mpr (h i ((succLt A P _ _).mp hj))

#print axioms lowAllExact
#print axioms carryBodyExact
#print axioms carryExact
#print axioms succLt
#print axioms lowZero
#print axioms lowAllStep
#print axioms lowEven
#print axioms lowOdd
end ATG.PAResearch.A3361
namespace ATG.PAResearch.A3361
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533
open ATG.PAResearch.L2541 ATG.PAResearch.L2549 ATG.PAResearch.L2781
open ATG.PAResearch.NativeDynamic2957
open ATG.TwoSorted
open Arithmetic (feval)
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "I" => expanded_induction A C

include P in
theorem parityDec (z:A.α):∃x r,(r=A.zero∨r=oneA A)∧z=prependBit A x r:=by
  obtain ⟨x,r,h⟩:=div_exists A C z (twoA A) (succ_pos A C (oneA A))
  have hr:leP A r (oneA A):=(lt_succ_le A C _ _).mp h.2
  have hr':r=A.zero∨r=oneA A:=by
    rcases (le_succ_cases A C r A.zero).mp hr with h0|h1
    · exact Or.inl (le_antisymm A C _ _ h0 (zero_le A C _))
    · exact Or.inr h1
  exact ⟨x,r,hr',h.1⟩

include P in
theorem evenSucc (x:A.α):A.succ (prependBit A x A.zero)=prependBit A x (oneA A):=by
  unfold prependBit oneA
  rw [(C).add0,(C).addS,(C).add0]

include P in
theorem oddSucc (x:A.α):A.succ (prependBit A x (oneA A))=prependBit A (A.succ x) A.zero:=by
  simp only [prependBit,oneA,twoA,(C).add0,(C).addS,(C).mulS]

include P in
theorem carryAtZero (z:A.α):CarryAt A P z A.zero:=by
  obtain ⟨x,r,hr,hz⟩:=parityDec A P z
  subst z
  refine ⟨?_,fun h=>False.elim (h (lowZero A P _))⟩
  intro _
  rcases hr with rfl|rfl
  · rw [evenSucc A P]
    constructor
    · intro _ hb
      exact (C).noZero A.zero ((prepend_bit_zero A P _ _ (Or.inl rfl)).mp hb).symm
    · intro _
      exact (prepend_bit_zero A P _ _ (Or.inr rfl)).mpr rfl
  · rw [oddSucc A P]
    constructor
    · intro hb _
      exact (C).noZero A.zero ((prepend_bit_zero A P _ _ (Or.inl rfl)).mp hb).symm
    · intro h
      exact False.elim (h ((prepend_bit_zero A P _ _ (Or.inr rfl)).mpr rfl))

include P in
theorem carryAdvance (k:A.α)(ih:∀z,CarryAt A P z k)(z:A.α):CarryAt A P z (A.succ k):=by
  obtain ⟨x,r,hr,hz⟩:=parityDec A P z
  subst z
  rcases hr with rfl|rfl
  · unfold CarryAt
    rw [evenSucc A P]
    exact ⟨fun h=>False.elim (lowEven A P x k h),
      fun _=>(prepend_bit_succ A P _ _ _ (Or.inr rfl)).trans ((prepend_bit_succ A P _ _ _ (Or.inl rfl)).symm)⟩
  · unfold CarryAt
    rw [oddSucc A P]
    have hOld:=prepend_bit_succ A P x (oneA A) k (Or.inr rfl)
    have hNew:=prepend_bit_succ A P (A.succ x) A.zero k (Or.inl rfl)
    exact ⟨fun h=>hNew.trans (((ih x).1 ((lowOdd A P x k).mp h)).trans (not_congr hOld.symm)),
      fun h=>hNew.trans (((ih x).2 (fun hh=>h ((lowOdd A P x k).mpr hh))).trans hOld.symm)⟩

-- Literal full PA induction (not meta induction over a nonstandard carrier).
include P in
theorem carryAll (k z:A.α):CarryAt A P z k:=by
  let ρ:A.Env:=fun _=>A.zero
  have h0:feval E (Arithmetic.push A.zero ρ) carryD:=
    (carryExact A P A.zero ρ).mpr (carryAtZero A P)
  have hstep:∀j,feval E (Arithmetic.push j ρ) carryD→feval E (Arithmetic.push (A.succ j) ρ) carryD:=by
    intro j hj
    exact (carryExact A P _ ρ).mpr (carryAdvance A P j ((carryExact A P _ ρ).mp hj))
  exact (carryExact A P k ρ).mp (I carryD ρ h0 hstep k) z

#print axioms parityDec
#print axioms evenSucc
#print axioms oddSucc
#print axioms carryAtZero
#print axioms carryAdvance
#print axioms carryAll
end ATG.PAResearch.A3361
namespace ATG.PAResearch.A3361
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533
open ATG.PAResearch.L2541 ATG.PAResearch.L2549 ATG.PAResearch.L2781
open ATG.PAResearch.NativeDynamic2957
open ATG.TwoSorted
open Arithmetic (feval)
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "Q" => expanded_half A C
local notation "I" => expanded_induction A C

def zeroMap : TS
 | 0=>.var 1
 | 1=>.var 0
 | n+2=>.var (n+3)

def firstZeroD : DFormula :=
  dor lowAllD (.ex (dand (dlt (.var 0) (.var 2))
    (dand (.neg (bitD (.var 1) (.var 0))) (substF zeroMap lowAllD))))

def firstZeroSwap : TS
 | 0=>.var 1
 | 1=>.var 0
 | n+2=>.var (n+2)

def firstZeroStepD : DFormula := substF firstZeroSwap firstZeroD

def FirstZeroOrAll (z k:A.α):Prop :=
  LowAll A P z k∨∃p,ltP A p k∧¬(M).bit p z∧LowAll A P z p

include P in
theorem firstZeroExact (z k:A.α)(ρ:A.Env):
    feval E (Arithmetic.push z (Arithmetic.push k ρ)) firstZeroD↔FirstZeroOrAll A P z k:=by
  unfold firstZeroD FirstZeroOrAll
  rw [Arithmetic.dor_eval,lowAllExact A P]
  apply or_congr Iff.rfl
  change (∃p,feval E (Arithmetic.push p (Arithmetic.push z (Arithmetic.push k ρ))) (dand _ _))↔_
  apply exists_congr
  intro p
  rw [Arithmetic.dand_eval,Arithmetic.dand_eval,Arithmetic.dlt_eval E H,Arithmetic.substF_eval]
  have he:Arithmetic.envT E (Arithmetic.push p (Arithmetic.push z (Arithmetic.push k ρ))) zeroMap=
      Arithmetic.push z (Arithmetic.push p ρ):=by
    funext n;rcases n with _|_|n <;> rfl
  rw [he]
  change (ltP A p k∧¬feval E (Arithmetic.push p (Arithmetic.push z (Arithmetic.push k ρ))) (bitD (.var 1) (.var 0))∧feval E (Arithmetic.push z (Arithmetic.push p ρ)) lowAllD)↔_
  rw [lowAllExact A P z p ρ]
  rw [bitD_internal E H Q]
  rfl

include P in
theorem firstZeroStepExact (z k:A.α)(ρ:A.Env):
    feval E (Arithmetic.push k (Arithmetic.push z ρ)) firstZeroStepD↔FirstZeroOrAll A P z k:=by
  unfold firstZeroStepD
  rw [Arithmetic.substF_eval]
  have he:Arithmetic.envT E (Arithmetic.push k (Arithmetic.push z ρ)) firstZeroSwap=
    Arithmetic.push z (Arithmetic.push k ρ):=by
    funext n;rcases n with _|_|n <;> rfl
  rw [he]
  exact firstZeroExact A P z k ρ

include P in
theorem firstZeroAll (z k:A.α):FirstZeroOrAll A P z k:=by
  classical
  let ρ:A.Env:=fun _=>A.zero
  have h0:feval E (Arithmetic.push A.zero (Arithmetic.push z ρ)) firstZeroStepD:=
    (firstZeroStepExact A P z A.zero ρ).mpr (Or.inl (lowZero A P z))
  have hstep:∀j,feval E (Arithmetic.push j (Arithmetic.push z ρ)) firstZeroStepD→
      feval E (Arithmetic.push (A.succ j) (Arithmetic.push z ρ)) firstZeroStepD:=by
    intro j hj
    apply (firstZeroStepExact A P z _ ρ).mpr
    rcases (firstZeroStepExact A P z j ρ).mp hj with h|⟨p,hp,hb,hp'⟩
    · by_cases hb:(M).bit j z
      · exact Or.inl ((lowAllStep A P z j).mpr ⟨h,hb⟩)
      · exact Or.inr ⟨j,lt_self_succ A C j,hb,h⟩
    · exact Or.inr ⟨p,lt_trans A C _ _ _ hp (lt_self_succ A C j),hb,hp'⟩
  exact (firstZeroStepExact A P z k ρ).mp (I firstZeroStepD (Arithmetic.push z ρ) h0 hstep k)

#print axioms firstZeroExact
#print axioms firstZeroStepExact
#print axioms firstZeroAll
end ATG.PAResearch.A3361
namespace ATG.PAResearch.A3361
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533
open ATG.PAResearch.L2541 ATG.PAResearch.L2549 ATG.PAResearch.L2581 ATG.PAResearch.L2781
open ATG.PAResearch.L3229 ATG.PAResearch.A3353
open ATG.PAResearch.NativeDynamic2957
open ATG.TwoSorted
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "Q" => expanded_half A C
local notation "I" => expanded_induction A C

include P in
theorem bitFalseOfDiv (z k:A.α)(h:divRel E Q z k A.zero):¬(M).bit k z:=by
  intro hb
  change BitRel E Q z k at hb
  obtain ⟨y,hy,hrem⟩:=hb
  have he:=div_internal_unique E H I Q z k y A.zero hy h
  rw [he] at hrem
  change (expanded A C).rem A.zero (twoA A)=oneA A at hrem
  rw [rem_zero_two A P] at hrem
  exact (C).noZero A.zero hrem.symm

include P in
theorem lowPivot (z b:A.α)(hz:¬(M).bit b z)(hs:¬(M).bit b (A.succ z)):
    ∃p,ltP A p b∧¬(M).bit p z∧LowAll A P z p:=by
  rcases firstZeroAll A P z b with ha|hh
  · exact False.elim (hs (((carryAll A P b z).1 ha).mpr hz))
  · exact hh

include P in
theorem pivotFlip (z p:A.α)(hp:¬(M).bit p z)(h:LowAll A P z p):
    (M).bit p (A.succ z):=((carryAll A P p z).1 h).mpr hp

include P in
theorem pivotBelow (z p k:A.α)(h:LowAll A P z p)(hk:ltP A k p):
    (M).bit k z∧¬(M).bit k (A.succ z):=by
  have hlow:LowAll A P z k:=fun j hj=>h j (lt_trans A C _ _ _ hj hk)
  exact ⟨h k hk,fun hb=>(((carryAll A P k z).1 hlow).mp hb) (h k hk)⟩

include P in
theorem pivotAbove (z p k:A.α)(hp:¬(M).bit p z)(hk:ltP A p k):
    ((M).bit k z↔(M).bit k (A.succ z)):=by
  exact ((carryAll A P k z).2 (fun h=>hp (h p hk))).symm

-- Exchanging the low and high offsets of a b-bit rank block.
include P in
theorem otherOffset (b j:A.α)(hj:ltP A j b):
    ∃k,ltP A k b∧A.succ (A.add j k)=b:=by
  obtain ⟨k,h⟩:=hj
  rw [(C).addS] at h
  refine ⟨k,⟨j,?_⟩,h⟩
  rw [(C).addS,add_comm A C k j]
  exact h

include P in
theorem exactOffsetRank (b z j k:A.α)(h:A.succ (A.add j k)=b):
    numericRankBit A P b z j↔(M).bit k z:=by
  constructor
  · rintro ⟨k',he,hb⟩
    have hk:=add_cancel_left A C k' k j ((C).inj _ _ (he.trans h.symm))
    exact hk ▸ hb
  · intro hb
    exact ⟨k,h,hb⟩

-- The complementary indices reverse strict order.
include P in
theorem complementaryLt (b j p k r:A.α)
    (hj:A.succ (A.add j k)=b)(hp:A.succ (A.add p r)=b)
    (h:ltP A j p):ltP A r k:=by
  obtain ⟨d,hd⟩:=h
  have he:A.add j k=A.add p r:=(C).inj _ _ (hj.trans hp.symm)
  rw [←hd,add_assoc A C] at he
  have hk:=add_cancel_left A C k _ j he
  exact ⟨d,by rw [add_comm A C];exact hk.symm⟩

include P in
theorem numericAdjacent (q b i:A.α)(hb:b=(M).length (A.succ q))(hi:ltP A i (A.succ q)):
    ∃p,ltP A p b∧
      ¬numericRankBit A P b i p∧numericRankBit A P b (A.succ i) p∧
      (∀j,ltP A j b→ltP A j p→(numericRankBit A P b i j↔numericRankBit A P b (A.succ i) j))∧
      ∀j,ltP A j b→ltP A p j→numericRankBit A P b i j∧¬numericRankBit A P b (A.succ i) j:=by
  obtain ⟨y,hY,_⟩:=pow_graph_total_unique A P (twoA A) b
  have hlen:leP A ((M).length (A.succ q)) b:=by rw [←hb];exact le_refl A C _
  have hw:ltP A (A.succ q) y:=length_numeric_bound A P _ _ _ hY hlen
  have hz:ltP A i y:=lt_trans A C _ _ _ hi hw
  have hs:ltP A (A.succ i) y:=le_lt_trans A C _ _ _ ((succ_le_lt A C _ _).mpr hi) hw
  have hz0:=bitFalseOfDiv A P i b ((numeric_lt_power_iff A P _ _ _ hY).mp hz)
  have hs0:=bitFalseOfDiv A P (A.succ i) b ((numeric_lt_power_iff A P _ _ _ hY).mp hs)
  obtain ⟨r,hr,hBit,hLow⟩:=lowPivot A P i b hz0 hs0
  obtain ⟨p,hp,he⟩:=otherOffset A P b r hr
  rw [add_comm A C r p] at he
  have h0:=exactOffsetRank A P b i p r he
  have h1:=exactOffsetRank A P b (A.succ i) p r he
  refine ⟨p,hp,fun h=>hBit (h0.mp h),h1.mpr (pivotFlip A P i r hBit hLow),?_,?_⟩
  · intro j hj hjp
    obtain ⟨k,hk,hke⟩:=otherOffset A P b j hj
    have hlt:=complementaryLt A P b j p k r hke he hjp
    exact (exactOffsetRank A P b i j k hke).trans ((pivotAbove A P i r k hBit hlt).trans
      (exactOffsetRank A P b (A.succ i) j k hke).symm)
  · intro j hj hpj
    obtain ⟨k,hk,hke⟩:=otherOffset A P b j hj
    have hlt:=complementaryLt A P b p j r k he hke hpj
    obtain ⟨hOld,hNew⟩:=pivotBelow A P i r k hLow hlt
    exact ⟨(exactOffsetRank A P b i j k hke).mpr hOld,
      fun h=>hNew ((exactOffsetRank A P b (A.succ i) j k hke).mp h)⟩

include P in
theorem rankValidAll (q:A.α):
    ∃b R,b=(M).length (A.succ q)∧RankLocal3229 A P q b R∧
      ∀z j,ltP A z (A.succ (A.succ q))→ltP A j b→
        ((M).bit (A.add (A.mul z b) j) R↔numericRankBit A P b z j):=by
  obtain ⟨b,hb,hpos,htop⟩:=numericRankTop A P q
  obtain ⟨R,hR,hrows⟩:=rankWordValid A P q b (fun _=>A.zero) hpos
    (fun j _=>numericRankZero A P b j) htop (fun i hi=>numericAdjacent A P q b i hb hi)
  exact ⟨b,R,hb,hR,hrows⟩

#print axioms bitFalseOfDiv
#print axioms lowPivot
#print axioms pivotFlip
#print axioms pivotBelow
#print axioms pivotAbove
#print axioms otherOffset
#print axioms exactOffsetRank
#print axioms complementaryLt
#print axioms numericAdjacent
#print axioms rankValidAll
end ATG.PAResearch.A3361
