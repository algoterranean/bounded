import SearchInitGeometry3403
import WrapAll3377
namespace ATG.PAResearch.Z3403
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.L3229 ATG.PAResearch.L3245 ATG.PAResearch.L3253
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3379 ATG.PAResearch.ROOT3399
open ATG.PAResearch.A3377
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open Arithmetic (feval)
set_option maxHeartbeats 7000000
set_option maxRecDepth 20000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "I" => sInputBase A P
local notation "H" => sHeadBase M
local notation "K" => sCellBase M
local notation "O" => sOutBase M
local notation "L" => sBitBase A P

noncomputable def hot0(q n T:A.α):A.α:=sHeadOff A P q n T A.zero A.zero
noncomputable def hot1(q n T:A.α):A.α:=sHeadOff A P q n T (num M 1) A.zero

def InitHot(q n T a:A.α):Prop:=
  a=A.zero∨a=I q∨a=hot0 A P q n T∨a=hot1 A P q n T∨a=O q n T

-- literal parameter env [off,row,R,inputBase,head0,head1,outBase]
def initialHotD:DFormula:=
  dor (.eq (.var 0) .zero) (dor (.eq (.var 0) (.var 3))
    (dor (.eq (.var 0) (.var 4)) (dor (.eq (.var 0) (.var 5)) (.eq (.var 0) (.var 6)))))
noncomputable def hotEnv(q n T R:A.α):A.Env:=fun i=>if i=0 then R else if i=1 then I q
  else if i=2 then hot0 A P q n T else if i=3 then hot1 A P q n T else O q n T

include P in
theorem initialHotExact(q n T R i a:A.α):
    feval E (Arithmetic.push a (Arithmetic.push i (hotEnv A P q n T R))) initialHotD↔InitHot A P q n T a:=by
  simp [initialHotD,Arithmetic.dor_eval,InitHot,hotEnv,Arithmetic.push,Arithmetic.feval,Arithmetic.teval]
  rfl

include P in
theorem rangeApart(lo a hi lo' b hi':A.α)(h:InRange A lo a hi)(h':InRange A lo' b hi')(hh:leP A hi lo'):a≠b:=
  fun he=>lt_not_le A C _ _ h.2 (le_trans A C _ _ _ hh (he.symm ▸ h'.1))

include P in
theorem hotRanks(q n T:A.α):
    InRange A A.zero A.zero (I q)∧InRange A (I q) (I q) (H q n)∧
    InRange A (H q n) (hot0 A P q n T) (K q n T)∧
    InRange A (H q n) (hot1 A P q n T) (K q n T)∧
    InRange A (O q n T) (O q n T) (L q n T):=by
  have hI:=inputRange A P q n A.zero (zero_le A C _)
  unfold sInputOff at hI;rw [(C).add0] at hI
  have hO:=lenRange A P q n T A.zero (zero_le A C _)
  unfold sLenOff at hO;rw [(C).add0] at hO
  refine ⟨stateRange A P q A.zero (zero_le A C _),hI,?_,?_,hO⟩
  · exact headRange A P q n T A.zero A.zero (by exact numeralLt A P 0 2 (by decide)) (zero_le A C _)
  · exact headRange A P q n T (num M 1) A.zero (by exact numeralLt A P 1 2 (by decide)) (zero_le A C _)

include P in
theorem stateHot(q n T s:A.α)(hs:leP A s (sc M q)):
    InitHot A P q n T s↔s=A.zero:=by
  obtain ⟨h0,hI,hH0,hH1,hO⟩:=hotRanks A P q n T
  have h:=stateRange A P q s hs
  have iH:leP A (I q) (H q n):=add_ge_left A _ _
  have hK:leP A (H q n) (K q n T):=add_ge_left A _ _
  have kO:leP A (K q n T) (O q n T):=add_ge_left A _ _
  have neI:=rangeApart A P _ _ _ _ _ _ h hI (le_refl A C _)
  have neH0:=rangeApart A P _ _ _ _ _ _ h hH0 iH
  have neH1:=rangeApart A P _ _ _ _ _ _ h hH1 iH
  have neO:=rangeApart A P _ _ _ _ _ _ h hO (le_trans A C _ _ _ iH (le_trans A C _ _ _ hK kO))
  unfold InitHot
  tauto

include P in
theorem inputHot(q n T s:A.α)(hs:leP A s (sc M n)):
    InitHot A P q n T (sInputOff A P q s)↔s=A.zero:=by
  obtain ⟨h0,hI,hH0,hH1,hO⟩:=hotRanks A P q n T
  have h:=inputRange A P q n s hs
  have hK:leP A (H q n) (K q n T):=add_ge_left A _ _
  have kO:leP A (K q n T) (O q n T):=add_ge_left A _ _
  have ne0: sInputOff A P q s≠A.zero := (rangeApart A P _ _ _ _ _ _ h0 h (le_refl A C _)).symm
  have neH0:=rangeApart A P _ _ _ _ _ _ h hH0 (le_refl A C _)
  have neH1:=rangeApart A P _ _ _ _ _ _ h hH1 (le_refl A C _)
  have neO:=rangeApart A P _ _ _ _ _ _ h hO (le_trans A C _ _ _ hK kO)
  have e:sInputOff A P q s=I q↔s=A.zero:=by
    unfold sInputOff
    constructor
    · intro hh;apply add_cancel_left A C _ _ (I q);rwa [(C).add0]
    · intro hh;rw [hh,(C).add0]
  unfold InitHot
  tauto

include P in
theorem headHot(q n T j p:A.α)(hj:ltP A j (num M 2))(hp:leP A p T):
    InitHot A P q n T (sHeadOff A P q n T j p)↔p=A.zero:=by
  obtain ⟨h0,hI,hH0,hH1,hO⟩:=hotRanks A P q n T
  have h:=headRange A P q n T j p hj hp
  have iH:leP A (I q) (H q n):=add_ge_left A _ _
  have kO:leP A (K q n T) (O q n T):=add_ge_left A _ _
  have ne0: sHeadOff A P q n T j p≠A.zero :=(rangeApart A P _ _ _ _ _ _ h0 h iH).symm
  have neI: sHeadOff A P q n T j p≠I q :=(rangeApart A P _ _ _ _ _ _ hI h (le_refl A C _)).symm
  have neO:=rangeApart A P _ _ _ _ _ _ h hO kO
  unfold InitHot
  constructor
  · rintro (h0'|hI'|hH'|hH'|hO')
    · exact False.elim (ne0 h0')
    · exact False.elim (neI hI')
    · exact (headOffInj A P q n T j p A.zero A.zero hp (zero_le A C _) hH').2
    · exact (headOffInj A P q n T j p (num M 1) A.zero hp (zero_le A C _) hH').2
    · exact False.elim (neO hO')
  · intro he
    subst p
    obtain ⟨i,hi,hj'⟩:=finiteIndex2973 A P j 2 (lt_le A _ _ hj)
    have hi':i<2:=by
      by_contra hn
      have he:i=2:=by omega
      rw [hj',he] at hj
      exact lt_irrefl A C _ hj
    subst j
    interval_cases i
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))

include P in
theorem cellHot(q n T j p r:A.α)(hj:ltP A j (num M 2))(hp:leP A p T)(hr:ltP A r (num M 2)):
    ¬InitHot A P q n T (sCellOff A P q n T j p r):=by
  obtain ⟨h0,hI,hH0,hH1,hO⟩:=hotRanks A P q n T
  have h:=cellRange A P q n T j p r hj hp hr
  have iH:leP A (I q) (H q n):=add_ge_left A _ _
  have hK:leP A (H q n) (K q n T):=add_ge_left A _ _
  have ne0: sCellOff A P q n T j p r≠A.zero :=(rangeApart A P _ _ _ _ _ _ h0 h (le_trans A C _ _ _ iH hK)).symm
  have neI: sCellOff A P q n T j p r≠I q :=(rangeApart A P _ _ _ _ _ _ hI h hK).symm
  have neH0: sCellOff A P q n T j p r≠hot0 A P q n T :=(rangeApart A P _ _ _ _ _ _ hH0 h (le_refl A C _)).symm
  have neH1: sCellOff A P q n T j p r≠hot1 A P q n T :=(rangeApart A P _ _ _ _ _ _ hH1 h (le_refl A C _)).symm
  have neO:=rangeApart A P _ _ _ _ _ _ h hO (le_refl A C _)
  unfold InitHot
  tauto

include P in
theorem lenHot(q n T l:A.α)(hl:leP A l T):
    InitHot A P q n T (sLenOff A P q n T l)↔l=A.zero:=by
  obtain ⟨h0,hI,hH0,hH1,hO⟩:=hotRanks A P q n T
  have h:=lenRange A P q n T l hl
  have iH:leP A (I q) (H q n):=add_ge_left A _ _
  have hK:leP A (H q n) (K q n T):=add_ge_left A _ _
  have kO:leP A (K q n T) (O q n T):=add_ge_left A _ _
  have ne0: sLenOff A P q n T l≠A.zero :=(rangeApart A P _ _ _ _ _ _ h0 h (le_trans A C _ _ _ iH (le_trans A C _ _ _ hK kO))).symm
  have neI: sLenOff A P q n T l≠I q :=(rangeApart A P _ _ _ _ _ _ hI h (le_trans A C _ _ _ hK kO)).symm
  have neH0: sLenOff A P q n T l≠hot0 A P q n T :=(rangeApart A P _ _ _ _ _ _ hH0 h kO).symm
  have neH1: sLenOff A P q n T l≠hot1 A P q n T :=(rangeApart A P _ _ _ _ _ _ hH1 h kO).symm
  have e:sLenOff A P q n T l=O q n T↔l=A.zero:=by
    unfold sLenOff;constructor
    · intro he;apply add_cancel_left A C _ _ (O q n T);rwa [(C).add0]
    · intro he;rw [he,(C).add0]
  unfold InitHot
  tauto

include P in
theorem bitHot(q n T l:A.α)(hl:leP A l T):
    ¬InitHot A P q n T (sBitOff A P q n T l):=by
  obtain ⟨h0,hI,hH0,hH1,hO⟩:=hotRanks A P q n T
  have h:=bitRange A P q n T l hl
  have iH:leP A (I q) (H q n):=add_ge_left A _ _
  have hK:leP A (H q n) (K q n T):=add_ge_left A _ _
  have kO:leP A (K q n T) (O q n T):=add_ge_left A _ _
  have oL:leP A (O q n T) (L q n T):=add_ge_left A _ _
  have ne0: sBitOff A P q n T l≠A.zero :=(rangeApart A P _ _ _ _ _ _ h0 h (le_trans A C _ _ _ iH (le_trans A C _ _ _ hK (le_trans A C _ _ _ kO oL)))).symm
  have neI: sBitOff A P q n T l≠I q :=(rangeApart A P _ _ _ _ _ _ hI h (le_trans A C _ _ _ hK (le_trans A C _ _ _ kO oL))).symm
  have neH0: sBitOff A P q n T l≠hot0 A P q n T :=(rangeApart A P _ _ _ _ _ _ hH0 h (le_trans A C _ _ _ kO oL)).symm
  have neH1: sBitOff A P q n T l≠hot1 A P q n T :=(rangeApart A P _ _ _ _ _ _ hH1 h (le_trans A C _ _ _ kO oL)).symm
  have neO: sBitOff A P q n T l≠O q n T :=(rangeApart A P _ _ _ _ _ _ hO h (le_refl A C _)).symm
  unfold InitHot
  tauto

#print axioms initialHotExact
#print axioms hotRanks
#print axioms stateHot
#print axioms inputHot
#print axioms headHot
#print axioms cellHot
#print axioms lenHot
#print axioms bitHot
end ATG.PAResearch.Z3403
