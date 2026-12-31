import DestTable3523
import StageSum3338
namespace ATG.PAResearch.Z3523
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2781 ATG.PAResearch.L3338
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.D3356
open ATG.TwoSorted PaperI.NativeFormula
open Arithmetic (feval teval beta push)
set_option maxRecDepth 20000
set_option maxHeartbeats 10000000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "B" => expanded_beta A C
open scoped Classical

-- A3326 exact expanded row: tag (2), unary destination (2*z if live),
-- delimiter (2), six actual action pairs (12). Terminal rows omit unary.
noncomputable def rowLen3523(q z:A.α):A.α:=
 A.add (num M 16) (if ltP A z q then A.mul (num M 2) z else A.zero)
def rowLenD3523(q z u v:PATerm):DFormula:=
 dor (dand (dlt z q) (.eq v (.add u (.add (coeffT3356 16) (.mul (coeffT3356 2) z)))))
     (dand (.neg (dlt z q)) (.eq v (.add u (coeffT3356 16))))
include P in
theorem rowLenExact3523(ρ:A.Env)(q z u v:PATerm):
 feval E ρ (rowLenD3523 q z u v)↔teval E ρ v=A.add (teval E ρ u) (rowLen3523 A P (teval E ρ q) (teval E ρ z)):=by
 unfold rowLenD3523 rowLen3523
 rw [Arithmetic.dor_eval,Arithmetic.dand_eval,Arithmetic.dand_eval,Arithmetic.dlt_eval E H]
 change ((ltP A (teval E ρ z) (teval E ρ q)∧_)∨(¬feval E ρ (dlt z q)∧_))↔_
 rw [Arithmetic.dlt_eval E H]
 change (_∧teval E ρ v=teval E ρ (.add u (.add (coeffT3356 16) (.mul (coeffT3356 2) z)))∨_∧teval E ρ v=teval E ρ (.add u (coeffT3356 16)))↔_
 simp only [Arithmetic.teval,coeffTExact3356 A P]
 change ((ltP A (teval E ρ z) (teval E ρ q)∧teval E ρ v=A.add (teval E ρ u) (A.add (num M 16) (A.mul (num M 2) (teval E ρ z))))∨(¬ltP A (teval E ρ z) (teval E ρ q)∧teval E ρ v=A.add (teval E ρ u) (num M 16)))↔_
 by_cases hz:ltP A (teval E ρ z) (teval E ρ q) <;> simp [hz,(C).add0]

-- free [i,b,a,k,R,da,dc,q]; witnesses z,u,v.
def offStepD3523:DFormula:=.ex (.ex (.ex
 (dand (dbeta (.var 8) (.var 9) (.var 3) (.var 2))
 (dand (dbeta (.var 5) (.var 4) (.var 3) (.var 1))
 (dand (dbeta (.var 5) (.var 4) (.succ (.var 3)) (.var 0))
   (rowLenD3523 (.var 10) (.var 2) (.var 1) (.var 0)))))))
def offBaseEnv3523(R da dc q:A.α):A.Env :=fun j=>match j with |0=>R|1=>da|2=>dc|_=>q
def offPrefixD3523:DFormula:=
 .imp (dle (.var 0) (.var 1)) (.ex (.ex
   (dand (dbeta (.var 1) (.var 0) .zero .zero)
     (dallBelow (.var 2) offStepD3523))))
def Offsets3523(da dc q k a b:A.α):Prop:=
 beta E a b A.zero=A.zero∧∀i,ltP A i k→
  beta E a b (A.succ i)=A.add (beta E a b i) (rowLen3523 A P q (beta E da dc i))

include P in
theorem offStepExact3523(R da dc q k a b i:A.α):
 feval E (Arithmetic.push i (Arithmetic.push b (Arithmetic.push a (Arithmetic.push k (offBaseEnv3523 A R da dc q))))) offStepD3523↔
 beta E a b (A.succ i)=A.add (beta E a b i) (rowLen3523 A P q (beta E da dc i)):=by
 unfold offStepD3523
 change (∃z u v,feval E _ (dand _ _))↔_
 simp only [Arithmetic.dand_eval,Arithmetic.dbeta_eval E H,rowLenExact3523 A P,
  Arithmetic.teval,Arithmetic.push,offBaseEnv3523]
 constructor
 · rintro ⟨z,u,v,rfl,rfl,rfl,h⟩;exact h
 · intro h;exact ⟨_,_,_,rfl,rfl,rfl,h⟩

include P in
theorem offPrefixExact3523(R da dc q k:A.α):
 feval E (Arithmetic.push k (offBaseEnv3523 A R da dc q)) offPrefixD3523↔
 (leP A k R→∃a b,Offsets3523 A P da dc q k a b):=by
 unfold offPrefixD3523
 change (feval E _ (dle _ _)→∃a b,feval E _ (dand _ _))↔_
 rw [Arithmetic.dle_eval E H]
 apply imp_congr_right
 intro hk
 apply exists_congr;intro a
 apply exists_congr;intro b
 rw [Arithmetic.dand_eval,Arithmetic.dbeta_eval E H,Arithmetic.dallBelow_eval E H]
 unfold Offsets3523
 apply and_congr
 · exact eq_comm
 · apply forall_congr';intro i
   apply imp_congr Iff.rfl (offStepExact3523 A P R da dc q k a b i)

-- Literal internally long offset recurrence, constructed using PA's
-- beta extension, not an externally finite list of machine rows.
include P in
theorem actualOffsets3523(R da dc q:A.α):
 ∃a b,Offsets3523 A P da dc q R a b:=by
 let ρ:=offBaseEnv3523 A R da dc q
 have hb:feval E (Arithmetic.push A.zero ρ) offPrefixD3523:=by
   apply (offPrefixExact3523 A P _ _ _ _ _).mpr
   intro _
   obtain ⟨a,b,he⟩:=(B).singleton A.zero
   exact ⟨a,b,he,fun i hi=>False.elim (not_lt_zero A C _ hi)⟩
 have hs(k:A.α)(h:feval E (Arithmetic.push k ρ) offPrefixD3523):feval E (Arithmetic.push (A.succ k) ρ) offPrefixD3523:=by
   apply (offPrefixExact3523 A P _ _ _ _ _).mpr
   intro hk
   have hlt:ltP A k R:=(succ_le_lt A C _ _).mp hk
   obtain ⟨a,b,h0,hstep⟩:=(offPrefixExact3523 A P _ _ _ _ _).mp h (lt_le A _ _ hlt)
   obtain ⟨a',b',hkeep,hnew⟩:=(B).append a b k (A.add (beta E a b k) (rowLen3523 A P q (beta E da dc k)))
   refine ⟨a',b', (hkeep A.zero (zero_le A C _)).trans h0,?_⟩
   intro i hi
   rcases ((H).ltSucc _ _).mp hi with hlt'|rfl
   · rw [hkeep _ ((succ_le_lt A C _ _).mpr hlt'),hkeep _ (lt_le A _ _ hlt')]
     exact hstep i hlt'
   · change beta E a' b' (A.succ i)=A.add (beta E a b i) (rowLen3523 A P q (beta E da dc i)) at hnew
     rw [hnew,hkeep _ (le_refl A C _)]
 exact (offPrefixExact3523 A P _ _ _ _ _).mp (expanded_induction A C offPrefixD3523 ρ hb hs R) (le_refl A C _)

include P in
theorem offsetBound3523(R da dc q a b:A.α)
 (ho:Offsets3523 A P da dc q R a b):
 leP A (beta E a b R) (A.mul R (A.add (num M 16) (A.mul (num M 2) q))):=by
 apply stageSum3338 A P R a b _ ho.1
 intro i hi
 rw [ho.2 i hi]
 apply add_mono_left A C
 unfold rowLen3523
 apply add_mono_left A C
 split
 · next h => exact mul_mono_left A C _ _ _ (lt_le A _ _ h)
 · exact zero_le A C _
#print axioms rowLenExact3523
#print axioms offStepExact3523
#print axioms offPrefixExact3523
#print axioms actualOffsets3523
#print axioms offsetBound3523
end ATG.PAResearch.Z3523
namespace ATG.PAResearch.Z3523
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549 ATG.PAResearch.L2781 ATG.PAResearch.L3229
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3379 ATG.PAResearch.D3356
open ATG.TwoSorted PaperI.NativeFormula
open Arithmetic (feval teval push)
set_option maxRecDepth 20000
set_option maxHeartbeats 10000000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "Q" => expanded_half A C

-- Actual A3326/interp.expanded physical row bits in MSB-first loader order.
-- tag 00/01/10, unary 01^d, delimiter 10, then the six original bit pairs.
-- Free [j,z,q,b,e,r,d].
open scoped Classical
def RowBit3523(j z q b e r d:A.α):Prop:=
 (j=A.zero∧z=A.succ q)∨(j=num M 1∧z=q)∨
 (∃i,ltP A i d∧j=A.add (num M 3) (A.mul (num M 2) i))∨
 (j=A.add (num M 2) (A.mul (num M 2) d))∨
 (∃k,ltP A k (num M 12)∧j=A.add (A.add (num M 4) (A.mul (num M 2) d)) k∧
    (M).bit (A.add (A.add (sCodeRow M q b r) b) k) e)

def rowBitD3523:DFormula:=
 dor (dand (.eq (.var 0) .zero) (.eq (.var 1) (.succ (.var 2))))
 (dor (dand (.eq (.var 0) (coeffT3356 1)) (.eq (.var 1) (.var 2)))
 (dor (.ex (dand (dlt (.var 0) (.var 7))
     (.eq (.var 1) (.add (coeffT3356 3) (.mul (coeffT3356 2) (.var 0))))))
 (dor (.eq (.var 0) (.add (coeffT3356 2) (.mul (coeffT3356 2) (.var 6))))
   (.ex (dand (dlt (.var 0) (coeffT3356 12))
        (dand (.eq (.var 1) (.add (.add (coeffT3356 4) (.mul (coeffT3356 2) (.var 7))) (.var 0)))
          (bitD (.var 5) (.add (.add (searchRowT3523 (.var 3) (.var 4) (.var 6)) (.var 4)) (.var 0)))))))))

include P in
theorem rowBitExact3523(ρ:A.Env):
 feval E ρ rowBitD3523↔RowBit3523 A P (ρ 0) (ρ 1) (ρ 2) (ρ 3) (ρ 4) (ρ 5) (ρ 6):=by
 unfold rowBitD3523 RowBit3523
 simp only [Arithmetic.dor_eval,Arithmetic.dand_eval]
 apply or_congr Iff.rfl
 apply or_congr
 · simp only [Arithmetic.feval,coeffTExact3356 A P,Arithmetic.teval]
 · apply or_congr
   · change (∃i,feval E (Arithmetic.push i ρ) (dand _ _))↔_
     simp only [Arithmetic.dand_eval,Arithmetic.dlt_eval E H,Arithmetic.feval,Arithmetic.teval,coeffTExact3356 A P];rfl
   · apply or_congr
     · simp only [Arithmetic.feval,Arithmetic.teval,coeffTExact3356 A P];rfl
     · change (∃k,feval E (Arithmetic.push k ρ) (dand _ _))↔_
       simp only [Arithmetic.dand_eval,Arithmetic.dlt_eval E H,bitD_internal E H Q,Arithmetic.teval,searchRowExact3523 A P,coeffTExact3356 A P]
       simp only [Arithmetic.feval,Arithmetic.teval,coeffTExact3356 A P]
       rfl

-- Numeric candidate words have a leading marker and MSB-first physical
-- payload. Reverse index, not little-endian concatenation.
-- Free [idx,L,z,q,b,e,r,d], existential j.
def rowReverseMap3523:TS:=fun k=>if k=0 then .var 0 else .var (k+2)
def rowReverseD3523:DFormula:=
 .ex (dand (.eq (.add (.var 0) (.succ (.var 1))) (.var 2))
   (substF rowReverseMap3523 rowBitD3523))
def rowReverseEnv3523(L z q b e r d:A.α):A.Env:=fun k=>match k with |0=>L|1=>z|2=>q|3=>b|4=>e|5=>r|_=>d

include P in
theorem rowReverseExact3523(L z q b e r d idx:A.α):
 feval E (Arithmetic.push idx (rowReverseEnv3523 A L z q b e r d)) rowReverseD3523↔
  ∃j,A.add j (A.succ idx)=L∧RowBit3523 A P j z q b e r d:=by
 unfold rowReverseD3523
 change (∃j,feval E (Arithmetic.push j (Arithmetic.push idx (rowReverseEnv3523 A L z q b e r d))) (dand _ _))↔_
 simp only [Arithmetic.dand_eval,Arithmetic.substF_eval,rowBitExact3523 A P,Arithmetic.feval,Arithmetic.teval,rowReverseMap3523,Arithmetic.envT]
 rfl

include P in
theorem actualExpandedRow3523(q b e r z:A.α):
 ∃p, let d:=if ltP A z q then z else A.zero
     let L:=A.add (num M 16) (A.mul (num M 2) d)
     (M).length p=A.succ L∧(M).bit L p∧
     ∀j idx,ltP A idx L→A.add j (A.succ idx)=L→
       ((M).bit idx p↔RowBit3523 A P j z q b e r d):=by
 classical
 let d:=if ltP A z q then z else A.zero
 let L:=A.add (num M 16) (A.mul (num M 2) d)
 obtain ⟨p,hL,hb,hm⟩:=actual_marked_comprehension A P rowReverseD3523 L (rowReverseEnv3523 A L z q b e r d)
 refine ⟨p,hL,hm,?_⟩
 intro j idx hi he
 rw [hb idx hi,rowReverseExact3523 A P]
 constructor
 · rintro ⟨j',he',h⟩
   have hj:j'=j:=by
     apply add_cancel_left A C _ _ (A.succ idx)
     rw [add_comm A C (A.succ idx) j',add_comm A C (A.succ idx) j,he',he]
   rwa [hj] at h
 · intro h;exact ⟨j,he,h⟩
#print axioms rowBitExact3523
#print axioms rowReverseExact3523
#print axioms actualExpandedRow3523
end ATG.PAResearch.Z3523
