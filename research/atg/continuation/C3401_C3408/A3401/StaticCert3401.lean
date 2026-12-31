import PackedEntry3395
namespace ATG.PAResearch.A3401
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.L3229 ATG.PAResearch.L3237 ATG.PAResearch.L3245 ATG.PAResearch.L3269
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.Z3395
open ATG.PAResearch.A3353 ATG.PAResearch.A3361 ATG.PAResearch.A3369 ATG.PAResearch.A3377
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open Arithmetic (feval)
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C

-- The actual finite static part of the compiled wrapper, at any row ordinal.
include P in
theorem staticPackedRel (ρ:A.Env)(q:A.α)(i:Nat)(hQ:ρ 0=q)(hq:leP A (num M 67) q)(hi:i<2412):
    RowRel A P wrappedRowsD (num M i) ρ (staticVals A P q i)∧
    leP A (staticVals A P q i).d (A.succ q)∧
    (∀u,RowRel A P wrappedRowsD (num M i) ρ u→u=staticVals A P q i):=by
  have hs:=numeralLt A P i 2412 hi
  obtain ⟨v,hvS,hd,ha,huS⟩:=staticLegalUnique A P q (num M i) ρ hQ hq hs
  have hv:RowRel A P wrappedRowsD (num M i) ρ v:=(wrappedExact A P v (num M i) ρ).mpr (Or.inl hvS)
  have hu:∀u,RowRel A P wrappedRowsD (num M i) ρ u→u=v:=by
    intro u hu
    rcases (wrappedExact A P u (num M i) ρ).mp hu with hS|hD
    · exact huS u hS
    · exact False.elim ((lt_not_le A C _ _ hs) (coreRowLarge A P u _ ρ hD))
  let v0:=staticVals A P q i
  have hv0:RowRel A P wrappedRowsD (num M i) ρ v0:=by
    apply (wrappedExact A P v0 _ ρ).mpr
    apply Or.inl
    exact (staticRowsExact A P v0 _ ρ).mpr ⟨i,hi,rfl,by rw [hQ]⟩
  have he:v0=v:=hu v0 hv0
  refine ⟨hv0,?_,fun u hu'=> (hu u hu').trans he.symm⟩
  change leP A v0.d (A.succ q)
  rw [he];exact hd

include P in
theorem staticRowRange(q:A.α)(i:Nat)(hq:leP A (num M 67) q)(hi:i<2412):
    ltP A (num M i) (cnt A P q):=by
  unfold cnt
  have hle:=mul_mono_left A C _ _ (num M 36) hq
  rw [mul_comm A C (num M 36) (num M 67),←numMul2981 A P] at hle
  rw [mul_comm A C (num M 36) q] at hle
  exact lt_le_trans A C _ _ _ (numeralLt A P i 2412 hi) hle

include P in
theorem staticActVal(q:A.α)(i j:Nat)(hj:j<6):actVal A (staticVals A P q i) j=num M (staticAction i j):=by
  interval_cases j <;> rfl

include P in
theorem staticActionRange(i j:Nat)(hi:i<2412)(hj:j<6):staticAction i j<3:=by
  unfold staticAction
  exact Nat.mod_lt _ (by decide)

-- All six literal action trits and destination in the same physical
-- history W. The actual row certificate is derived from packed code e,
-- not assumed.
include P in
theorem staticPackedCert(ρ:A.Env)(q b e W:A.α)(i:Nat)
    (hQ:ρ 0=q)(hb:ρ 1=b)(hWidth:b=(M).length (A.succ q))(hq:leP A (num M 67) q)
    (h:RowBits A P wrappedRowsD ρ q b e)(hR:RankLocal3229 A P q b W)(hi:i<2412):
    leP A (staticDestV A P q i) (A.succ q)∧
    (∀j,ltP A j b→((M).bit (A.add (sCodeRow M q b (num M i)) j) e↔
      rankBit3229 A P W b (staticDestV A P q i) j))∧
    (∀j:Nat,j<6→pairAtI M e (sAction M q b (num M i) (num M j)) (num M (staticAction i j))):=by
  obtain ⟨hv,hd,hu⟩:=staticPackedRel A P ρ q i hQ hq hi
  have hr:=staticRowRange A P q i hq hi
  refine ⟨hd,destFromBits A P wrappedRowsD ρ q b e W _ _ hb hWidth h hr hR hv hu hd,?_⟩
  intro j hj
  exact actionFromBits A P wrappedRowsD ρ q b e _ _ hb h hr hv hu j _ hj
    (staticActionRange A P i j hi hj) (staticActVal A P q i j hj)

include P in
theorem staticScanNum(s a w v:Nat):sScanRow M (num M s) (num M a) (num M w) (num M v)=num M (36*s+9*a+3*w+v):=by
  unfold sScanRow
  change A.add (A.mul (num M s) (num M 36))
    (A.add (A.mul (num M 3) (A.add (A.mul (num M 3) (num M a)) (num M w))) (num M v))=_
  repeat first | rw [←numMul2981 A P] | rw [←numAdd2973 A P]
  congr 1
  omega

#print axioms staticPackedRel
#print axioms staticRowRange
#print axioms staticActVal
#print axioms staticActionRange
#print axioms staticPackedCert
#print axioms staticScanNum
end ATG.PAResearch.A3401
