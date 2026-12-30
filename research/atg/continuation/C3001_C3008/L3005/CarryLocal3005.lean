import PhysicalTable3005
import Shape2997
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.NativeDynamic2957 ATG.PaperII.NativeStateSix2949
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.NativeSATCode
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "q" => num M 66
local notation "b" => num M 7
local notation "codeW" => embedWord2973 A nativeWord

include P in
theorem scEq3005(z:A.α):sc M z=A.succ z:=add_one A C z

include P in
theorem inputActual3005(n h F:A.α)(hh:leP A h (A.succ n)):
    ∃a:Nat,a<4∧inputSymbolI M n h (num M a) F:=by
  rcases zero_or_succ A C h with rfl|⟨j,rfl⟩
  · exact ⟨0,by decide,Or.inl ⟨rfl,rfl⟩⟩
  · have hj:leP A j n:=by
      obtain ⟨d,hd⟩:=hh
      rw [succ_add A C] at hd
      exact ⟨d,(C).inj _ _ hd⟩
    rcases (le_lt_or_eq A C _ _).mp hj with hjlt|rfl
    · have hjI:ltI M j n:=⟨hj,fun he=>lt_irrefl A C j (he.symm ▸ hjlt)⟩
      by_cases hb:(M).bit j F
      · exact ⟨2,by decide,Or.inr (Or.inr ⟨j,hj,hjI,(scEq3005 A P j).symm,Or.inr ⟨hb,rfl⟩⟩)⟩
      · exact ⟨1,by decide,Or.inr (Or.inr ⟨j,hj,hjI,(scEq3005 A P j).symm,Or.inl ⟨hb,zero_add A C _⟩⟩)⟩
    · exact ⟨3,by decide,Or.inr (Or.inl ⟨(scEq3005 A P j).symm,rfl⟩)⟩

-- All states, heads and cells in this predicate are the actual literal
-- historical fields of W (specified for two consecutive rows only).
def CarryFields3005(n T x h i k W:A.α):Prop:=
  (M).bit (stateAtI M q b n T i (num M 6)) W∧
  (M).bit (stateAtI M q b n T (sc M i) (num M 6)) W∧
  (M).bit (inputAtI M q b n T i h) W∧
  (M).bit (inputAtI M q b n T (sc M i) h) W∧
  (M).bit (headAtI M q b n T i A.zero (A.succ k)) W∧
  (M).bit (headAtI M q b n T (sc M i) A.zero (A.succ (A.succ k))) W∧
  (∀j,ltP A A.zero j→ltP A j (num M 5)→
      (M).bit (headAtI M q b n T i j A.zero) W∧
      (M).bit (headAtI M q b n T (sc M i) j A.zero) W)∧
  (∀j p,ltP A A.zero j→ltP A j (num M 5)→leP A p T→
      pairAtI M W (cellAtI M q b n T i j p) A.zero∧
      pairAtI M W (cellAtI M q b n T (sc M i) j p) A.zero)∧
  linkedTape2957 A P q b n T i x k W∧linkedTape2957 A P q b n T (sc M i) x (A.succ k) W

include P in
theorem carryZeroRead3005(n T x i k W:A.α)(hk:ltP A k n)(hp:leP A (A.succ k) T)
    (hx:(M).bit k x)(ht:linkedTape2957 A P q b n T i x k W):
    pairAtI M W (cellAtI M q b n T i A.zero (A.succ k)) (num M 2):=by
  obtain ⟨hlo,hhi⟩:=ht _ hp
  exact Or.inr (Or.inr ⟨rfl,hlo.mpr ((tapeAtTrue2949 A P _ _ _ _ hk).mpr ⟨le_refl A C _,hx⟩),
    fun hb=>((tapeAtFalse2949 A P _ _ _ _ hk).mp (hhi.mp hb)) ⟨le_refl A C _,hx⟩⟩)

include P in
theorem blankUpdate3005(n T i j W:A.α)
    (hb:∀p,leP A p T→pairAtI M W (cellAtI M q b n T i j p) A.zero∧
      pairAtI M W (cellAtI M q b n T (sc M i) j p) A.zero):
    workUpdateI M q b n T i j A.zero A.zero W:=by
  intro p hp
  obtain ⟨h0,h1⟩:=hb p hp
  have split(c:A.α)(hc:pairAtI M W c A.zero):
      ¬(M).bit c W∧¬(M).bit (sc M c) W:=by
    rcases hc with ⟨_,hl,hh⟩|⟨he,_,_⟩|⟨he,_,_⟩
    · exact ⟨hl,hh⟩
    · exact False.elim ((C).noZero _ he.symm)
    · have he':num M 0=num M 2:=he
      exact False.elim ((by decide : (0:Nat)≠2) (numInj2981 A P he'))
  obtain ⟨hlo,hhi⟩:=split _ h0
  obtain ⟨hlo',hhi'⟩:=split _ h1
  exact ⟨fun _=>h1,fun _=>⟨⟨fun h=>False.elim (hlo h),fun h=>False.elim (hlo' h)⟩,
    ⟨fun h=>False.elim (hhi h),fun h=>False.elim (hhi' h)⟩⟩⟩

#print axioms scEq3005
#print axioms inputActual3005
#print axioms carryZeroRead3005
#print axioms blankUpdate3005
end ATG.PAResearch.L2781
