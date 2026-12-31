import QueryRead3431
import ActionUnique3269
namespace ATG.PAResearch.D3444
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549 ATG.PAResearch.L2781
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3237 ATG.PAResearch.L3269
open ATG.PAResearch.ROOT3431 ATG.PAResearch.D3364
open ATG.TwoSorted PaperI.NativeFormula
open scoped Classical
set_option maxHeartbeats 5000000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

-- Actual original native query head at relative h in an offset tape frame.
-- The finite side flag distinguishes equal trit-2 markers L and R.
def VirtualSide3444(n h:A.α)(side:Nat):Prop:=
  (side=0∧h=A.zero)∨(side=1∧ltP A A.zero h∧leP A h n)∨(side=2∧h=A.succ n)
noncomputable def virtualSide3444(n h:A.α):Nat:=
  if h=A.zero then 0 else if h=A.succ n then 2 else 1

include P in
theorem virtualSideExact3444(n h:A.α)(hh:leP A h (A.succ n)):
    VirtualSide3444 A n h (virtualSide3444 A n h):=by
  unfold virtualSide3444 VirtualSide3444
  by_cases hz:h=A.zero
  · simp [hz]
  · by_cases he:h=A.succ n
    · rw [if_neg hz,if_pos he];exact Or.inr (Or.inr ⟨rfl,he⟩)
    · rw [if_neg hz,if_neg he]
      refine Or.inr (Or.inl ⟨rfl,?_ ,?_⟩)
      · exact ((le_lt_or_eq A C _ _).mp (zero_le A C _)).resolve_right (Ne.symm hz)
      · exact (lt_succ_le A C _ _).mp (((le_lt_or_eq A C _ _).mp hh).resolve_right he)

-- Actual physical tape1 trit from the sealed query frame of ROOT3431
-- equals the original native input symbol under the selected side flag.
include P in
theorem virtualRead3444(mx n Q h:A.α)(side:Nat)
    (hs:VirtualSide3444 A n h side):
    ∃v:Nat,v<3 ∧ goodSide side v=true∧
      QV A P mx n (oneA A) Q (num M 1) (A.add (A.succ mx) h)=num M v∧
      inputSymbolI M n h (num M (virtual side v)) Q:=by
  rcases hs with ⟨rfl,rfl⟩|⟨rfl,hh,hl⟩|⟨rfl,rfl⟩
  · refine ⟨2,by decide,rfl,?_,Or.inl ⟨rfl,rfl⟩⟩
    rw [(C).add0];exact queryLeftMarker3431 A P mx n Q _
  · obtain ⟨j,hj,hjn,hq⟩:=queryBackPayload3431 A P mx n Q h hh hl
    by_cases hb:(M).bit j Q
    · refine ⟨1,by decide,rfl,by simpa [hb] using hq,Or.inr (Or.inr ⟨j,lt_le A _ _ hjn,(strictPA3085 A P _ _).mpr hjn,?_,Or.inr ⟨hb,rfl⟩⟩)⟩
      rw [scEq3005 A P];exact hj
    · refine ⟨0,by decide,rfl,by simpa [hb] using hq,Or.inr (Or.inr ⟨j,lt_le A _ _ hjn,(strictPA3085 A P _ _).mpr hjn,?_,Or.inl ⟨hb,?_⟩⟩)⟩
      · rw [scEq3005 A P];exact hj
      · exact zero_add A C _
  · refine ⟨2,by decide,rfl,?_,Or.inr (Or.inl ⟨(scEq3005 A P n).symm,rfl⟩)⟩
    rw [(C).addS,←succ_add A C]
    change QV A P mx n (oneA A) Q (num M 1) (A.add (queryBase3431 A mx) n)=_
    exact queryRightMarker3431 A P mx n Q

-- The scan flag determines when the literal finish row clamps original
-- virtual input. Otherwise move physical tape1 one cell. Nothing depends
-- on external size of the metadata offset or query.
def moving3444(side act:Nat):Bool:= !(act==1 || (act==0 && side==0) || (act==2 && side==2))
include P in
theorem virtualMove3444(mx n h h':A.α)(side act:Nat)(ha:act<3)
    (hs:VirtualSide3444 A n h side)
    (hm:inputMoveI M h h' (num M act) (sc M n)):
    moveI M (A.add (A.succ mx) h) (A.add (A.succ mx) h')
      (num M (if moving3444 side act then act else 1)):=by
  have hne:∀x y:Nat,x≠y→num M x≠num M y:=fun x y h he=>h (numInj2981 A P he)
  have ho: (M).one=num M 1 :=(zero_add A C _).symm
  rcases (show act=0∨act=1∨act=2 by omega) with rfl|rfl|rfl
  · rcases hm with ⟨_,hm⟩|⟨he,_⟩|⟨he,_⟩
    · rcases hs with ⟨rfl,rfl⟩|⟨rfl,hh,hl⟩|⟨rfl,he⟩
      · have he:h'=A.zero:=by
          rcases hm with ⟨_,hh⟩|hh
          · exact hh
          · rw [scEq3005 A P] at hh;exact False.elim (not_lt_zero A C _ (hh.symm ▸ lt_self_succ A C h'))
        subst h';exact Or.inr (Or.inl ⟨ho.symm,rfl⟩)
      · rcases hm with ⟨he,_⟩|he
        · exact False.elim (not_lt_zero A C _ (he ▸ hh))
        · refine Or.inl ⟨rfl,Or.inr ?_⟩
          rw [scEq3005 A P] at he ⊢
          rw [he,(C).addS]
      · rcases hm with ⟨he0,_⟩|hm
        · have hz:A.succ n=A.zero:=he.symm.trans he0
          exact False.elim (not_lt_zero A C _ (hz ▸ succ_pos A C n))
        · refine Or.inl ⟨rfl,Or.inr ?_⟩
          rw [scEq3005 A P] at hm ⊢
          rw [hm,(C).addS]
    · rw [ho] at he;exact False.elim (hne 0 1 (by decide) he)
    · exact False.elim (hne 0 2 (by decide) he)
  · rcases hm with ⟨he,_⟩|⟨_,he⟩|⟨he,_⟩
    · exact False.elim (hne 1 0 (by decide) he)
    · subst h';simp [moving3444];exact Or.inr (Or.inl ⟨ho.symm,rfl⟩)
    · exact False.elim (hne 1 2 (by decide) he)
  · rcases hm with ⟨he,_⟩|⟨he,_⟩|⟨_,hm⟩
    · exact False.elim (hne 2 0 (by decide) he)
    · rw [ho] at he;exact False.elim (hne 2 1 (by decide) he)
    · rcases hs with ⟨rfl,rfl⟩|⟨rfl,hh,hl⟩|⟨rfl,rfl⟩
      · rcases hm with ⟨he,_⟩|⟨_,he⟩
        · rw [scEq3005 A P] at he;exact False.elim (not_lt_zero A C _ (he.symm ▸ succ_pos A C n))
        · refine Or.inr (Or.inr ⟨rfl,?_⟩)
          rw [scEq3005 A P] at he ⊢;rw [he,(C).addS]
      · rcases hm with ⟨he,_⟩|⟨_,he⟩
        · rw [scEq3005 A P] at he;exact False.elim (lt_not_le A C _ _ (lt_self_succ A C n) (he ▸ hl))
        · refine Or.inr (Or.inr ⟨rfl,?_⟩)
          rw [scEq3005 A P] at he ⊢;rw [he,(C).addS]
      · rcases hm with ⟨_,he⟩|⟨he,_⟩
        · subst h';exact Or.inr (Or.inl ⟨ho.symm,rfl⟩)
        · rw [scEq3005 A P] at he
          exact False.elim (lt_irrefl A C _ ((strictPA3085 A P _ _).mp he))

#print axioms virtualSideExact3444
#print axioms virtualRead3444
#print axioms virtualMove3444
end ATG.PAResearch.D3444
