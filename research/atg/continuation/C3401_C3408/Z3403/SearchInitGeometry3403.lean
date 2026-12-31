import SearchPrefix3399
import StaticKeep3253
namespace ATG.PAResearch.Z3403
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.L3229 ATG.PAResearch.L3245 ATG.PAResearch.L3253
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3379 ATG.PAResearch.ROOT3399
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
set_option maxHeartbeats 7000000
set_option maxRecDepth 20000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

noncomputable def sInputBase(q:A.α):A.α:=A.add q (num M 2)
noncomputable def sInputOff(q h:A.α):A.α:=A.add (sInputBase A P q) h
noncomputable def sHeadOff(q n T j p:A.α):A.α:=A.add (sHeadBase M q n) (A.add (A.mul j (sc M T)) p)
noncomputable def sCellOff(q n T j p r:A.α):A.α:=A.add (sCellBase M q n T) (A.add (A.mul (num M 2) (A.add (A.mul j (sc M T)) p)) r)
noncomputable def sLenOff(q n T l:A.α):A.α:=A.add (sOutBase M q n T) l
noncomputable def sBitBase(q n T:A.α):A.α:=A.add (sOutBase M q n T) (sc M T)
noncomputable def sBitOff(q n T l:A.α):A.α:=A.add (sBitBase A P q n T) l

def InRange(lo x hi:A.α):Prop:=leP A lo x∧ltP A x hi

include P in
theorem inputBaseSucc(q:A.α):sInputBase A P q=A.succ (sc M q):=qSizeSucc3245 A P q

include P in
theorem stateRange(q s:A.α)(hs:leP A s (sc M q)):InRange A A.zero s (sInputBase A P q):=
  ⟨zero_le A C _,(inputBaseSucc A P q).symm ▸ (lt_succ_le A C _ _).mpr hs⟩

include P in
theorem inputRange(q n h:A.α)(hh:leP A h (sc M n)):
    InRange A (sInputBase A P q) (sInputOff A P q h) (sHeadBase M q n):=by
  refine ⟨add_ge_left A _ _,?_⟩
  unfold sInputOff sInputBase sHeadBase
  change ltP A (A.add (A.add q (num M 2)) h) (A.add (A.add q (num M 2)) (A.add n (num M 2)))
  have hn:A.add n (num M 2)=A.succ (sc M n):=inputBaseSucc A P n
  exact add_lt_mono_left A C _ _ _ (hn.symm ▸ (lt_succ_le A C _ _).mpr hh)

include P in
theorem headRange(q n T j p:A.α)(hj:ltP A j (num M 2))(hp:leP A p T):
    InRange A (sHeadBase M q n) (sHeadOff A P q n T j p) (sCellBase M q n T):=by
  refine ⟨add_ge_left A _ _,?_⟩
  have h:=rowAddrBound2965 A P (sHeadBase M q n) (sc M T) (num M 2) j p hj (by rw [scEq3005 A P];exact (lt_succ_le A C _ _).mpr hp)
  unfold rowAddr2965 at h
  rw [add_assoc A C] at h
  exact h

include P in
theorem cellRange(q n T j p r:A.α)(hj:ltP A j (num M 2))(hp:leP A p T)(hr:ltP A r (num M 2)):
    InRange A (sCellBase M q n T) (sCellOff A P q n T j p r) (sOutBase M q n T):=by
  refine ⟨add_ge_left A _ _,?_⟩
  have h:=rowAddrBound2965 A P A.zero (sc M T) (num M 2) j p hj (by rw [scEq3005 A P];exact (lt_succ_le A C _ _).mpr hp)
  unfold rowAddr2965 at h
  rw [zero_add A C,zero_add A C] at h
  have h':=rowAddrBound2965 A P (sCellBase M q n T) (num M 2) (A.mul (num M 2) (sc M T)) (A.add (A.mul j (sc M T)) p) r h hr
  unfold rowAddr2965 at h'
  rw [add_assoc A C,mul_comm A C (A.add (A.mul j (sc M T)) p) (num M 2),mul_comm A C (A.mul (num M 2) (sc M T)) (num M 2),←mul_assoc A C,←numMul2981 A P] at h'
  exact h'

include P in
theorem lenRange(q n T l:A.α)(hl:leP A l T):
    InRange A (sOutBase M q n T) (sLenOff A P q n T l) (sBitBase A P q n T):=
  ⟨add_ge_left A _ _,add_lt_mono_left A C _ _ _ (by rw [scEq3005 A P];exact (lt_succ_le A C _ _).mpr hl)⟩

include P in
theorem bitRange(q n T l:A.α)(hl:leP A l T):
    InRange A (sBitBase A P q n T) (sBitOff A P q n T l) (sRowSize M q n T):=by
  refine ⟨add_ge_left A _ _,?_⟩
  have h:=add_lt_mono_left A C l (sc M T) (sBitBase A P q n T) (by rw [scEq3005 A P];exact (lt_succ_le A C _ _).mpr hl)
  unfold sBitBase at h
  rw [add_assoc A C (sOutBase M q n T) (sc M T) (sc M T)] at h
  have he:A.add (sc M T) (sc M T)=A.mul (num M 2) (sc M T):=by rw [numTwo2965 A P,two_mul A C]
  rw [he] at h
  change ltP A (A.add (A.add (sOutBase M q n T) (sc M T)) l) (A.add (sOutBase M q n T) (A.mul (num M 2) (sc M T)))
  exact h

include P in
theorem headOffInj(q n T j p k r:A.α)(hp:leP A p T)(hr:leP A r T)
    (he:sHeadOff A P q n T j p=sHeadOff A P q n T k r):j=k∧p=r:=
  offsetHeadInject3197 A P _ _ _ _ _ _
    (by rw [scEq3005 A P];exact (lt_succ_le A C _ _).mpr hp)
    (by rw [scEq3005 A P];exact (lt_succ_le A C _ _).mpr hr) he

include P in
theorem cellOffInj(q n T j p r k a c:A.α)(hp:leP A p T)(ha:leP A a T)
    (hr:ltP A r (num M 2))(hc:ltP A c (num M 2))
    (he:sCellOff A P q n T j p r=sCellOff A P q n T k a c):j=k∧p=a∧r=c:=
  offsetCellInject3197 A P _ _ _ _ _ _ _ _
    (by rw [scEq3005 A P];exact (lt_succ_le A C _ _).mpr hp)
    (by rw [scEq3005 A P];exact (lt_succ_le A C _ _).mpr ha) hr hc he

include P in
theorem searchAddresses(q b n T i j p r:A.α):
    let a:=rowAddr2965 A (rankSize2965 A P q b) (sRowSize M q n T) i
    sStateAt M q b n T i j=a j∧sInputAt M q b n T i p=a (sInputOff A P q p)∧
    sHeadAt M q b n T i j p=a (sHeadOff A P q n T j p)∧
    (r=A.zero→sCellAt M q b n T i j p=a (sCellOff A P q n T j p r))∧
    (r=(M).one→sc M (sCellAt M q b n T i j p)=a (sCellOff A P q n T j p r))∧
    sOutLen M q b n T i p=a (sLenOff A P q n T p)∧sOutBit M q b n T i p=a (sBitOff A P q n T p):=by
  dsimp [rowAddr2965,sStateAt,sInputAt,sHeadAt,sCellAt,sOutLen,sOutBit,sRowBase,sInputOff,sHeadOff,sCellOff,sLenOff,sBitOff,sBitBase,sInputBase,rankSize2965]
  refine ⟨rfl,rfl,rfl,?_,?_,rfl,?_⟩
  · intro h;subst r;rw [(C).add0];rfl
  · intro h;subst r
    change sc M (A.add _ (A.add _ _))=A.add _ (A.add _ (A.add _ (M).one))
    rw [scEq3005 A P]
    change A.succ (A.add _ (A.add _ _))=A.add _ (A.add _ (A.add _ (A.succ A.zero)))
    simp only [(C).addS,(C).add0]
    rfl
  · change A.add _ (A.add (sOutBase M q n T) (A.add (sc M T) p))=A.add _ (A.add (A.add (sOutBase M q n T) (sc M T)) p)
    rw [add_assoc A C (sOutBase M q n T) (sc M T) p]
    rfl

#print axioms stateRange
#print axioms inputRange
#print axioms headRange
#print axioms cellRange
#print axioms lenRange
#print axioms bitRange
#print axioms headOffInj
#print axioms cellOffInj
#print axioms searchAddresses
end ATG.PAResearch.Z3403
