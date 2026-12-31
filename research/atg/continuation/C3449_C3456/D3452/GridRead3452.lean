import GridGeometry3452
import Shape2997
import SearchFrame3387
namespace ATG.PAResearch.D3452
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2781
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.Z3379 ATG.PAResearch.Z3387
open ATG.TwoSorted
open scoped Classical
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

noncomputable def bitTrit3452(p:Prop):A.α:=if p then num M 1 else A.zero

-- Actual scratch lane and historical decision-grid correspondence at a
-- macro boundary (column count can be arbitrary internal). Source rows
-- use unmodified five-work physical header/bit fields, not an abstract TM.
def GridMatches3452(q b n T i W cols:A.α)(V:A.α→A.α):Prop:=
  V A.zero=num M 2∧V (gridEnd3452 A P cols)=num M 2∧
  (∀c j,ltP A c cols→j<5→
    V (gridPos3452 A P c j 0)=bitTrit3452 A P ((M).bit (cellAtI M q b n T i (num M j) c) W)∧
    V (gridPos3452 A P c j 1)=bitTrit3452 A P ((M).bit (sc M (cellAtI M q b n T i (num M j) c)) W)∧
    V (gridPos3452 A P c j 2)=bitTrit3452 A P ((M).bit (headAtI M q b n T i (num M j) c) W))∧
  ∀p,ltP A (gridEnd3452 A P cols) p→V p=A.zero

include P in
theorem bitTritOne3452(p:Prop):(bitTrit3452 A P p=num M 1)↔p:=by
  have hn:A.zero≠num M 1:=by intro he;have hh:0=1:=numInj2981 A P he;omega
  by_cases h:p<;>simp [bitTrit3452,h,hn]
include P in
theorem bitTritZero3452(p:Prop):(bitTrit3452 A P p=A.zero)↔¬p:=by
  have hn:num M 1≠A.zero:=by intro he;have hh:1=0:=numInj2981 A P he;omega
  by_cases h:p<;>simp [bitTrit3452,h,hn]

include P in
theorem gridInteriorBinary3452(q b n T i W cols x:A.α)(V:A.α→A.α)
    (h:GridMatches3452 A P q b n T i W cols V)(hx:ltP A A.zero x)(hb:ltP A x (gridEnd3452 A P cols)):
    V x=A.zero∨V x=num M 1:=by
  obtain ⟨c,j,p,hc,hj,hp,rfl⟩:=gridPosCover3452 A P cols x hx hb
  obtain ⟨h0,h1,h2⟩:=h.2.2.1 c j hc hj
  have he:p=0∨p=1∨p=2:=by omega
  rcases he with rfl|rfl|rfl
  · rw [h0];unfold bitTrit3452;split <;> simp
  · rw [h1];unfold bitTrit3452;split <;> simp
  · rw [h2];unfold bitTrit3452;split <;> simp

include P in
theorem gridSelectedHead3452(q b n T i W cols:A.α)(V:A.α→A.α)(j:Nat)(hj:j<5)
    (h:GridMatches3452 A P q b n T i W cols V)(hshape:shapeI2997 M q b n T i W)
    (hi:ltP A i cols)(hcut:∀p,ltP A p cols→leP A p T):
    ∃p,ltP A p cols∧(M).bit (headAtI M q b n T i (num M j) p) W∧
      ∀c,ltP A c cols→(V (gridPos3452 A P c j 2)=num M 1↔c=p):=by
  have hj':ltP A (num M j) (num M 5):=by
    rw [numSucc2973 A P 4];exact (lt_succ_le A C _ _).mpr (numMono2965 A P _ _ (by omega))
  obtain ⟨⟨p,hpi,hpt,hhead⟩,_⟩:=hshape.2.2 _ (lt_le A _ _ hj') ((strictPA3085 A P _ _).mpr hj')
  have hp:=le_lt_trans A C _ _ _ hpi hi
  refine ⟨p,hp,(hhead p hpt).mpr rfl,?_⟩
  intro c hc
  rw [(h.2.2.1 c j hc hj).2.2,bitTritOne3452 A P,hhead c (hcut c hc)]

-- The marker and two adjacent actual physical cells yield precisely the
-- source trit at that original historical head. This reads source row
-- bits with pairAtI, not merely an abstract symbol equality.
include P in
theorem gridReadActual3452(q b n T i W cols c:A.α)(V:A.α→A.α)(j:Nat)(hj:j<5)
    (hc:ltP A c cols)(hct:leP A c T)
    (h:GridMatches3452 A P q b n T i W cols V)
    (hshape:shapeI2997 M q b n T i W)
    (hmark:V (gridPos3452 A P c j 2)=num M 1):
    ∃v:Nat,v<3 ∧ readI M q b n T i (num M j) (num M v) W∧
      V (gridPos3452 A P c j 0)=num M (v/2)∧V (gridPos3452 A P c j 1)=num M (v%2):=by
  have hj':ltP A (num M j) (num M 5):=by
    rw [numSucc2973 A P 4];exact (lt_succ_le A C _ _).mpr (numMono2965 A P _ _ (by omega))
  obtain ⟨_,hCells⟩:=hshape.2.2 _ (lt_le A _ _ hj') ((strictPA3085 A P _ _).mpr hj')
  obtain ⟨z,hz,hpair⟩:=hCells c hct
  obtain ⟨v,hv,hev⟩:=finiteIndex2973 A P z 2 hz
  subst z
  obtain ⟨hh,hl,hm⟩:=h.2.2.1 c j hc hj
  rw [hm,bitTritOne3452 A P] at hmark
  refine ⟨v,by omega,⟨c,hct,hmark,hpair⟩,?_⟩
  have hne:∀x y:Nat,x≠y→num M x≠num M y:=fun x y hn he=>hn (numInj2981 A P he)
  have ho:(M).one=num M 1:=(zero_add A C _).symm
  interval_cases v
  · rcases hpair with ⟨_,hH,hL⟩|⟨hE,_,_⟩|⟨hE,_,_⟩
    · simp [hh,hl,bitTrit3452,hH,hL,show num M 0=A.zero by rfl]
    · rw [ho] at hE;exact False.elim (hne 0 1 (by decide) hE)
    · exact False.elim (hne 0 2 (by decide) hE)
  · rcases hpair with ⟨hE,_,_⟩|⟨_,hH,hL⟩|⟨hE,_,_⟩
    · exact False.elim (hne 1 0 (by decide) hE)
    · simp [hh,hl,bitTrit3452,hH,hL,show num M 0=A.zero by rfl]
    · exact False.elim (hne 1 2 (by decide) hE)
  · rcases hpair with ⟨hE,_,_⟩|⟨hE,_,_⟩|⟨_,hH,hL⟩
    · exact False.elim (hne 2 0 (by decide) hE)
    · rw [ho] at hE;exact False.elim (hne 2 1 (by decide) hE)
    · simp [hh,hl,bitTrit3452,hH,hL,show num M 0=A.zero by rfl]
#print axioms bitTritOne3452
#print axioms bitTritZero3452
#print axioms gridInteriorBinary3452
#print axioms gridSelectedHead3452
#print axioms gridReadActual3452
end ATG.PAResearch.D3452
