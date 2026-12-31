import ReadScan3237
import RowGrid2965
namespace ATG.PAResearch.D3452
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2781
open ATG.PAResearch.L2581 ATG.PAResearch.NativeDynamic2957
open ATG.TwoSorted
set_option maxHeartbeats 4000000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

-- Work0 layout is 2, then 15 binary positions per source column,
-- then 2. All addresses below arbitrary internal k, not external Nat.
noncomputable def gridPos3452(col:A.α)(track part:Nat):A.α:=
  A.add (A.succ (A.mul (num M 15) col)) (num M (3*track+part))
noncomputable def gridEnd3452(cols:A.α):A.α:=A.succ (A.mul (num M 15) cols)
include P in
theorem gridPosBound3452(col cols:A.α)(track part:Nat)(hc:ltP A col cols)(ht:track<5)(hp:part<3):
    ltP A A.zero (gridPos3452 A P col track part)∧ltP A (gridPos3452 A P col track part) (gridEnd3452 A P cols):=by
  unfold gridPos3452 gridEnd3452
  constructor
  · exact lt_le_trans A C _ _ _ (succ_pos A C _) (add_ge_left A _ _)
  · have hn:3*track+part<15:=by omega
    have h1:ltP A (num M (3*track+part)) (num M 15):=by
      rw [numSucc2973 A P 14]
      exact (lt_succ_le A C _ _).mpr (numMono2965 A P _ _ (by omega))
    have h2:ltP A (A.add (A.mul (num M 15) col) (num M (3*track+part))) (A.mul (num M 15) cols):=by
      have hm:=mul_mono_left A C _ _ (num M 15) ((succ_le_lt A C _ _).mpr hc)
      rw [(C).mulS] at hm
      exact lt_le_trans A C _ _ _ (add_lt_mono_left A C _ _ _ h1) hm
    rw [succ_add A C]
    exact (succ_le_lt A C _ _).mp (succ_mono A P _ _ ((succ_le_lt A C _ _).mpr h2))

include P in
theorem gridPosInject3452(c d:A.α)(j k p r:Nat)(hj:j<5)(hk:k<5)(hp:p<3)(hr:r<3)
    (he:gridPos3452 A P c j p=gridPos3452 A P d k r):c=d∧j=k∧p=r:=by
  unfold gridPos3452 at he
  rw [succ_add A C,succ_add A C] at he
  have he':A.add (A.mul (num M 15) c) (num M (3*j+p))=A.add (A.mul (num M 15) d) (num M (3*k+r)):=(C).inj _ _ he
  have hb:∀i:Nat,i<15→ltP A (num M i) (num M 15):=by
    intro i hi;rw [numSucc2973 A P 14];exact (lt_succ_le A C _ _).mpr (numMono2965 A P _ _ (by omega))
  obtain ⟨hc,hd⟩:=div_unique A C _ (num M 15) c (num M (3*j+p)) d (num M (3*k+r))
    ⟨rfl,hb _ (by omega)⟩ ⟨he',hb _ (by omega)⟩
  have hn:=numInj2981 A P hd
  exact ⟨hc,by omega,by omega⟩

include P in
theorem gridPosSuccessor3452(c:A.α)(j p:Nat):
    gridPos3452 A P (A.succ c) j p=A.add (gridPos3452 A P c j p) (num M 15):=by
  unfold gridPos3452
  rw [(C).mulS,succ_add A C,succ_add A C, succ_add A C]
  congr 1
  simp only [add_assoc A C]
  rw [add_comm A C (num M 15)]

include P in
theorem gridPosAdjacent3452(c:A.α)(j p:Nat):
    gridPos3452 A P c j (p+1)=A.succ (gridPos3452 A P c j p):=by
  unfold gridPos3452
  rw [show 3*j+(p+1)=3*j+p+1 by omega,numSucc2973 A P (3*j+p),(C).addS]

include P in
theorem gridPosCover3452(cols x:A.α)(hx:ltP A A.zero x)(hb:ltP A x (gridEnd3452 A P cols)):
    ∃c j p,ltP A c cols∧j<5∧p<3∧x=gridPos3452 A P c j p:=by
  obtain ⟨y,hy⟩:=(zero_or_succ A C x).resolve_left (fun h=>not_lt_zero A C _ (h ▸ hx))
  have hyb:ltP A y (A.mul (num M 15) cols):=by
    rw [hy,gridEnd3452] at hb
    exact (succ_le_lt A C _ _).mp ((lt_succ_le A C _ _).mp hb)
  obtain ⟨c,r,hr⟩:=div_exists A C y (num M 15) (by rw [numSucc2973 A P 14];exact succ_pos A C _)
  have hcol:ltP A c cols:=by
    by_contra hn
    have hm:=mul_mono_left A C _ _ (num M 15) (not_lt_le A C _ _ hn)
    exact (lt_not_le A C _ _ hyb) (le_trans A C _ _ _ hm (div_bound A C _ _ _ _ hr).1)
  rw [numSucc2973 A P 14] at hr
  obtain ⟨r0,hr0,he⟩:=finiteIndex2973 A P r 14 ((lt_succ_le A C _ _).mp hr.2)
  let j:=r0/3
  let p:=r0%3
  refine ⟨c,j,p,hcol,by dsimp [j];omega,by dsimp [p];omega,?_⟩
  have hsplit:3*j+p=r0:=by dsimp [j,p];omega
  unfold gridPos3452
  rw [hsplit,←he,hy,hr.1,succ_add A C,numSucc2973 A P 14]

#print axioms gridPosBound3452
#print axioms gridPosInject3452
#print axioms gridPosSuccessor3452
#print axioms gridPosAdjacent3452
#print axioms gridPosCover3452
end ATG.PAResearch.D3452
