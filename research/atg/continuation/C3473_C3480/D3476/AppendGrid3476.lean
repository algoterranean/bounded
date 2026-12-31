import RightPath3468
import AppendFull3476
namespace ATG.PAResearch.D3468
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2781
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.A3401 ATG.PAResearch.L3229
open ATG.PAResearch.D3356 ATG.PAResearch.D3364 ATG.PAResearch.D3380 ATG.PAResearch.A3377 ATG.PAResearch.A3385
open ATG.PAResearch.D3436 ATG.PAResearch.D3444 ATG.PAResearch.D3452 ATG.PAResearch.D3460 ATG.PAResearch.A3369
open ATG.TwoSorted
open scoped Classical
set_option maxHeartbeats 6000000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

noncomputable def appendTape3476(cols:A.α)(V:A.α→A.α→A.α):A.α→A.α→A.α:=
  patchScratch3468 A (patchScratch3468 A V (gridEnd3452 A P cols) A.zero) (gridEnd3452 A P (A.succ cols)) (num M 2)
include P in
theorem gridEndSucc3476(cols:A.α):
    gridEnd3452 A P (A.succ cols)=A.add (gridEnd3452 A P cols) (num M 15):=by
  unfold gridEnd3452
  rw [(C).mulS,succ_add A C]

-- Old scratch prefix preserved, exactly one blank column added, new
-- delimiter at the next 15-wide grid boundary, no change to query.
include P in
theorem appendGridFields3476(q b n T i W cols:A.α)(V:A.α→A.α→A.α)
    (h:GridMatches3452 A P q b n T i W cols (V (num M 0))):
    let U:=appendTape3476 A P cols V
    let stop:=gridEnd3452 A P cols
    let stop':=gridEnd3452 A P (A.succ cols)
    U (num M 0) A.zero=num M 2∧U (num M 0) stop'=num M 2∧
    (∀p,ltP A p stop→U (num M 0) p=V (num M 0) p)∧
    (∀p,leP A stop p→ltP A p stop'→U (num M 0) p=A.zero)∧
    (∀p,ltP A stop' p→U (num M 0) p=A.zero)∧
    (∀p,ltP A A.zero p→ltP A p stop'→U (num M 0) p=A.zero∨U (num M 0) p=num M 1)∧
    (∀p,U (num M 1) p=V (num M 1) p):=by
  dsimp
  let stop:=gridEnd3452 A P cols
  let stop':=gridEnd3452 A P (A.succ cols)
  have hPos:ltP A A.zero stop:=succ_pos A C _
  have hPos':ltP A stop stop':=by
    change ltP A stop (gridEnd3452 A P (A.succ cols))
    rw [gridEndSucc3476 A P]
    have ht:=add_lt_mono_left A C _ _ stop (numeralLt A P 0 15 (by decide))
    change ltP A (A.add stop A.zero) (A.add stop (num M 15)) at ht;rw [(C).add0] at ht;exact ht
  have ne:∀x y,ltP A x y→x≠y:=fun x y hl he=>by subst y;exact (lt_irrefl A C x) hl
  have hn:num M 1≠A.zero:=by intro he;have hh:1=0:=numInj2981 A P he;omega
  have hOld:∀p,ltP A p stop→appendTape3476 A P cols V (num M 0) p=V (num M 0) p:=by
    intro p hp
    have he:p≠stop:=ne _ _ hp
    have he':p≠stop':=ne _ _ (lt_trans A C _ _ _ hp hPos')
    simp [appendTape3476,patchScratch3468,show num M 0=A.zero by rfl,show p≠gridEnd3452 A P cols from he,show p≠gridEnd3452 A P (A.succ cols) from he']
  have hBlank:∀p,leP A stop p→ltP A p stop'→appendTape3476 A P cols V (num M 0) p=A.zero:=by
    intro p hp hlt
    have he':p≠stop':=ne _ _ hlt
    rcases (le_lt_or_eq A C _ _).mp hp with he|he
    · have hn':p≠stop:=(ne _ _ he).symm
      simp [appendTape3476,patchScratch3468,show num M 0=A.zero by rfl,show p≠gridEnd3452 A P (A.succ cols) from he',show p≠gridEnd3452 A P cols from hn'];exact h.2.2.2 p he
    · rw [←he];simp [appendTape3476,patchScratch3468,stop,show num M 0=A.zero by rfl,show gridEnd3452 A P cols≠gridEnd3452 A P (A.succ cols) from ne _ _ hPos']
  refine ⟨(hOld _ hPos).trans h.1,?_,hOld,hBlank,?_,?_,?_⟩
  · simp [appendTape3476,patchScratch3468,show num M 0=A.zero by rfl]
  · intro p hp
    have hn':p≠stop':=(ne _ _ hp).symm
    have hh:=lt_trans A C _ _ _ hPos' hp
    have hne:p≠stop:=(ne _ _ hh).symm
    simp [appendTape3476,patchScratch3468,show num M 0=A.zero by rfl,show p≠gridEnd3452 A P (A.succ cols) from hn',show p≠gridEnd3452 A P cols from hne];exact h.2.2.2 p hh
  · intro p hp hlt
    by_cases hs:leP A stop p
    · exact Or.inl (hBlank p hs hlt)
    · have hh:ltP A p stop:=by rcases trichotomy A C p stop with hlt|he|hgt;exact hlt;exfalso;exact hs (he ▸ le_refl A C p);exfalso;exact hs (lt_le A _ _ hgt)
      rw [hOld p hh]
      exact gridInteriorBinary3452 A P q b n T i W cols p _ h hp hh
  · intro p;simp [appendTape3476,patchScratch3468,hn]
#print axioms gridEndSucc3476
#print axioms appendGridFields3476
end ATG.PAResearch.D3468
