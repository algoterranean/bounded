import CoreStep3436
import CoreSelect3444
import OuterSem3380
namespace ATG.PAResearch.D3444
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549 ATG.PAResearch.L2781
open ATG.PAResearch.D3372
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.D3356 ATG.PAResearch.D3364 ATG.PAResearch.D3380
open ATG.PAResearch.A3369 ATG.PAResearch.A3377 ATG.PAResearch.A3385 ATG.PAResearch.Z3395 ATG.PAResearch.L3229
open ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.A3401
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open Arithmetic (feval teval)
set_option maxRecDepth 15000
set_option maxHeartbeats 6000000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
noncomputable def rewindOrdinal3436(q:A.α)(sg:Nat):A.α:=affineI3356 A P (1018433,70+sg) q
noncomputable def cleanLeftOrdinal3436(q:A.α)(side sg:Nat):A.α:=affineI3356 A P (1018433,64+2*side+sg) q
noncomputable def signOrdinal3436(q:A.α)(sg:Nat):A.α:=affineI3356 A P (1018433,72+sg) q
noncomputable def returnCore3436(q:A.α)(sg wr:Nat):RowVals A:=
  ⟨signOrdinal3436 A P q sg,num M wr,num M 2,num M 1,num M 1,num M 1,A.zero⟩

include P in
theorem rewindReturnRow3436(ρ:A.Env)(sg w:Nat)(hsg:sg<2)(hw:w<3):
    CoreRel A P ρ (rewindOrdinal3436 A P (ρ 2) sg) (num M w) (num M 2)
      (returnCore3436 A P (ρ 2) sg w):=by
  let x:=rewindOrdinal3436 A P (ρ 2) sg
  let c:=returnCore3436 A P (ρ 2) sg w
  let η:=openEnv3380 A (valsEnv A c (coreTail A ρ x (num M w) (num M 2))) A.zero A.zero
  apply coreCase3444 A P ρ x w 2 c (.qrew ⟨sg,hsg⟩) A.zero hw (by decide)
  · refine ⟨trivial,?_⟩
    change affineI3356 A P (1018433,70+sg) (ρ 2)=A.add (affineI3356 A P (1018433,70) (ρ 2)) (num M sg)
    exact affineConst3380 A P (ρ 2) (1018433,70) sg
  · trivial
  · change feval E η (outD3364 (termSign sg) w 2 1 1)
    rw [outExact3364 A P]
    unfold termSign
    rw [affineTExact3356 A P]
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

include P in
theorem cleanLeftReturnRow3436(ρ:A.Env)(sg:Nat)(hsg:sg<2):
    CoreRel A P ρ (cleanLeftOrdinal3436 A P (ρ 2) 0 sg) (num M 2) (num M 2)
      (returnCore3436 A P (ρ 2) sg 0):=by
  let x:=cleanLeftOrdinal3436 A P (ρ 2) 0 sg
  let c:=returnCore3436 A P (ρ 2) sg 0
  let η:=openEnv3380 A (valsEnv A c (coreTail A ρ x (num M 2) (num M 2))) A.zero A.zero
  apply coreCase3444 A P ρ x 2 2 c (.clean 1 0 ⟨sg,hsg⟩) A.zero (by decide) (by decide)
  · refine ⟨trivial,?_⟩
    change x=A.add (affineI3356 A P (predictedOff3372 84) (ρ 2)) (num M (2*0+sg))
    rw [show predictedOff3372 84=(1018433,64) by decide,show 2*0+sg=sg by omega]
    change affineI3356 A P (1018433,64+sg) (ρ 2)=A.add (affineI3356 A P (1018433,64) (ρ 2)) (num M sg)
    exact affineConst3380 A P (ρ 2) (1018433,64) sg
  · trivial
  · change feval E η (outD3364 (termSign sg) 0 2 1 1)
    rw [outExact3364 A P]
    unfold termSign
    rw [affineTExact3356 A P]
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

noncomputable def returnWrapped3436(sg wr:Nat):RowVals A:=
  ⟨num M (if sg=0 then 13 else 24),num M wr,num M 2,num M 1,num M 1,num M 1,num M (if sg=0 then 1 else 0)⟩
include P in
theorem returnRoute3436(q:A.α)(sg wr:Nat)(hsg:sg<2):
    fromWrapped A (returnWrapped3436 A P sg wr) (returnCore3436 A P q sg wr).d=returnCore3436 A P q sg wr ∧
    Route A P (coreCnt A P q) (returnCore3436 A P q sg wr).d (returnWrapped3436 A P sg wr).d (returnWrapped3436 A P sg wr).out:=by
  constructor
  · rfl
  · interval_cases sg
    · exact Or.inr (Or.inl ⟨rfl,rfl,rfl⟩)
    · apply Or.inr;apply Or.inr
      refine ⟨?_,rfl,rfl⟩
      unfold returnCore3436 signOrdinal3436 coreCnt
      rw [affineConst3380 A P q (1018433,72) 1]
      rw [numSucc2973 A P 0,(C).addS]
      change A.succ (A.add (affineI3356 A P (1018433,72) q) A.zero)=_
      rw [(C).add0]

#print axioms rewindReturnRow3436
#print axioms cleanLeftReturnRow3436
#print axioms returnRoute3436
end ATG.PAResearch.D3444
