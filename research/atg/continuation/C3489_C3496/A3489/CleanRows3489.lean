import OriginReturn3481
namespace ATG.PAResearch.A3489
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2781 ATG.PAResearch.L3229
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.Z3395
open ATG.PAResearch.D3356 ATG.PAResearch.D3364 ATG.PAResearch.D3372 ATG.PAResearch.D3380 ATG.PAResearch.D3436 ATG.PAResearch.D3444 ATG.PAResearch.D3452
open ATG.PAResearch.A3369 ATG.PAResearch.A3377 ATG.PAResearch.A3385 ATG.PAResearch.A3401 ATG.PAResearch.A3409
open ATG.PAResearch.ROOT3431 ATG.PAResearch.ROOT3439 ATG.PAResearch.ROOT3447 ATG.PAResearch.ROOT3455 ATG.PAResearch.ROOT3463
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open Arithmetic (feval)
open scoped Classical
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C

open ATG.PAResearch.A3481

noncomputable def findOrd3489(q:A.α)(side sg:Nat):A.α:=affineI3356 A P (1018433,58+2*side+sg) q
noncomputable def cleanOrd3489(q:A.α)(phase side sg:Nat):A.α:=
 if phase=0 then findOrd3489 A P q side sg else cleanLeftOrdinal3436 A P q side sg
noncomputable def cleanState3489(q:A.α)(phase side sg:Nat):A.α:=A.add (num M 67) (cleanOrd3489 A P q phase side sg)
noncomputable def cleanRow3489(q:A.α)(phase side sg w v:Nat):RowVals A:=
 if phase=0 ∧ w≠2 then ⟨findOrd3489 A P q side sg,num M w,num M v,num M 1,num M 2,num M 1,A.zero⟩
 else ⟨cleanLeftOrdinal3436 A P q side sg,A.zero,num M v,num M 1,A.zero,num M 1,A.zero⟩

include P in
theorem findBound3489(q:A.α)(side:Fin 3)(sg:Nat)(hsg:sg<2):
 ltP A (findOrd3489 A P q side.val sg) (coreCnt A P q):=by
 apply shapeAddressBound A P q _ (.clean 0 side ⟨sg,hsg⟩)
 refine ⟨trivial,?_⟩
 change affineI3356 A P (1018433,58+2*side.val+sg) q=
   A.add (affineI3356 A P (predictedOff3372 83) q) (num M (2*side.val+sg))
 rw [show predictedOff3372 83=(1018433,58) by decide]
 rw [show 58+2*side.val+sg=58+(2*side.val+sg) by omega]
 exact affineConst3380 A P q (1018433,58) (2*side.val+sg)

include P in
theorem cleanRows3489(ρ:A.Env)(phase:Fin 2)(side:Fin 3)(sg w v:Nat)
 (hsg:sg<2)(hw:w<3)(hv:v<3)(hlegal:phase.val=0∨w≠2):
 CoreRel A P ρ (cleanOrd3489 A P (ρ 2) phase.val side.val sg) (num M w) (num M v)
   (cleanRow3489 A P (ρ 2) phase.val side.val sg w v):=by
 let x:=cleanOrd3489 A P (ρ 2) phase.val side.val sg
 let c:=cleanRow3489 A P (ρ 2) phase.val side.val sg w v
 let η:=openEnv3380 A (valsEnv A c (coreTail A ρ x (num M w) (num M v))) A.zero A.zero
 apply coreCase3444 A P ρ x w v c (.clean phase side ⟨sg,hsg⟩) A.zero hw hv
 · refine ⟨trivial,?_⟩
   by_cases hp:phase.val=0
   · have he:phase=0:=Fin.ext hp
     subst phase
     change affineI3356 A P (1018433,58+2*side.val+sg) (ρ 2)=_
     change _=A.add (affineI3356 A P (predictedOff3372 83) (ρ 2)) (num M (2*side.val+sg))
     rw [show predictedOff3372 83=(1018433,58) by decide,
       show 58+2*side.val+sg=58+(2*side.val+sg) by omega]
     exact affineConst3380 A P (ρ 2) (1018433,58) _
   · have he:phase=1:=Fin.ext (by have :=phase.isLt;omega)
     subst phase
     change affineI3356 A P (1018433,64+2*side.val+sg) (ρ 2)=_
     change _=A.add (affineI3356 A P (predictedOff3372 84) (ρ 2)) (num M (2*side.val+sg))
     rw [show predictedOff3372 84=(1018433,64) by decide,
       show 64+2*side.val+sg=64+(2*side.val+sg) by omega]
     exact affineConst3380 A P (ρ 2) (1018433,64) _
 · trivial
 · by_cases hp:phase.val=0
   · have he:phase=0:=Fin.ext hp
     subst phase
     by_cases h2:w=2
     · subst w
       change feval E η (outD3364 (clearT 1 side.val sg) 0 v 0 1)
       rw [outExact3364 A P]
       unfold clearT;rw [affineTExact3356 A P]
       exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
     · have hbody:bodyFor3380 A (.clean 0 side ⟨sg,hsg⟩) w v=outD3364 (clearT 0 side.val sg) w v 2 1:=by simp [bodyFor3380,cleanupD3364,h2]
       rw [hbody]
       change feval E η (outD3364 (clearT 0 side.val sg) w v 2 1)
       rw [outExact3364 A P];unfold clearT;rw [affineTExact3356 A P]
       have hrow:c=⟨findOrd3489 A P (ρ 2) side.val sg,num M w,num M v,num M 1,num M 2,num M 1,A.zero⟩:=by simp [c,cleanRow3489,h2]
       unfold η;rw [hrow]
       exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
   · have he:phase=1:=Fin.ext (by have :=phase.isLt;omega)
     have hw2:=hlegal.resolve_left hp
     subst phase
     have hbody:bodyFor3380 A (.clean 1 side ⟨sg,hsg⟩) w v=outD3364 (clearT 1 side.val sg) 0 v 0 1:=by simp [bodyFor3380,cleanupD3364,hw2]
     rw [hbody]
     change feval E η (outD3364 (clearT 1 side.val sg) 0 v 0 1)
     rw [outExact3364 A P];unfold clearT;rw [affineTExact3356 A P]
     exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
#print axioms findBound3489
#print axioms cleanRows3489
end ATG.PAResearch.A3489
