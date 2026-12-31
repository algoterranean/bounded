import BlockLiteral3356
namespace ATG.PAResearch.D3356
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2781
open ATG.PAResearch.NativeDynamic2957
open Arithmetic (feval teval)
set_option maxRecDepth 15000
set_option maxHeartbeats 3000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "E" => expanded A C
local notation "M" => actual_PA_words A P

def addAff3356(p r:Aff3356):Aff3356:=(p.1+r.1,p.2+r.2)
def sumAff3356 : List Aff3356→Aff3356
  | []=>(0,0)
  | p::ps=>addAff3356 p (sumAff3356 ps)

-- Exactly indexed_kernel.names(q) in source order.
def oldBlocks3356 : List Aff3356 :=
  [(0,17),(1,0),(1,0),(15,0),(121,0),(243,0),(0,1),(121,0),(243,0),
   (1815,0),(121,0),(121,0),(121,0),(242,0),(4860,0),(72900,0),
   (4860,0),(4860,0),(4860,0),(4860,0),(4860,0),(145800,0),(72900,0),
   (4860,0),(4860,0),(4860,0),(972,0)]
def coreBlocks3356 : List Aff3356 :=
  oldBlocks3356++oldBlocks3356++oldBlocks3356++[(1,2),(1,2),(0,6),(0,6),(0,2)]
theorem coreSize3356:sumAff3356 coreBlocks3356=(1018433,72):=by decide

include P in
theorem affineZero3356(q:A.α):affineI3356 A P (0,0) q=A.zero:=by
  unfold affineI3356
  change A.add (A.mul A.zero q) A.zero=A.zero
  rw [zero_mul A C,(C).add0]

include P in
theorem affineAdd3356(q:A.α)(p r:Aff3356):
    affineI3356 A P (addAff3356 p r) q=A.add (affineI3356 A P p q) (affineI3356 A P r q):=by
  unfold affineI3356 addAff3356
  simp only [numAdd2973 A P,add_mul A C]
  -- ab+cd re-association in the actual Peano semiring
  rw [add_assoc A C,add_assoc A C]
  congr 1
  rw [←add_assoc A C,add_comm A C (A.mul (num M r.1) q) (num M p.2),add_assoc A C]

-- Finite exterior list of *literal* model-size blocks. No enumeration
-- of an internal index interval is involved.
include P in
theorem affineBlockCover3356(q x:A.α)(ps:List Aff3356)
    (h:ltP A x (affineI3356 A P (sumAff3356 ps) q)):
    ∃ pre p post k,ps=pre++p::post∧
      x=A.add (affineI3356 A P (sumAff3356 pre) q) k∧
      ltP A k (affineI3356 A P p q):=by
  induction ps generalizing x with
  | nil=>
    have h0:ltP A x A.zero:=by simpa only [sumAff3356,affineZero3356 A P] using h
    exact False.elim (not_lt_zero A C _ h0)
  | cons p ps ih=>
    by_cases hp:ltP A x (affineI3356 A P p q)
    · refine ⟨[],p,ps,x,rfl,?_,hp⟩
      rw [sumAff3356,affineZero3356 A P,zero_add A C]
    · obtain ⟨y,hy⟩:=not_lt_le A C _ _ hp
      rw [sumAff3356,affineAdd3356 A P,←hy] at h
      have hylt:=add_lt_cancel_left A C _ _ _ h
      obtain ⟨pre,b,post,k,hs,ha,hk⟩:=ih y hylt
      refine ⟨p::pre,b,post,k,?_,?_,hk⟩
      · simp [hs]
      · rw [sumAff3356,affineAdd3356 A P,add_assoc A C,←ha,hy]

-- Direct literal formula for each fixed external tag block,
-- with arbitrary internal q and state ordinal x.
include P in
theorem actualCoreBlockCover3356(q x:A.α)
    (h:ltP A x (affineI3356 A P (1018433,72) q)):
    ∃ pre p post k,coreBlocks3356=pre++p::post∧
      feval E (Arithmetic.push x (Arithmetic.push k (fun _=>q)))
        (blockD3356 (.var 0) (.var 1) (.var 2) (sumAff3356 pre) p):=by
  rw [←coreSize3356] at h
  obtain ⟨pre,p,post,k,hp,he,hk⟩:=affineBlockCover3356 A P q x coreBlocks3356 h
  refine ⟨pre,p,post,k,hp,?_⟩
  exact (blockDExact3356 A P _ _ _ _ _ _).mpr ⟨he,hk⟩

#print axioms coreSize3356
#print axioms affineZero3356
#print axioms affineAdd3356
#print axioms affineBlockCover3356
#print axioms actualCoreBlockCover3356
end ATG.PAResearch.D3356
