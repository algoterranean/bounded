import LocateCore3372
namespace ATG.PAResearch.D3372
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525
open ATG.PAResearch.D3356 ATG.PAResearch.D3364
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P

theorem sumAffAppend3372(xs ys:List Aff3356):
    sumAff3356 (xs++ys)=addAff3356 (sumAff3356 xs) (sumAff3356 ys):=by
  induction xs with
  | nil=>simp [sumAff3356,addAff3356]
  | cons x xs ih=>
    simp only [List.cons_append,sumAff3356,ih,addAff3356,Nat.add_assoc]

-- Legal affine block address under the actual model local paid bound.
include P in
theorem encodeBlockBound3372(q loc:A.α)(pre post:List Aff3356)(p:Aff3356)
    (hl:ltP A loc (affineI3356 A P p q)):
    ltP A (A.add (affineI3356 A P (sumAff3356 pre) q) loc)
      (affineI3356 A P (sumAff3356 (pre++p::post)) q):=by
  rw [sumAffAppend3372,sumAff3356,affineAdd3356 A P,affineAdd3356 A P,←add_assoc A C]
  have h:=add_lt_mono_left A C _ _ (affineI3356 A P (sumAff3356 pre) q) hl
  exact lt_le_trans A C _ _ _ h (add_ge_left A _ _)

include P in
theorem encodeCoreBlockBound3372(q loc:A.α)(pre post:List Aff3356)(p:Aff3356)
    (h:coreBlocks3356=pre++p::post)(hl:ltP A loc (affineI3356 A P p q)):
    ltP A (A.add (affineI3356 A P (sumAff3356 pre) q) loc)
      (affineI3356 A P (1018433,72) q):=by
  rw [←coreSize3356,h]
  exact encodeBlockBound3372 A P q loc pre post p hl

#print axioms sumAffAppend3372
#print axioms encodeBlockBound3372
#print axioms encodeCoreBlockBound3372
end ATG.PAResearch.D3372
