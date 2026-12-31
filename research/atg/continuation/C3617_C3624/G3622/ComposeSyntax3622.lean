import PaidLocalLaws3606
import BinaryPVInheritedInduction
namespace G3510
open ATG.BinaryPVFormation ATG.BinaryPVFOL ATG.BinaryPVProof ATG.BinaryPVOpenInduction
open ATG.BinaryPVBaseAxioms
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000

-- Entirely literal syntax, no model assumptions and no semantic completeness.
def subComp3622 {n m k:Nat}(s:Sub n m)(t:Sub m k):Sub n k:=
  fun j=>substTerm t (s j)

theorem term_comp3622 : ∀{n m k:Nat}(s:Sub n m)(t:Sub m k)(u:Term n),
    substTerm t (substTerm s u)=substTerm (subComp3622 s t) u
  | _,_,_,s,t,.var j=>rfl
  | _,_,_,s,t,.app f ts=>by
    change Term.app f _=Term.app f _
    congr 1;funext j;exact term_comp3622 s t (ts j)

theorem open_comp3622 {n m k:Nat}(s:Sub n m)(t:Sub m k)(p:OpenFormula n):
    openSub t (openSub s p)=openSub (subComp3622 s t) p:=by
  induction p with
  | falsum=>rfl
  | eq a b | le a b=>simp only [openSub,term_comp3622]
  | not p hp=>simp only [openSub,hp]
  | and p q hp hq | or p q hp hq | imp p q hp hq=>simp only [openSub,hp,hq]

theorem sub_zero3622 {n m:Nat}(s:Sub n m):substTerm s z=z:=by
  change Term.app (.zero:Code 0) _=Term.app .zero _
  congr 1;funext j;exact Fin.elim0 j

theorem open_embed_sub3622 {n m:Nat}(s:Sub n m)(p:OpenFormula n):
    subst s (embedOpen p)=embedOpen (openSub s p):=by
  induction p with
  | falsum | eq | le=>rfl
  | not p hp=>simp only [embedOpen,openSub,subst,hp]
  | and p q hp hq | or p q hp hq | imp p q hp hq=>simp only [embedOpen,openSub,subst,hp,hq]

def rawEmit5_3622 (dec:PaidTraceRep3582):Term 5:=
  substTerm ![.var 4,.var 2,.var 1] dec.emit
def rawBaseMap3622 (dec:PaidTraceRep3582):Sub 6 5:=
  ![.var 0,rawEmit5_3622 dec,z,.var 2,.var 3,.var 4]
def rawZeroMap3622 (dec:PaidTraceRep3582):Sub 6 5:=
  ![z,rawEmit5_3622 dec,z,.var 2,.var 3,.var 4]
def rawBase3622 (dec:PaidTraceRep3582):OpenFormula 5:=openSub (rawBaseMap3622 dec) actualReducedAtom
def rawZero3622 (dec:PaidTraceRep3582):OpenFormula 5:=openSub (rawZeroMap3622 dec) actualReducedAtom
def baseZeroA3622:Sub 5 5:=![z,.var 1,.var 2,.var 3,.var 4]
def fromSix3622:Sub 6 5:=![z,.var 0,.var 1,.var 2,.var 3,.var 4]
def paidCanonMap3622 (dec:PaidTraceRep3582):Sub 5 5:=
  ![.var 0,rawEmit5_3622 dec,.var 2,.var 3,.var 4]

theorem emit5_sub3622 (dec:PaidTraceRep3582):
    substTerm fromSix3622 (paidEmit6_3582 dec)=rawEmit5_3622 dec:=by
  unfold paidEmit6_3582 rawEmit5_3622
  rw [term_comp3622]
  congr 1;funext j;fin_cases j <;> rfl

theorem canon_map3622 (dec:PaidTraceRep3582):
    subComp3622 (subComp3622 deferredCanonMap3574 (paidExpandMap3582 dec)) fromSix3622=
    paidCanonMap3622 dec:=by
  funext j;fin_cases j <;> first | rfl | exact emit5_sub3622 dec

theorem raw_map3622 (dec:PaidTraceRep3582):
    subComp3622 (subComp3622 deferredCheckMap3574 (paidExpandMap3582 dec)) fromSix3622=
    rawBaseMap3622 dec:=by
  funext j;fin_cases j <;> first | rfl | exact emit5_sub3622 dec

theorem canon_raw_map3622 (dec:PaidTraceRep3582):
    subComp3622 baseMap3574 (paidCanonMap3622 dec)=rawBaseMap3622 dec∧
    subComp3622 zeroBaseMap3574 (paidCanonMap3622 dec)=rawZeroMap3622 dec:=by
  constructor <;> funext j <;> fin_cases j <;> first | rfl | exact sub_zero3622 _

-- The old canonical baseline already literally contains both the
-- genuine raw baseline and its zero-assignment implication.
theorem paidBaseline_shape3622 (dec:PaidTraceRep3582):
    ∃rest time:OpenFormula 5,
      paidBaselineAtom3590 dec=
      .and (.and (.and (rawBase3622 dec)
        (.and (.imp (rawZero3622 dec) (.eq (.var 0) z)) rest))
        (rawBase3622 dec)) time:=by
  unfold paidBaselineAtom3590 paidDeferredAtom3582 canonicalDeferredAtom3574
  simp only [openSub]
  -- The outer substitution in this baseline is literally fromSix3622.
  change ∃rest time:OpenFormula 5,OpenFormula.and (.and
      (openSub fromSix3622 (openSub (paidExpandMap3582 dec) (openSub deferredCanonMap3574 canonAtom3574)))
      (openSub fromSix3622 (openSub (paidExpandMap3582 dec) (openSub deferredCheckMap3574 actualReducedAtom))))
      _= .and (.and (.and (rawBase3622 dec)
        (.and (.imp (rawZero3622 dec) (.eq (.var 0) z)) rest))
        (rawBase3622 dec)) time
  rw [open_comp3622 deferredCanonMap3574 (paidExpandMap3582 dec),
      open_comp3622 deferredCheckMap3574 (paidExpandMap3582 dec),
      open_comp3622 _ fromSix3622,open_comp3622 _ fromSix3622,
      canon_map3622,raw_map3622]
  unfold canonAtom3574 baseAtom3574 zeroBaseAtom3574
  simp only [openSub,open_comp3622]
  obtain ⟨hb,hz⟩:=canon_raw_map3622 dec
  rw [hb,hz,sub_zero3622]
  exact ⟨_,_,rfl⟩

theorem rawZero_sub3622 (dec:PaidTraceRep3582):
    openSub baseZeroA3622 (rawBase3622 dec)=rawZero3622 dec:=by
  unfold rawBase3622 rawZero3622
  rw [open_comp3622]
  congr 1
  funext j;fin_cases j <;> first | rfl | exact sub_zero3622 _ | (
    change substTerm baseZeroA3622 (rawEmit5_3622 dec)=rawEmit5_3622 dec
    unfold rawEmit5_3622
    rw [term_comp3622]
    congr 1;funext k;fin_cases k <;> rfl)

#print axioms term_comp3622
#print axioms open_comp3622
#print axioms sub_zero3622
#print axioms open_embed_sub3622
#print axioms emit5_sub3622
#print axioms canon_map3622
#print axioms raw_map3622
#print axioms canon_raw_map3622
#print axioms paidBaseline_shape3622
#print axioms rawZero_sub3622
end
end G3510
