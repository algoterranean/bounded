import PaperIPumpingIntervalBounds1076

namespace ATG.PaperIPumpingInterval1076
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.GrammarParseFormula
open ATGPaperIIICNBarePow ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIIModEntail
open ATG.PaperIPumpingLiteral1072 ATG.PaperIPumpingContextShift1075
open ATG.PaperIPumpingModelParse1073 ATG.PaperIPumpingCopyOrigin1075

/-- The seven legal placement cases. No new parse field is guessed:
both endpoint maps use actual block-local offsets and the copy ordinal
specified by the physical origin table. -/
def Placement (M:Model)(k u v x y z tag j a h a' h':M.Num):Prop :=
  (tag=M.zero ∧
    (SpanMap M k u v x y z .prefix .prefix M.zero M.zero a h a' h' ∨
     SpanMap M k u v x y z .suffix .suffix M.zero M.zero a h a' h' ∨
     SpanMap M k u v x y z .prefix .suffix M.zero M.zero a h a' h')) ∨
  (tag=M.one ∧ ∃ r,M.le r k ∧ k=M.add (suc M j) r ∧
    (SpanMap M k u v x y z .left .left j j a h a' h' ∨
     SpanMap M k u v x y z .right .right r r a h a' h' ∨
     SpanMap M k u v x y z .left .right j r a h a' h')) ∨
  (tag=nv M 2 ∧ SpanMap M k u v x y z .middle .middle M.zero M.zero a h a' h')

def pointExpr (out src len copies j a b:E):P :=
  and (lt j copies) (ex len fun t=>conj [eq (add src t) a,eq (add (add out (mul j len)) t) b])

def pointF (k u v x y z:E)(p:Piece)(j a b:E):P :=
  let first:=add u v
  let middle:=add first x
  let last:=add middle y
  let firstK:=add u (mul k v)
  let middleK:=add firstK x
  let lastK:=add middleK (mul k y)
  match p with
  | .prefix=>pointExpr (lit 0) (lit 0) u (lit 1) j a b
  | .left=>pointExpr u u v k j a b
  | .middle=>pointExpr firstK first x (lit 1) j a b
  | .right=>pointExpr middleK middle y k j a b
  | .suffix=>pointExpr lastK last z (lit 1) j a b

def spanF (k u v x y z:E)(p p':Piece)(j j' a h a' h':E):P :=
  and (pointF k u v x y z p j a a') (pointF k u v x y z p' j' h h')

def placementF (k u v x y z tag j a h a' h':E):P :=
  let zero:=lit 0
  or (and (eq tag zero)
    (or (spanF k u v x y z .prefix .prefix zero zero a h a' h')
      (or (spanF k u v x y z .suffix .suffix zero zero a h a' h')
        (spanF k u v x y z .prefix .suffix zero zero a h a' h'))))
    (or (and (eq tag (lit 1))
      (ex k fun r=>and (eq k (add (add j (lit 1)) r))
        (or (spanF k u v x y z .left .left j j a h a' h')
          (or (spanF k u v x y z .right .right r r a h a' h')
            (spanF k u v x y z .left .right j r a h a' h')))))
      (and (eq tag (lit 2)) (spanF k u v x y z .middle .middle zero zero a h a' h')))


def placementMatrix : Formula :=
  placementF (free 0) (free 1) (free 2) (free 3) (free 4) (free 5) (free 6)
    (free 7) (free 8) (free 9) (free 10) (free 11) 0

def argEnv (M:Model)(k u v x y z tag j a h a' h':M.Num):NEnv M :=
  fun i=>if i=0 then k else if i=1 then u else if i=2 then v else if i=3 then x else if i=4 then y
    else if i=5 then z else if i=6 then tag else if i=7 then j else if i=8 then a
    else if i=9 then h else if i=10 then a' else h'

set_option maxHeartbeats 3000000 in
theorem placement_exact (M:Model)(A:BasicFacts M)(HV:Satisfies M V0.Axiom)(ss:SEnv M)
    (k u v x y z tag j a h a' h':M.Num):
    Eval M (argEnv M k u v x y z tag j a h a' h') ss placementMatrix ↔
      Placement M k u v x y z tag j a h a' h' :=by
  have hOne:=nv_one A HV ss
  have hZero:nv M 0=M.zero:=rfl
  simp [placementMatrix,placementF,spanF,pointF,pointExpr,Placement,SpanMap,Point,block,
    leftAt,first,mid,last,rightAt,argEnv,free,lit,add,mul,eq,lt,bit,conj,ex,
    GrammarParseFormula.and,GrammarParseFormula.or,Eval,evalTerm,push,strict,V0.lt,suc,
    numVal_eq,hOne,hZero]
#print axioms placement_exact
end ATG.PaperIPumpingInterval1076
