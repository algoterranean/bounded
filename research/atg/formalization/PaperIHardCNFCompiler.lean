import PaperIHardCodeCompiler
import PaperIHardPathCNF

/-! The exact ordinary path CNF serializer is a literal projection of
one-hot edge bits (negated at the sign-token position), and constants.
All token strokes, punctuation, and final marker are physically retained. -/
namespace PaperI.HardNative
open PaperI.Native ATG.PaperII ATG.GuardedGateCompiler
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

inductive WireBit where
  | fixed : Bool→WireBit
  | notEdge : Nat→WireBit

def WireBit.eval (L : Layout) : WireBit→Bool
  | .fixed b=>b
  | .notEdge a=>decide (¬EdgeInput L.N L.next 0 a)

def WireBit.gate : WireBit→MG
  | .fixed b=>.const b
  | .notEdge a=>.neg (.read 0 a)

def fixedBits (w : Bits) := w.map WireBit.fixed

theorem fixedBits_eval (L : Layout) (w : Bits) : (fixedBits w).map (WireBit.eval L)=w := by
  simp [fixedBits,List.map_map,Function.comp_def,WireBit.eval]

theorem wireGate_exact (L : Layout) (m : Nat) (b : WireBit) :
    holds m (EdgeInput L.N L.next) b.gate↔b.eval L=true := by
  cases b <;> simp [WireBit.gate,WireBit.eval,holds]

def transWire (L : Layout) (j u v : Nat) : List WireBit :=
  fixedBits (tokenOpen++encodeLiteral (pathLit L j u false))++
  [WireBit.fixed false,WireBit.fixed true,WireBit.notEdge (edgeAddr L.N j u v)]++
  fixedBits ((List.replicate (pathIndex L (j+1) v+1) tokenStroke).flatten++tokenEnd++tokenClose)

theorem transWire_exact (L : Layout) (H : Fits L) (j u v : Nat) (hu : u<L.N) (hv : v<L.N) :
    (transWire L j u v).map (WireBit.eval L)=
      encodeClause [pathLit L j u false,pathLit L (j+1) v (decide (L.next j u=v))] := by
  unfold transWire
  simp only [List.map_append,fixedBits_eval,List.map_cons,List.map_nil,WireBit.eval]
  rw [show (decide (¬EdgeInput L.N L.next 0 (edgeAddr L.N j u v)))=decide (¬L.next j u=v) by
      rw [edgeInput_exact _ _ _ _ H.npos hu hv]
      by_cases h:L.next j u=v <;> simp [h]]
  by_cases he:L.next j u=v <;> simp [he,encodeClause,encodeLiteral,pathLit,tokenPos,tokenNeg,List.append_assoc]

def pathWire (L : Layout) : List WireBit :=
  fixedBits (((layerCNF L++exclCNF L++rootCNF L).map encodeClause).flatten)++
  ((List.range L.k).flatMap fun j=>(List.range L.N).flatMap fun u=>
    (List.range L.N).flatMap fun v=>transWire L j u v)++[.fixed true]

theorem pathWire_exact (L : Layout) (H : Fits L) :
    (pathWire L).map (WireBit.eval L)=encodeCNF (pathCNF L) := by
  simp only [pathWire,List.map_append,fixedBits_eval,List.map_cons,List.map_nil,WireBit.eval,
    encodeCNF,pathCNF,List.flatten_append,List.map_flatMap,transCNF,List.map_map,Function.comp_def,
    List.flatMap_map,List.flatten_eq_flatMap,List.flatMap_assoc,List.flatMap_append,id]
  congr 2
  apply List.flatMap_congr
  intro j hj
  apply List.flatMap_congr
  intro u hu
  apply List.flatMap_congr
  intro v hv
  exact transWire_exact L H j u v (List.mem_range.mp hu) (List.mem_range.mp hv)

def pathGate (L : Layout) (x : Nat) : MG := ((pathWire L).getD x (.fixed false)).gate

theorem pathGate_exact (L : Layout) (H : Fits L) (x m : Nat) :
    holds m (EdgeInput L.N L.next) (pathGate L x)↔(encodeCNF (pathCNF L)).getD x false=true := by
  rw [pathGate,wireGate_exact,←pathWire_exact L H]
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  cases (pathWire L)[x]? <;> rfl

theorem pathGate_depth (L : Layout) (x : Nat) : depthBound 1 (pathGate L x) := by
  unfold pathGate
  cases (pathWire L).getD x (.fixed false) <;> trivial

theorem pathGate_fan (L : Layout) (x : Nat) : fanBound 1 (pathGate L x) := by
  unfold pathGate
  cases (pathWire L).getD x (.fixed false) <;> trivial

#print axioms fixedBits_eval
#print axioms wireGate_exact
#print axioms transWire_exact
#print axioms pathWire_exact
#print axioms pathGate_exact
#print axioms pathGate_depth
#print axioms pathGate_fan
end
end PaperI.HardNative
