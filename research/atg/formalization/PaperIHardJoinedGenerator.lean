import PaperIHardCNFCompiler
import GuardedAdviceHull
import GuardedModProgram

/-! Use the actual code and actual path CNF as one generator. The generator
is itself a shallow circuit of the one-hot edge matrix; numeric offsets
are independent of the edges. Exact bounded comprehensions recover both
marked words in the real finite-advice hull. -/
namespace PaperI.HardNative
open PaperI.Native ATG.PaperII ATG.GuardedGateCompiler
open ATG.TwoSorted ATG.CanonicalStrings ATG.NonstandardStrings
open ATG.GuardedAdviceHull ATG.GuardedAdvicePrograms ATG.CoordinateResourcePrograms
open ATG.BoundedSelectorEval ATG.GuardedPureMod
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

def codeSize (L : Layout) := L.q+1+L.q*36*rowWidth .search L.q+1

def joined (L : Layout) : Bits := marked L++encodeCNF (pathCNF L)

def joinedGate (L : Layout) (x : Nat) : MG :=
  if x<codeSize L then codeGate L x else pathGate L (x-codeSize L)

theorem joinedGate_exact (L : Layout) (H : Fits L) (x m : Nat) :
    holds m (EdgeInput L.N L.next) (joinedGate L x)↔(joined L).getD x false=true := by
  unfold joinedGate joined
  have hlen : (marked L).length=codeSize L := marked_length L
  by_cases he:x<codeSize L
  · rw [if_pos he,codeGate_exact L H]
    simp [List.getD_eq_getElem?_getD,List.getElem?_append,hlen,he]
  · rw [if_neg he,pathGate_exact L H]
    simp [List.getD_eq_getElem?_getD,List.getElem?_append,hlen,he]

theorem joinedGate_depth (L : Layout) (x : Nat) : depthBound 2 (joinedGate L x) := by
  unfold joinedGate
  split
  · exact codeGate_depth _ _
  · exact depth_mono 1 _ (pathGate_depth _ _)

theorem joinedGate_fan (L : Layout) (x : Nat) : fanBound (max 2 L.N) (joinedGate L x) := by
  unfold joinedGate
  split
  · exact codeGate_fan _ _
  · exact fan_mono (by omega : 1≤max 2 L.N) _ (pathGate_fan _ _)

theorem rowGate_edge_independent (L : Layout) (v s i c : Nat) :
    rowGate (nextConst L v) s i=rowGate L s i := by
  classical
  rfl

theorem codeGate_edge_independent (L : Layout) (v x : Nat) :
    codeGate (nextConst L v) x=codeGate L x := by
  rfl

theorem pathWire_edge_independent (L : Layout) (v : Nat) : pathWire (nextConst L v)=pathWire L := by
  rfl

theorem joinedGate_edge_independent (L : Layout) (v x : Nat) :
    joinedGate (nextConst L v) x=joinedGate L x := by
  unfold joinedGate
  have he : codeSize (nextConst L v)=codeSize L := rfl
  rw [he]
  split
  · exact codeGate_edge_independent _ _ _
  · simp [pathGate,pathWire_edge_independent]

theorem joined_canon (L : Layout) : Canon (joined L) := by
  exact Or.inr (by simp [joined,encodeCNF,List.append_assoc])

theorem marked_canon (L : Layout) : Canon (marked L) := by
  exact Or.inr (by unfold marked mark; rw [List.getLast?_append];rfl)

theorem pathCNF_canon (L : Layout) : Canon (encodeCNF (pathCNF L)) := by
  exact Or.inr (by simp [encodeCNF])

/-- Actual old bounded bit formula: free numbers after x are offset,
width; input string zero is the whole joined generator. -/
def sliceFormula : Formula := .bit (.add (.var 1) (.var 0)) 0

def sliceProg (off len : AProgram) : AProgram :=
  .comp sliceFormula (.consN off .nilN) (.consS .input .nilS) len

theorem sliceProg_exact (m : Nat) (H : Nat→Nat) (n : Nat) (X : Bits) (a : Nat→Nat) (off len : AProgram)
    (hx : Canon X) :
    getS (runA m H n X a (sliceProg off len)) =
      trim ((X.drop (getN (runA m H n X a off))).take (getN (runA m H n X a len))) := by
  let o:=getN (runA m H n X a off)
  let b:=getN (runA m H n X a len)
  change trim (comp sliceFormula _ _ b)=trim ((X.drop o).take b)
  apply canon_ext (trim_canon _) (trim_canon _)
  intro i
  rw [trim_bit]
  by_cases hi:i<b
  · change raw.bit i (comp sliceFormula _ _ b)↔_
    rw [comp_bit _ _ _ _ _ hi,trim_bit]
    simp [sliceFormula,Eval,evalTerm,raw,push,numEnv,strEnv,runA,trim_of_canon X hx,rawBit,o,
      List.getElem?_take_of_lt hi,List.getElem?_drop,List.getD_eq_getElem?_getD,getNS,getSS,getS]
  · have h1 : (comp sliceFormula
        (numEnv (runA m H n X a (.consN off .nilN)))
        (strEnv (runA m H n X a (.consS .input .nilS))) b).length=b := comp_length _ _ _ _
    rw [trim_bit]
    constructor
    · intro h;exact (hi (h1 ▸ rawBit_lt h)).elim
    · intro h;have hh:=rawBit_lt h;rw [List.length_take] at hh;omega

def codeProg : AProgram := sliceProg .zero (.advice 0)
def cnfProg : AProgram := sliceProg (.advice 0) (.advice 1)

theorem codeProg_exact (m : Nat) (H : Nat→Nat) (n : Nat) (L : Layout) (a : Nat→Nat)
    (ha : a 0=codeSize L) :
    getS (runA m H n (joined L) a codeProg)=marked L := by
  rw [codeProg,sliceProg_exact _ _ _ _ _ _ _ (joined_canon L)]
  change trim ((joined L).take (a 0))=_
  rw [ha,show codeSize L=(marked L).length from (marked_length L).symm]
  unfold joined
  rw [List.take_left,trim_of_canon _ (marked_canon L)]

theorem cnfProg_exact (m : Nat) (H : Nat→Nat) (n : Nat) (L : Layout) (a : Nat→Nat)
    (ha : a 0=codeSize L) (hb : a 1=(encodeCNF (pathCNF L)).length) :
    getS (runA m H n (joined L) a cnfProg)=encodeCNF (pathCNF L) := by
  rw [cnfProg,sliceProg_exact _ _ _ _ _ _ _ (joined_canon L)]
  change trim (((joined L).drop (a 0)).take (a 1))=_
  rw [ha,hb,show codeSize L=(marked L).length from (marked_length L).symm]
  unfold joined
  rw [List.drop_left,List.take_length,trim_of_canon _ (pathCNF_canon L)]

theorem named_hard_objects (G : AdviceSeed) (L : Nat→Layout)
    (hx : ∀ i,G.input i=joined (L i))
    (ha : ∀ i,G.advice i 0=codeSize (L i))
    (hb : ∀ i,G.advice i 1=(encodeCNF (pathCNF (L i))).length) :
    ∃ E P : (hull G).Str, ∀ i,
      ATG.GuardedAdviceHull.sr G codeProg i=marked (L i) ∧ ATG.GuardedAdviceHull.sr G cnfProg i=encodeCNF (pathCNF (L i)) ∧
      E=namedStr G codeProg ∧ P=namedStr G cnfProg := by
  refine ⟨namedStr G codeProg,namedStr G cnfProg,fun i=>?_⟩
  unfold ATG.GuardedAdviceHull.sr ATG.GuardedAdviceHull.execute
  rw [hx]
  exact ⟨codeProg_exact _ _ _ _ _ (ha i),cnfProg_exact _ _ _ _ _ (ha i) (hb i),rfl,rfl⟩

#print axioms joinedGate_exact
#print axioms joinedGate_depth
#print axioms joinedGate_fan
#print axioms rowGate_edge_independent
#print axioms codeGate_edge_independent
#print axioms pathWire_edge_independent
#print axioms joinedGate_edge_independent
#print axioms joined_canon
#print axioms marked_canon
#print axioms pathCNF_canon
#print axioms sliceProg_exact
#print axioms codeProg_exact
#print axioms cnfProg_exact
#print axioms named_hard_objects
end
end PaperI.HardNative
