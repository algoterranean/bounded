import PaperIVSeries1084ArenaGate
import PaperIVSeries1084GeneratedGates

namespace ATG.PaperIVSeries1084
open ATG.TwoSorted PaperI.NativeFormula
open ATG.PaperIVSeries1079 ATG.PaperIVSeries1083
open ATG.PaperIVSeries1083.Gate
set_option maxHeartbeats 3000000

def FieldCount (l n:Nat):Nat:=primaryCount l (checkerWitness n).length
def GateCount (l n:Nat):Nat:=2+(checkerWitness n).length*gateStride l
def Aux (l n g:Nat):Nat:=FieldCount l n+g*(3*refK l+3)

theorem actual_add_gate (l N g:Nat)(hN:N<2^l)
 (n:NEnv listModel)(S:SEnv listModel)(k x y z aux:E)(d:Nat)
 (hk:ev n S k d=refK l)(hS:S 0=packedReference l N)
 (hg:g<GateCount l N)
 (hG:G l N g=addGate (ev n S x d) (ev n S y d) (ev n S z d))
 (ha:ev n S aux d=Aux l N g)
 (hx:ev n S x d<FieldCount l N)(hy:ev n S y d<FieldCount l N)(hz:ev n S z d<FieldCount l N)
 (hs:(refPrimary l N).getD (ev n S x d) 0+(refPrimary l N).getD (ev n S y d) 0=
    (refPrimary l N).getD (ev n S z d) 0):
 Eval listModel n S (opAdd k x y z aux d):=by
 have hG':(refGates l N).getD g default=addGate (ev n S x d) (ev n S y d) (ev n S z d):=hG
 apply arena_add_eval n S k x y z aux d (refK l) g (refPrimary l N) (refGates l N)
 · rwa [refGates_length]
 · rw [hG'];rfl
 · exact hk
 · exact hS
 · rw [hG'];rfl
 · rw [hG'];rfl
 · rw [hG'];rfl
 · rw [ref_gate_base_exact];exact ha
 · rw [hG',refPrimary_length];exact hx
 · rw [hG',refPrimary_length];exact hy
 · rw [hG',refPrimary_length];exact hz
 · exact ref_primary_bounded l N hN
 · rw [hG'];exact hs

theorem actual_mul_gate (l N g:Nat)(hN:N<2^l)
 (n:NEnv listModel)(S:SEnv listModel)(k x y z aux:E)(d:Nat)
 (hk:ev n S k d=refK l)(hS:S 0=packedReference l N)
 (hg:g<GateCount l N)
 (hG:G l N g=mulGate (ev n S x d) (ev n S y d) (ev n S z d))
 (ha:ev n S aux d=Aux l N g)
 (hx:ev n S x d<FieldCount l N)(hy:ev n S y d<FieldCount l N)(hz:ev n S z d<FieldCount l N)
 (hs:(refPrimary l N).getD (ev n S z d) 0=
    (refPrimary l N).getD (ev n S x d) 0*(refPrimary l N).getD (ev n S y d) 0):
 Eval listModel n S (opMul k x y z aux d):=by
 have hG':(refGates l N).getD g default=mulGate (ev n S x d) (ev n S y d) (ev n S z d):=hG
 apply arena_mul_eval n S k x y z aux d (refK l) g (refPrimary l N) (refGates l N)
 · rwa [refGates_length]
 · rw [hG'];rfl
 · exact hk
 · exact hS
 · rw [hG'];rfl
 · rw [hG'];rfl
 · rw [hG'];rfl
 · rw [ref_gate_base_exact];exact ha
 · rw [hG',refPrimary_length];exact hx
 · rw [hG',refPrimary_length];exact hy
 · rw [hG',refPrimary_length];exact hz
 · exact ref_primary_bounded l N hN
 · rw [hG'];exact hs

theorem actual_div_gate (l N g:Nat)(hN:N<2^l)
 (n:NEnv listModel)(S:SEnv listModel)(k x y q r aux:E)(d:Nat)
 (hk:ev n S k d=refK l)(hS:S 0=packedReference l N)
 (hg:g<GateCount l N)
 (hG:G l N g=divGate (ev n S x d) (ev n S y d) (ev n S q d) (ev n S r d))
 (ha:ev n S aux d=Aux l N g)
 (hx:ev n S x d<FieldCount l N)(hy:ev n S y d<FieldCount l N)
 (hq:ev n S q d<FieldCount l N)(hr:ev n S r d<FieldCount l N)
 (hs:(refPrimary l N).getD (ev n S x d) 0=
    (refPrimary l N).getD (ev n S q d) 0*(refPrimary l N).getD (ev n S y d) 0+
     (refPrimary l N).getD (ev n S r d) 0)
 (hl:(refPrimary l N).getD (ev n S r d) 0<(refPrimary l N).getD (ev n S y d) 0):
 Eval listModel n S (opDivMod k x y q r aux d):=by
 have hG':(refGates l N).getD g default=divGate (ev n S x d) (ev n S y d) (ev n S q d) (ev n S r d):=hG
 apply arena_div_eval n S k x y q r aux d (refK l) g (refPrimary l N) (refGates l N)
 · rwa [refGates_length]
 · rw [hG'];rfl
 · exact hk
 · exact hS
 · rw [hG'];rfl
 · rw [hG'];rfl
 · rw [hG'];rfl
 · rw [hG'];rfl
 · rw [ref_gate_base_exact];exact ha
 · rw [hG',refPrimary_length];exact hx
 · rw [hG',refPrimary_length];exact hy
 · rw [hG',refPrimary_length];exact hq
 · rw [hG',refPrimary_length];exact hr
 · exact ref_primary_bounded l N hN
 · rw [hG'];exact hs
 · rw [hG'];exact hl

#print axioms actual_add_gate
#print axioms actual_mul_gate
#print axioms actual_div_gate
end ATG.PaperIVSeries1084
