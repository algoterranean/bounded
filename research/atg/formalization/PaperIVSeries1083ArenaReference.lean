import PaperIVSeries1083Arena

/-! Concrete stage and gate-slot layout for the literal reference checker:
the actual prior checker execution is serialized, plus its arithmetic
products/quotients/remainders, without supplying any huge powers. -/
namespace ATG.PaperIVSeries1083
open ATG.PaperIVSeries1079 ATG.PaperIVSeries1082 ATG.PaperIVSeries1082.Word
open ATG.NonstandardArithmetic ATG.PaperIHorizonCut1072 ATG.CanonicalStrings Filter
noncomputable section
set_option maxHeartbeats 3000000

def refK (l:Nat):Nat:=6*l+30
def refH (l:Nat):Nat:=3*l+10
def stageStride (l:Nat):Nat:=15+12*refH l
def gateStride (l:Nat):Nat:=10+4*refH l
def fieldBase (l i:Nat):Nat:=8+i*stageStride l
def stageGateBase (l i:Nat):Nat:=2+i*gateStride l
def primaryCount (l t:Nat):Nat:=8+t*stageStride l

def padPow : PowRow:=⟨0,0,0,1⟩
def powerPrimary (r:PowRow):List Nat:=
 [r.exponent,r.child,r.square,r.value,r.child*r.child,r.square*10]
def powerBlock (l:Nat)(rs:List PowRow):List Nat:=
 (List.range (refH l)).flatMap fun j=>powerPrimary (rs.getD j padPow)

def stagePrimary (l n:Nat)(w:StageWitness):List Nat:=
 let r:=w.row
 [r.p,r.q,r.inner,r.outer,cap n r.q,2*(n+1)*r.q,
   r.outer/r.q,r.outer%r.q,r.p*(r.outer/r.q),
   n*r.p,(n+1)*r.p,n*r.p/r.q,(n+1)*r.p/r.q,
   n*r.p%r.q,(n+1)*r.p%r.q] ++
   powerBlock l w.innerTrace ++ powerBlock l w.outerTrace

def refPrimary (l n:Nat):List Nat:=
 [n,n+1,2*(n+1),1,0,2,10,checkerBit n] ++
 (checkerWitness n).flatMap (stagePrimary l n)

def addGate (x y z:Nat):Gate:=⟨.add,x,y,z,0⟩
def mulGate (x y z:Nat):Gate:=⟨.mul,x,y,z,0⟩
def divGate (x y q r:Nat):Gate:=⟨.divmod,x,y,q,r⟩

def powGates (base:Nat):List Gate:=
 [mulGate (base+1) (base+1) (base+4),mulGate (base+2) 6 (base+5)]

def stageGates (l i:Nat):List Gate:=
 let B:=fieldBase l i
 [mulGate 2 (B+1) (B+5),addGate (B+5) 3 (B+4),
   divGate (B+3) (B+1) (B+6) (B+7),mulGate B (B+6) (B+8),
   addGate (B+8) 3 (fieldBase l (i+1)),
   mulGate 0 B (B+9),mulGate 1 B (B+10),
   divGate (B+9) (B+1) (B+11) (B+13),
   divGate (B+10) (B+1) (B+12) (B+14),
   addGate (B+11) 7 (B+12)] ++
 (List.range (refH l)).flatMap (fun j=>powGates (B+15+6*j)) ++
 (List.range (refH l)).flatMap (fun j=>powGates (B+15+6*refH l+6*j))

def refGates (l n:Nat):List Gate:=
 [addGate 0 3 1,addGate 1 1 2] ++
 (List.range (checkerWitness n).length).flatMap (stageGates l)

def packedReference (l n:Nat):List Bool:=arena (refK l) (refPrimary l n) (refGates l n)

theorem powerBlock_length (l:Nat)(rs:List PowRow):(powerBlock l rs).length=6*refH l:=by
 simp [powerBlock,powerPrimary,List.length_flatMap,List.sum_replicate,Nat.mul_comm]
theorem stagePrimary_length (l n:Nat)(w:StageWitness):
 (stagePrimary l n w).length=stageStride l:=by
 simp [stagePrimary,powerBlock_length,stageStride];omega
theorem refPrimary_length (l n:Nat):
 (refPrimary l n).length=primaryCount l (checkerWitness n).length:=by
 simp [refPrimary,List.length_flatMap,stagePrimary_length,List.sum_replicate,primaryCount];omega
theorem stageGates_length (l i:Nat):(stageGates l i).length=gateStride l:=by
 simp [stageGates,powGates,List.length_flatMap,List.sum_replicate,gateStride];omega
theorem refGates_length (l n:Nat):(refGates l n).length=2+(checkerWitness n).length*gateStride l:=by
 simp [refGates,List.length_flatMap,stageGates_length,List.sum_replicate];omega

theorem primary_retained (X:Nat→List Bool)(l:Nat→Nat)(hl:RN ultraBase l):
 RN ultraBase (fun i=>(refPrimary (l i) (binPrefix (X i) (l i))).length):=by
 have ht:=referenceStageCount_retained X l hl
 have hh:=rn_add (rn_mul (rn_const ultraBase 3) hl) (rn_const ultraBase 10)
 have hs:=rn_add (rn_const ultraBase 15) (rn_mul (rn_const ultraBase 12) hh)
 have hr:=rn_add (rn_const ultraBase 8) (rn_mul ht hs)
 exact rn_mono hr (Filter.Eventually.of_forall fun i=>by rw [refPrimary_length];rfl)
theorem gates_retained (X:Nat→List Bool)(l:Nat→Nat)(hl:RN ultraBase l):
 RN ultraBase (fun i=>(refGates (l i) (binPrefix (X i) (l i))).length):=by
 have ht:=referenceStageCount_retained X l hl
 have hh:=rn_add (rn_mul (rn_const ultraBase 3) hl) (rn_const ultraBase 10)
 have hs:=rn_add (rn_const ultraBase 10) (rn_mul (rn_const ultraBase 4) hh)
 have hr:=rn_add (rn_const ultraBase 2) (rn_mul ht hs)
 exact rn_mono hr (Filter.Eventually.of_forall fun i=>by rw [refGates_length];rfl)
theorem packedReference_retained (X:Nat→List Bool)(l:Nat→Nat)(hl:RN ultraBase l):
 RN ultraBase (fun i=>(packedReference (l i) (binPrefix (X i) (l i))).length):=
 arena_retained (fun i=>refK (l i)) _ _
   (rn_add (rn_mul (rn_const ultraBase 6) hl) (rn_const ultraBase 30))
   (primary_retained X l hl) (gates_retained X l hl)
theorem packedReference_canonical (l n:Nat):Canon (packedReference l n):=
 arena_canonical _ _ _
theorem packedReference_actual_length (l n:Nat):
 (packedReference l n).length =
 (primaryCount l (checkerWitness n).length+
  (2+(checkerWitness n).length*gateStride l)*gateRows (refK l))*(2*refK l+1)+1:=by
 rw [packedReference,arena_length,arenaRows,refPrimary_length,refGates_length]
theorem stage_primary_exact (l n i j:Nat)(hi:i<(checkerWitness n).length)(hj:j<stageStride l):
 (refPrimary l n).getD (fieldBase l i+j) 0 =
 (stagePrimary l n ((checkerWitness n).getD i defaultStage)).getD j 0 :=by
 unfold refPrimary fieldBase
 rw [show 8+i*stageStride l+j=8+(i*stageStride l+j) by omega,
     List.getD_append_right _ _ _ _ (by simp)]
 simp only [List.length_cons,List.length_nil,Nat.reduceAdd,Nat.add_sub_cancel_left]
 exact flatMap_getD_rect _ _ _ (fun w _=>stagePrimary_length _ _ w) _ _ hi hj defaultStage
theorem pow_primary_exact (l:Nat)(rs:List PowRow)(i j:Nat)(hi:i<refH l)(hj:j<6):
 (powerBlock l rs).getD (i*6+j) 0=(powerPrimary (rs.getD i padPow)).getD j 0:=by
 unfold powerBlock
 rw [flatMap_getD_rect _ _ 6 (by intro a ha;simp [powerPrimary]) _ _ (by simpa using hi) hj 0]
 have he : (List.range (refH l)).getD i 0=i:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_range hi,Option.getD_some]
 rw [he]

#print axioms powerBlock_length
#print axioms stagePrimary_length
#print axioms refPrimary_length
#print axioms stageGates_length
#print axioms refGates_length
#print axioms primary_retained
#print axioms gates_retained
#print axioms packedReference_retained
#print axioms packedReference_canonical
#print axioms packedReference_actual_length
#print axioms stage_primary_exact
#print axioms pow_primary_exact
end
end ATG.PaperIVSeries1083
