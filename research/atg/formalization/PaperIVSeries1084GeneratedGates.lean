import PaperIVSeries1083ArenaTopology

namespace ATG.PaperIVSeries1084
open ATG.PaperIVSeries1079 ATG.PaperIVSeries1083
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

def G (l n i:Nat):Gate:=(refGates l n).getD i default
theorem global_gates (l n:Nat):
 G l n 0=addGate 0 3 1 ∧ G l n 1=addGate 1 1 2:=by
 simp [G,refGates,List.getD]

theorem stage_gates (l n i:Nat)(hi:i<(checkerWitness n).length):
 let B:=fieldBase l i
 let g:=fun j=>G l n (stageGateBase l i+j)
 g 0=mulGate 2 (B+1) (B+5) ∧ g 1=addGate (B+5) 3 (B+4) ∧
 g 2=divGate (B+3) (B+1) (B+6) (B+7) ∧ g 3=mulGate B (B+6) (B+8) ∧
 g 4=addGate (B+8) 3 (fieldBase l (i+1)) ∧
 g 5=mulGate 0 B (B+9) ∧ g 6=mulGate 1 B (B+10) ∧
 g 7=divGate (B+9) (B+1) (B+11) (B+13) ∧
 g 8=divGate (B+10) (B+1) (B+12) (B+14) ∧ g 9=addGate (B+11) 7 (B+12):=by
 have h (j:Nat)(hj:j<10):
   G l n (stageGateBase l i+j)=(stageGates l i).getD j default:=
   stage_gate_exact _ _ _ _ hi (by unfold gateStride;omega)
 dsimp only
 rw [h 0 (by decide),h 1 (by decide),h 2 (by decide),h 3 (by decide),h 4 (by decide),
     h 5 (by decide),h 6 (by decide),h 7 (by decide),h 8 (by decide),h 9 (by decide)]
 simp [stageGates,List.getD]

theorem pow_gates (l n i j:Nat)(outer:Bool)(hi:i<(checkerWitness n).length)(hj:j<refH l):
 let B:=fieldBase l i+15+(if outer then 6*refH l else 0)+6*j
 let g:=stageGateBase l i+10+(if outer then 2*refH l else 0)+2*j
 G l n g=mulGate (B+1) (B+1) (B+4) ∧ G l n (g+1)=mulGate (B+2) 6 (B+5):=by
 let B:=fieldBase l i+15+(if outer then 6*refH l else 0)+6*j
 let g:=stageGateBase l i+10+(if outer then 2*refH l else 0)+2*j
 have hh (a:Nat)(ha:a<2):
    G l n (g+a)=(powGates B).getD a default:=by
   have hb:10+(if outer then 2*refH l else 0)+2*j+a<gateStride l:=by
     unfold gateStride;cases outer <;> simp <;> omega
   unfold g G
   rw [show stageGateBase l i+10+(if outer then 2*refH l else 0)+2*j+a=
     stageGateBase l i+(10+(if outer then 2*refH l else 0)+2*j+a) by omega,
     stage_gate_exact _ _ _ _ hi hb]
   unfold stageGates
   rw [List.append_assoc,List.getD_append_right _ _ _ _ (by simp;omega)]
   cases outer
   · simp only [Bool.false_eq_true,if_false,Nat.zero_add,List.length_cons,List.length_nil,Nat.reduceAdd]
     have hlen:((List.range (refH l)).flatMap fun j=>powGates (fieldBase l i+15+6*j)).length=2*refH l:=by
       simp [List.length_flatMap,powGates,List.sum_replicate,Nat.mul_comm]
     rw [List.getD_append _ _ _ _ (by rw [hlen];omega)]
     rw [show 10+0+2*j+a-10=j*2+a by omega]
     rw [flat_rect _ _ 2 (by intro v hv;simp [powGates]) _ _ (by simpa using hj) ha 0 default]
     rw [show (List.range (refH l)).getD j 0=j by
       rw [List.getD_eq_getElem?_getD,List.getElem?_range hj,Option.getD_some]]
     rfl
   · simp only [if_true,List.length_cons,List.length_nil,Nat.reduceAdd]
     have hlen:((List.range (refH l)).flatMap fun j=>powGates (fieldBase l i+15+6*j)).length=2*refH l:=by
       simp [List.length_flatMap,powGates,List.sum_replicate,Nat.mul_comm]
     rw [List.getD_append_right _ _ _ _ (by rw [hlen];omega),hlen]
     rw [show 10+2*refH l+2*j+a-10-2*refH l=j*2+a by omega]
     rw [flat_rect _ _ 2 (by intro v hv;simp [powGates]) _ _ (by simpa using hj) ha 0 default]
     rw [show (List.range (refH l)).getD j 0=j by
       rw [List.getD_eq_getElem?_getD,List.getElem?_range hj,Option.getD_some]]
     rfl
 change G l n g=_ ∧ G l n (g+1)=_
 rw [←Nat.add_zero g,hh 0 (by decide),hh 1 (by decide)]
 simp [powGates,List.getD,B]

#print axioms global_gates
#print axioms stage_gates
#print axioms pow_gates
end ATG.PaperIVSeries1084
