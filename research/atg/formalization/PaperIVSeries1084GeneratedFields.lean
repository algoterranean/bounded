import PaperIVSeries1084GeneratedGrid

namespace ATG.PaperIVSeries1084
open ATG.PaperIVSeries1077 ATG.PaperIVSeries1078 ATG.PaperIVSeries1079
open ATG.PaperIVSeries1082 ATG.PaperIVSeries1083
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false

def F (l n i:Nat):Nat:=(refPrimary l n).getD i 0
def W (n i:Nat):StageWitness:=(checkerWitness n).getD i defaultStage
def P (n i j:Nat)(outer:Bool):PowRow:=
 (if outer then (W n i).outerTrace else (W n i).innerTrace).getD j padPow

theorem global_fields (l n:Nat):
 F l n 0=n ∧ F l n 1=n+1 ∧ F l n 2=2*(n+1) ∧
 F l n 3=1 ∧ F l n 4=0 ∧ F l n 5=2 ∧ F l n 6=10 ∧ F l n 7=checkerBit n:=by
 simp [F,refPrimary,List.getD]

theorem stage_fields (l n i:Nat)(hi:i<(checkerWitness n).length):
 let w:=W n i
 let r:=w.row
 let s:=fun p=>F l n (stageAddr (refH l) i p)
 s 0=r.p ∧ s 1=r.q ∧ s 2=r.inner ∧ s 3=r.outer ∧ s 4=cap n r.q ∧ s 5=2*(n+1)*r.q ∧
 s 6=r.outer/r.q ∧ s 7=r.outer%r.q ∧ s 8=r.p*(r.outer/r.q) ∧ s 9=n*r.p ∧
 s 10=(n+1)*r.p ∧ s 11=n*r.p/r.q ∧ s 12=(n+1)*r.p/r.q ∧ s 13=n*r.p%r.q ∧ s 14=(n+1)*r.p%r.q:=by
 have hh (j:Nat)(hj:j<15):
   F l n (stageAddr (refH l) i j)=(stagePrimary l n (W n i)).getD j 0:=by
   exact stage_primary_exact _ _ _ _ hi (by unfold stageStride;omega)
 dsimp only
 rw [hh 0 (by decide),hh 1 (by decide),hh 2 (by decide),hh 3 (by decide),
     hh 4 (by decide),hh 5 (by decide),hh 6 (by decide),hh 7 (by decide),hh 8 (by decide),
     hh 9 (by decide),hh 10 (by decide),hh 11 (by decide),hh 12 (by decide),hh 13 (by decide),hh 14 (by decide)]
 simp [stagePrimary,List.getD]

theorem power_fields (l n i j:Nat)(outer:Bool)(hi:i<(checkerWitness n).length)(hj:j<refH l):
 let r:=P n i j outer
 let f:=fun p=>F l n (powerAddr (refH l) i j outer p)
 f 0=r.exponent ∧ f 1=r.child ∧ f 2=r.square ∧ f 3=r.value ∧ f 4=r.child*r.child ∧ f 5=r.square*10:=by
 have hh (a:Nat)(ha:a<6):
   F l n (powerAddr (refH l) i j outer a)=(powerPrimary (P n i j outer)).getD a 0:=by
   have h1:j*6+a<6*refH l:=by omega
   have h2:15+(if outer then 6*refH l else 0)+6*j+a<stageStride l:=by
     unfold stageStride
     cases outer <;> simp <;> omega
   unfold F powerAddr stageAddr
   rw [show 8+i*(15+12*refH l)+15+(if outer then 6*refH l else 0)+6*j+a=
     fieldBase l i+(15+(if outer then 6*refH l else 0)+6*j+a) by unfold fieldBase stageStride;omega]
   rw [stage_primary_exact _ _ _ _ hi h2]
   unfold stagePrimary
   rw [List.append_assoc,List.getD_append_right _ _ _ _ (by simp;omega)]
   simp only [List.length_cons,List.length_nil,Nat.reduceAdd,Nat.add_sub_cancel_left]
   cases outer
   · simp only [Bool.false_eq_true,if_false,Nat.zero_add]
     rw [List.getD_append _ _ _ _ (by rw [powerBlock_length];omega)]
     rw [show 15+0+6*j+a-15=j*6+a by omega]
     exact pow_primary_exact _ _ _ _ hj ha
   · simp only [if_true]
     rw [List.getD_append_right _ _ _ _ (by rw [powerBlock_length];omega),powerBlock_length]
     rw [show 15+6*refH l+6*j+a-15-6*refH l=j*6+a by omega]
     exact pow_primary_exact _ _ _ _ hj ha
 dsimp only
 rw [hh 0 (by decide),hh 1 (by decide),hh 2 (by decide),hh 3 (by decide),hh 4 (by decide),hh 5 (by decide)]
 simp [powerPrimary,List.getD]

theorem cap_pos_ten (n i:Nat)(hi:i<(checkerWitness n).length):10≤cap n (W n i).row.q:=by
 have hq: (W n i).row.q=ultraDen i:=(actual_stage_schedule _ _ hi).2
 have hh:∀ j,10≤ultraDen j:=by
   intro j;induction j with
   | zero=>decide
   | succ j ih=>
     have hq:=ultra_den_quadratic j
     nlinarith
 have hhi:=hh i
 unfold cap
 rw [hq]
 nlinarith

theorem generated_powGrid (l n i:Nat)(outer:Bool)(hn:n<2^l)(hi:i<(checkerWitness n).length):
 PowGrid (cap n (W n i).row.q) 10
   (if outer then (W n i).row.inner else (W n i).row.q)
   (if outer then (W n i).row.outer else (W n i).row.inner)
   (refH l) (fun j=>P n i j outer):=by
 have hmem:W n i∈checkerWitness n:=by
   simpa [W,List.getD,List.getElem?_eq_getElem,hi] using List.getElem_mem hi
 obtain ⟨hv,_,_⟩:=actual_stage_info _ _ hi
 have hl:=stage_power_lengths l n hn (W n i) hmem
 have hc:=cap_pos_ten n i hi
 cases outer
 · exact validPow_grid _ _ _ _ _ _ (by omega) hv.2.2.1 hl.1
 · exact validPow_grid _ _ _ _ _ _ (by omega) hv.2.2.2 hl.2

#print axioms global_fields
#print axioms stage_fields
#print axioms power_fields
#print axioms cap_pos_ten
#print axioms generated_powGrid
end ATG.PaperIVSeries1084
