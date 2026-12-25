import PaperIVSeries1084ConcreteGate
import PaperIVSeries1084GeneratedNumeric
import PaperIVSeries1084StageComplete

namespace ATG.PaperIVSeries1084
open ATG.TwoSorted PaperI.NativeFormula
open ATG.PaperIVSeries1079 ATG.PaperIVSeries1083
open ATG.PaperIVSeries1083.Gate
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

theorem ev_stageGateAddr (N:NEnv listModel)(S:SEnv listModel)(l I T:Nat)
 (k h t i:E)(d j:Nat)
 (hk:ev N S k d=refK l)(hh:ev N S h d=refH l)
 (ht:ev N S t d=T)(hi:ev N S i d=I):
 ev N S (gateBaseT k h t (gField h i j)) d=
 primaryCount l T+(stageGateBase l I+j)*(3*refK l+3):=by
 simp [gateBaseT,mainCountT,gField,gStage,gStrideT,strideT,
   ev_add,ev_mul,ev_num,hk,hh,ht,hi,primaryCount,stageStride,stageGateBase,gateStride]

theorem actual_stage_gateAccepted (l N I:Nat)(hN:N<2^l)(hI:I<(checkerWitness N).length)
 (n:NEnv listModel)(S:SEnv listModel)(k h t i:E)(d:Nat)
 (hk:ev n S k d=refK l)(hh:ev n S h d=refH l)
 (ht:ev n S t d=(checkerWitness N).length)(hi:ev n S i d=I)
 (hS:S 0=packedReference l N):
 stageGateAccepted n S k h t i d:=by
 have hnum:StageNumeric (checkerWitness N).length (refH l) (F l N) I:=
   (actual_reference_numeric l N hN).2.2.2.2.2.2.2.2 I hI
 obtain ⟨hm,ha,hcap,hq,hpow,hpow',hstep,hfinal⟩:=hnum
 dsimp only at hm ha hcap hq hstep hfinal
 have h3:F l N 3=1:=(global_fields l N).2.2.2.1
 obtain ⟨g0,g1,g2,g3,g4,g5,g6,g7,g8,g9⟩:=stage_gates l N I hI
 dsimp only at g0 g1 g2 g3 g4 g5 g6 g7 g8 g9
 have hga (j:Nat)(hj:j<10):stageGateBase l I+j<GateCount l N:=by
   have hmul:=Nat.mul_le_mul_right (gateStride l) (show I+1≤(checkerWitness N).length by omega)
   rw [Nat.add_mul,Nat.one_mul] at hmul
   unfold stageGateBase GateCount gateStride at *;omega
 have hfa (j:Nat)(hj:j<15):stageAddr (refH l) I j<FieldCount l N:=
   stage_addr_small _ _ _ _ hI (by omega)
 have hgbl (j:Nat):ev n S (gateBaseT k h t (gField h i j)) d=Aux l N (stageGateBase l I+j):=
   ev_stageGateAddr _ _ _ _ _ _ _ _ _ _ _ hk hh ht hi
 have hx (j:Nat)(hj:j<8):j<FieldCount l N:=by unfold FieldCount primaryCount;omega
 have hsa (j:Nat):ev n S (sField h i j) d=stageAddr (refH l) I j:=by rw [ev_stage,hh,hi]
 have hsnext:ev n S (sField h (succ i) 0) d=stageAddr (refH l) (I+1) 0:=by rw [ev_stage,ev_succ,hh,hi]
 unfold stageGateAccepted
 dsimp only
 refine ⟨?_,?_,?_,?_⟩
 · apply actual_mul_gate l N (stageGateBase l I+0) hN n S k _ _ _ _ d hk hS (hga 0 (by decide))
   · rw [ev_num,hsa,hsa,g0];rfl
   · exact hgbl 0
   · rw [ev_num];exact hx 2 (by decide)
   · rw [hsa];exact hfa 1 (by decide)
   · rw [hsa];exact hfa 5 (by decide)
   · rw [ev_num,hsa,hsa];exact hm
 · apply actual_add_gate l N (stageGateBase l I+1) hN n S k _ _ _ _ d hk hS (hga 1 (by decide))
   · rw [ev_num,hsa,hsa,g1];rfl
   · exact hgbl 1
   · rw [hsa];exact hfa 5 (by decide)
   · rw [ev_num];exact hx 3 (by decide)
   · rw [hsa];exact hfa 4 (by decide)
   · rw [hsa,ev_num,hsa];change F l N _+F l N 3=F l N _;rw [h3];exact ha.symm
 · intro hnext
   rw [hi,ht] at hnext
   obtain ⟨hless,hd,hr,hzero,hprod,hpnext,hqnext⟩:=hstep hnext
   refine ⟨?_,?_,?_⟩
   · apply actual_div_gate l N (stageGateBase l I+2) hN n S k _ _ _ _ _ d hk hS (hga 2 (by decide))
     · rw [hsa,hsa,hsa,hsa,g2];rfl
     · exact hgbl 2
     · rw [hsa];exact hfa 3 (by decide)
     · rw [hsa];exact hfa 1 (by decide)
     · rw [hsa];exact hfa 6 (by decide)
     · rw [hsa];exact hfa 7 (by decide)
     · rw [hsa,hsa,hsa,hsa];change F l N _=F l N _*F l N _+F l N _
       rw [hd,hr];simpa only [Nat.mul_comm] using (Nat.div_add_mod _ _).symm
     · rw [hsa,hsa];change F l N _<F l N _;rw [hr];exact Nat.mod_lt _ hq
   · apply actual_mul_gate l N (stageGateBase l I+3) hN n S k _ _ _ _ d hk hS (hga 3 (by decide))
     · rw [hsa,hsa,hsa,g3];rfl
     · exact hgbl 3
     · rw [hsa];exact hfa 0 (by decide)
     · rw [hsa];exact hfa 6 (by decide)
     · rw [hsa];exact hfa 8 (by decide)
     · rw [hsa,hsa,hsa];exact hprod
   · apply actual_add_gate l N (stageGateBase l I+4) hN n S k _ _ _ _ d hk hS (hga 4 (by decide))
     · rw [hsa,ev_num,hsnext,g4];rfl
     · exact hgbl 4
     · rw [hsa];exact hfa 8 (by decide)
     · rw [ev_num];exact hx 3 (by decide)
     · rw [hsnext];exact stage_addr_small _ _ _ _ hnext (by omega)
     · rw [hsa,ev_num,hsnext];change F l N _+F l N 3=F l N _;rw [h3];exact hpnext.symm
 · intro hlast
   rw [hi,ht] at hlast
   obtain ⟨hpass,hp0,hp1,hq0,hr0,hq1,hr1,hout⟩:=hfinal hlast
   refine ⟨?_,?_,?_,?_,?_⟩
   · apply actual_mul_gate l N (stageGateBase l I+5) hN n S k _ _ _ _ d hk hS (hga 5 (by decide))
     · rw [ev_num,hsa,hsa,g5];rfl
     · exact hgbl 5
     · rw [ev_num];exact hx 0 (by decide)
     · rw [hsa];exact hfa 0 (by decide)
     · rw [hsa];exact hfa 9 (by decide)
     · rw [ev_num,hsa,hsa];exact hp0
   · apply actual_mul_gate l N (stageGateBase l I+6) hN n S k _ _ _ _ d hk hS (hga 6 (by decide))
     · rw [ev_num,hsa,hsa,g6];rfl
     · exact hgbl 6
     · rw [ev_num];exact hx 1 (by decide)
     · rw [hsa];exact hfa 0 (by decide)
     · rw [hsa];exact hfa 10 (by decide)
     · rw [ev_num,hsa,hsa];exact hp1
   · apply actual_div_gate l N (stageGateBase l I+7) hN n S k _ _ _ _ _ d hk hS (hga 7 (by decide))
     · rw [hsa,hsa,hsa,hsa,g7];rfl
     · exact hgbl 7
     · rw [hsa];exact hfa 9 (by decide)
     · rw [hsa];exact hfa 1 (by decide)
     · rw [hsa];exact hfa 11 (by decide)
     · rw [hsa];exact hfa 13 (by decide)
     · rw [hsa,hsa,hsa,hsa];change F l N _=F l N _*F l N _+F l N _
       rw [hq0,hr0];simpa only [Nat.mul_comm] using (Nat.div_add_mod _ _).symm
     · rw [hsa,hsa];change F l N _<F l N _;rw [hr0];exact Nat.mod_lt _ hq
   · apply actual_div_gate l N (stageGateBase l I+8) hN n S k _ _ _ _ _ d hk hS (hga 8 (by decide))
     · rw [hsa,hsa,hsa,hsa,g8];rfl
     · exact hgbl 8
     · rw [hsa];exact hfa 10 (by decide)
     · rw [hsa];exact hfa 1 (by decide)
     · rw [hsa];exact hfa 12 (by decide)
     · rw [hsa];exact hfa 14 (by decide)
     · rw [hsa,hsa,hsa,hsa];change F l N _=F l N _*F l N _+F l N _
       rw [hq1,hr1];simpa only [Nat.mul_comm] using (Nat.div_add_mod _ _).symm
     · rw [hsa,hsa];change F l N _<F l N _;rw [hr1];exact Nat.mod_lt _ hq
   · apply actual_add_gate l N (stageGateBase l I+9) hN n S k _ _ _ _ d hk hS (hga 9 (by decide))
     · rw [hsa,ev_num,hsa,g9];rfl
     · exact hgbl 9
     · rw [hsa];exact hfa 11 (by decide)
     · rw [ev_num];exact hx 7 (by decide)
     · rw [hsa];exact hfa 12 (by decide)
     · rw [hsa,ev_num,hsa];exact hout.symm

#print axioms ev_stageGateAddr
#print axioms actual_stage_gateAccepted
end ATG.PaperIVSeries1084
