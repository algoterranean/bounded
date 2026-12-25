import PaperIIIInterpreterActualSlot

namespace ATGPaperIIIInterpreterSchedule
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIIV0Mod
open ATGPaperIIIModEntail ATGPaperIIICNBare ATGPaperIIICNBarePow
open ATGPaperIIINativePhysicalLayout ATGPaperIIINativePhysicalCover
open ATGPaperIIIInterpreterCode ATGPaperIIIInterpreterMemory ATGPaperIIIInterpreterCheckpoint
open ATGPaperIIIInterpreterGrant
set_option linter.unusedSimpArgs false

theorem actual_layer_source_prefix (M : Model) (HV : Satisfies M V0.Axiom) (g d x : M.Num)
    (I G E X F C W : M.Str) (H : InterpreterStreamTrace M g d x I G E X F C W)
    (hx : M.le (streamBlocks M g d) x) (z h u : M.Num)
    (hz : strict M z d) (hh : strict M h g) (hu : M.le u (beforeSwap M g)) :
    CmdValue M false (streamRaw M x) (streamTime M g d) W (M.add (layerStart M g z) u) h ↔
      checkpointValue M g (streamRaw M x) (streamTime M g d) W z h := by
  let ss : SEnv M:=fun _=>W
  let BF:=basic_facts M HV ss
  rw [checkpoint_cmdValue]
  apply command_value_segment BF HV ss false (streamRaw M x) (streamTime M g d) (layerStart M g z) h u W
  intro v hv
  have hvs:=strict_le_trans BF HV ss _ _ _ hv hu
  obtain ⟨S,hS,hO,_,hTag,hIndex⟩:=layer_interval BF HV ss g d z v hz hvs
  rw [←hIndex]
  exact actual_layer_source_keep M HV g d x I G E X F C W H hx S hS hO hTag h hh

theorem actual_read_source (M : Model) (HV : Satisfies M V0.Axiom) (g d x : M.Num)
    (I G E X F C W : M.Str) (H : InterpreterStreamTrace M g d x I G E X F C W)
    (hx : M.le (streamBlocks M g d) x) (z a u : M.Num)
    (hz : strict M z d) (ha : strict M a g) (hu : strict M u g) :
    CmdValue M false (streamRaw M x) (streamTime M g d) W (readIndex M g z a u) u ↔
      checkpointValue M g (streamRaw M x) (streamTime M g d) W z u := by
  let ss : SEnv M:=fun _=>W
  let BF:=basic_facts M HV ss
  let k:=gateAddr M g a (M.add M.one u)
  have hga:strict M (M.add M.one u) (gateSize M g):=
    gate_pos BF HV ss _ 1 _ _ (gateRead_loc BF HV ss _ _ hu)
  have hk:strict M k (M.mul g (gateSize M g)):=rect_inside_strict BF HV ss _ _ _ _ ha hga
  have hbefore:M.le k (beforeSwap M g):=le_trans BF HV ss _ _ _ hk.1 (BF.B8 _ _)
  have he:readIndex M g z a u=M.add (layerStart M g z) k := layer_slot_addr BF HV ss _ _ _
  rw [he]
  exact actual_layer_source_prefix M HV g d x I G E X F C W H hx z u k hz hu hbefore

theorem actual_rewindInit (M : Model) (HV : Satisfies M V0.Axiom) (g d x : M.Num)
    (I G E X F C W : M.Str) (H : InterpreterStreamTrace M g d x I G E X F C W)
    (hx : M.le (streamBlocks M g d) x) (u h : M.Num) (hu : strict M u g) (hh : strict M h g) :
    CmdValue M false (streamRaw M x) (streamTime M g d) W (suc M (slotAddr M g (.rewindInit u))) h ↔
      CmdValue M false (streamRaw M x) (streamTime M g d) W (slotAddr M g (.rewindInit u)) h := by
  let ss : SEnv M:=fun _=>W
  let BF:=basic_facts M HV ss
  obtain ⟨S0,S1,r,m,a,v,w,hr,hm,ha,_,_,hC,hC',A⟩:=actual_slot_exec M HV g d x I G E X F C W H hx (.rewindInit u) hu
  exact command_source_keep M HV _ _ _ _ W _ _ _ _ _ _ hr hm ha (by decide : 2≤2) (by decide : 2≠9)
    (le_trans BF HV ss _ _ _ hh.1 (streamWidth_time M HV ss g d)) S0 S1 hC hC' A

#print axioms actual_layer_source_prefix
#print axioms actual_read_source
#print axioms actual_rewindInit
end ATGPaperIIIInterpreterSchedule
