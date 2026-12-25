import PaperIIIInterpreterSlotArithmetic

namespace ATGPaperIIIInterpreterSchedule
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIIV0Mod
open ATGPaperIIIModEntail ATGPaperIIICNBare ATGPaperIIICNBarePow
open ATGPaperIIINativePhysicalLayout ATGPaperIIINativePhysicalCover
open ATG.GuardedResourcePrograms
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000

/-- Local command effects, phrased on the actual supplied W. No complete
    circuit recurrence or output witness is assumed. -/
structure LocalValueLaws (M : Model) (g d n T : M.Num) (I W : M.Str) : Prop where
  load : ∀ x,strict M x g→(CmdValue M false n T W (suc M x) x ↔ M.bit x I)
  load_other : ∀ x h,strict M x g→strict M h g→h≠x→
    (CmdValue M false n T W (suc M x) h ↔ CmdValue M false n T W x h)
  rewindInit : ∀ x h,strict M x g→strict M h g→
    (CmdValue M false n T W (suc M (slotAddr M g (.rewindInit x))) h ↔
      CmdValue M false n T W (slotAddr M g (.rewindInit x)) h)
  source_keep : ∀ S,SlotWell M g d S→ outerTag M S=2→layerTag M S≠2→
    ∀ h,strict M h g→(CmdValue M false n T W (suc M (slotAddr M g S)) h ↔
      CmdValue M false n T W (slotAddr M g S) h)
  dest_keep : ∀ S,SlotWell M g d S→ outerTag M S=2→layerTag M S≠2→
    ∀ h,strict M h g→(∀ z,S≠.putGate z h)→
      (CmdValue M true n T W (suc M (slotAddr M g S)) h ↔
        CmdValue M true n T W (slotAddr M g S) h)
  put : ∀ z x,strict M z d→strict M x g→
    (CmdValue M true n T W (suc M (slotAddr M g (.putGate z x))) x ↔ readAcc M g n T W z x g)
  swap : ∀ z h,strict M z d→strict M h g→
    (CmdValue M false n T W (suc M (slotAddr M g (.swap z))) h ↔
      CmdValue M true n T W (slotAddr M g (.swap z)) h)

structure LocalReadLaws (M : Model) (g d n T : M.Num) (G E W : M.Str) : Prop where
  beginAnd : ∀ z x,strict M z d→strict M x g→M.bit (pairM M (suc M z) x) G→
    readAcc M g n T W z x M.zero
  beginOr : ∀ z x,strict M z d→strict M x g→¬M.bit (pairM M (suc M z) x) G→
    ¬readAcc M g n T W z x M.zero
  readAnd : ∀ z x u,strict M z d→strict M x g→strict M u g→M.bit (pairM M (suc M z) x) G→
    (readAcc M g n T W z x (suc M u) ↔ readAcc M g n T W z x u ∧
      (Selected M E z x u→CmdValue M false n T W (readIndex M g z x u) u))
  readOr : ∀ z x u,strict M z d→strict M x g→strict M u g→¬M.bit (pairM M (suc M z) x) G→
    (readAcc M g n T W z x (suc M u) ↔ readAcc M g n T W z x u ∨
      (Selected M E z x u ∧ CmdValue M false n T W (readIndex M g z x u) u))

variable {M : Model} (F : BasicFacts M) (HV : Satisfies M V0.Axiom) (s : SEnv M)
include F HV s

theorem initial_checkpoint (g d n T : M.Num) (I W : M.Str) (L : LocalValueLaws M g d n T I W)
    (h : M.Num) (hh : strict M h g) : checkpointValue M g n T W M.zero h ↔ M.bit h I := by
  have hle:M.le (suc M h) (M.add g g):=
    le_trans F HV s _ _ _ (suc_le_of_strict F _ _ hh) (F.B8 _ _)
  have H := segment_value_between F HV s false n T (suc M h) (M.add g g) h W hle (by
    intro k hk hEnd
    rcases init_region F HV s g k hEnd with hkg|⟨u,hu,rfl⟩
    · have hne:h≠k:=fun he=>not_suc_le_self F h (he.symm ▸ hk)
      exact L.load_other k h hkg hh hne
    · exact L.rewindInit u h hu hh)
  rw [checkpoint_cmdValue,layerStart_zero F HV s,H]
  exact L.load h hh

theorem layer_source_prefix (g d n T : M.Num) (I W : M.Str) (L : LocalValueLaws M g d n T I W)
    (z h u : M.Num) (hz : strict M z d) (hh : strict M h g) (hu : M.le u (beforeSwap M g)) :
    CmdValue M false n T W (M.add (layerStart M g z) u) h ↔ checkpointValue M g n T W z h := by
  rw [checkpoint_cmdValue]
  apply command_value_segment F HV s false n T (layerStart M g z) h u W
  intro v hv
  have hvs:=strict_le_trans F HV s _ _ _ hv hu
  obtain ⟨S,hS,hO,_,hTag,hIndex⟩:=layer_interval F HV s g d z v hz hvs
  rw [←hIndex]
  exact L.source_keep S hS hO hTag h hh

theorem read_source (g d n T : M.Num) (I W : M.Str) (L : LocalValueLaws M g d n T I W)
    (z x u : M.Num) (hz : strict M z d) (hx : strict M x g) (hu : strict M u g) :
    CmdValue M false n T W (readIndex M g z x u) u ↔ checkpointValue M g n T W z u := by
  let a:=gateAddr M g x (M.add M.one u)
  have hga:strict M (M.add M.one u) (gateSize M g):=
    gate_pos F HV s _ 1 _ _ (gateRead_loc F HV s _ _ hu)
  have ha:strict M a (M.mul g (gateSize M g)):=
    rect_inside_strict F HV s _ _ _ _ hx hga
  have hbefore:M.le a (beforeSwap M g):=le_trans F HV s _ _ _ ha.1 (F.B8 _ _)
  have he:readIndex M g z x u=M.add (layerStart M g z) a := layer_slot_addr F HV s _ _ _
  rw [he]
  exact layer_source_prefix F HV s g d n T I W L z u a hz hu hbefore

theorem put_lt_swap (g z x : M.Num) (hx : strict M x g) :
    strict M (slotAddr M g (.putGate z x)) (slotAddr M g (.swap z)) := by
  let a:=M.add M.one (M.add g (M.add g M.zero))
  have ha:strict M a (gateSize M g):=gate_pos F HV s _ 3 _ _ (gatePut_loc F HV s _)
  have hb:=rect_inside_strict F HV s x g a (gateSize M g) hx ha
  have hc:strict M (M.add (M.mul x (gateSize M g)) a) (beforeSwap M g):=
    strict_le_trans F HV s _ _ _ hb (F.B8 _ _)
  simp only [swap_index F HV s,slotAddr,layer_slot_addr F HV s,gateAddr,F.B3]
  exact add_strict_left F HV s _ _ _ (by simpa only [a,F.B3,beforeSwap] using hc)

theorem put_after_start (g z x : M.Num) : M.le (layerStart M g z) (slotAddr M g (.putGate z x)) := by
  simp only [slotAddr,layer_slot_addr F HV s]
  exact F.B8 _ _

theorem layer_dest_after_put (g d n T : M.Num) (I W : M.Str) (L : LocalValueLaws M g d n T I W)
    (z x : M.Num) (hz : strict M z d) (hx : strict M x g) :
    CmdValue M true n T W (slotAddr M g (.swap z)) x ↔ readAcc M g n T W z x g := by
  let P:=slotAddr M g (.putGate z x)
  let Q:=slotAddr M g (.swap z)
  have hl:M.le (suc M P) Q:=suc_le_of_strict F _ _ (put_lt_swap F HV s g z x hx)
  have hp:M.le (layerStart M g z) P:=put_after_start F HV s g z x
  have H:=segment_value_between F HV s true n T (suc M P) Q x W hl (by
    intro k hk hEnd
    have hs : M.le (layerStart M g z) k :=
      le_trans F HV s _ _ _ (le_suc F _ _ hp) hk
    have hEnd' : strict M k (M.add (layerStart M g z) (beforeSwap M g)):=by
      change strict M k (slotAddr M g (.swap z)) at hEnd
      simpa only [swap_index F HV s] using hEnd
    obtain ⟨u,hu,he⟩:=actual_offset F HV s _ _ _ hs hEnd'
    obtain ⟨S,hS,hO,hR,hTag,hIndex⟩:=layer_interval F HV s g d z u hz hu
    have hIx : slotAddr M g S=k:=hIndex.trans he.symm
    have hne : ∀ z',S≠.putGate z' x := by
      intro z' hS'
      have Hz : z'=z := by simpa [hS',row] using hR
      have he' : P=k := by simpa [P,hS',Hz] using hIx
      exact not_suc_le_self F P (he'.symm ▸ hk)
    rw [←hIx]
    exact L.dest_keep S hS hO hTag x hx hne)
  exact H.trans (L.put z x hz hx)

theorem next_checkpoint_acc (g d n T : M.Num) (I W : M.Str) (L : LocalValueLaws M g d n T I W)
    (z x : M.Num) (hz : strict M z d) (hx : strict M x g) :
    checkpointValue M g n T W (suc M z) x ↔ readAcc M g n T W z x g := by
  rw [checkpoint_cmdValue,←swap_next F HV s]
  exact (L.swap z x hz hx).trans (layer_dest_after_put F HV s g d n T I W L z x hz hx)

/-- Actual full original MCVP checkpoint recurrence now follows from
    explicit local command effects, with actual bounded induction for
    arbitrary nonstandard gate count, not a standard finite array. -/
theorem checkpointLaws_of_local (g d n T : M.Num) (I G E W : M.Str)
    (L : LocalValueLaws M g d n T I W) (R : LocalReadLaws M g d n T G E W) :
    CheckpointLaws M g d n T I G E W := by
  intro x hx z hz
  refine ⟨initial_checkpoint F HV s g d n T I W L x hx,?_⟩
  rw [next_checkpoint_acc F HV s g d n T I W L z x hz hx]
  by_cases hG:M.bit (pairM M (suc M z) x) G
  · have H:=and_fold F HV s g n T W E z x (R.beginAnd z x hz hx hG) (by
      intro u hu
      rw [R.readAnd z x u hz hx hu hG,read_source F HV s g d n T I W L z x u hz hx hu])
    simpa [AndPrefix,Selected,hG] using H
  · have H:=or_fold F HV s g n T W E z x (R.beginOr z x hz hx hG) (by
      intro u hu
      rw [R.readOr z x u hz hx hu hG,read_source F HV s g d n T I W L z x u hz hx hu])
    simpa [OrPrefix,Selected,hG] using H

theorem mcvp_of_local (g d n T : M.Num) (I G E W : M.Str)
    (L : LocalValueLaws M g d n T I W) (R : LocalReadLaws M g d n T G E W) :
    ∃ Y,MCVPView M g d E G I Y :=
  mcvp_from_checkpoints M HV g d n T I G E W (checkpointLaws_of_local F HV s _ _ _ _ _ _ _ _ L R)

#print axioms initial_checkpoint
#print axioms layer_source_prefix
#print axioms read_source
#print axioms put_lt_swap
#print axioms layer_dest_after_put
#print axioms next_checkpoint_acc
#print axioms checkpointLaws_of_local
#print axioms mcvp_of_local
end ATGPaperIIIInterpreterSchedule
