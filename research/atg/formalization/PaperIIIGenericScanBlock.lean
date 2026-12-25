import PaperIIIGenericScanStep
import PaperIIICNBarePow
open ATGPaperIIIGenericScanRank

namespace ATGPaperIIIGenericScanBlock
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open PaperI.Native PaperI.NativeFormula
open ATGPaperIIIModEntail ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIIV0Mod
open ATGPaperIIICNBarePow ATGPaperIIIGenericScanRank ATGPaperIIIGenericScanRows ATGPaperIIIGenericScanStep ATGPaperIIIModNative

def posM (M : Model) (j : M.Num) (k : Nat) := M.add (M.mul (nv M 24) j) (nv M k)
def elapsed (M : Model) (j : M.Num) (k : Nat) := suc M (posM M j k)

theorem pos_bound (M : Model) (HV : Satisfies M V0.Axiom) (s : SEnv M)
    (j r : M.Num) (hjr : strict M j r) (k : Nat) (hk : k<24) :
    strict M (posM M j k) (M.mul (nv M 24) r) := by
  let F := basic_facts M HV s
  unfold posM
  rw [mul_comm F HV s (nv M 24) j,mul_comm F HV s (nv M 24) r]
  have h := rect_inside F HV s j j (nv M k) 24 (le_refl F _) (nv_strict F k 24 hk)
  exact strict_le_trans F HV s _ _ _ h (scale_mono F HV s _ _ 24 (suc_le_of_strict F _ _ hjr))

theorem elapsed_next (M : Model) (HV : Satisfies M V0.Axiom) (s : SEnv M) (j : M.Num) (k : Nat) :
    elapsed M j (k+1)=suc M (elapsed M j k) := by
  let F := basic_facts M HV s
  unfold elapsed posM
  rw [nv_suc (M:=M) k,F.B4]

noncomputable def readBit (M : Model) (F : M.Str) (i : M.Num) : Bool := by
  classical
  exact decide (M.bit i F)

def expectedState (m a : Nat) (sensor : Bool) (k : Nat) : Nat :=
  24*(if k<6 then a else (a+(if sensor then 1 else 0))%m)+k%24

theorem expectedState_bound (m a k : Nat) (hm : 0<m) (ha : a<m) (sensor : Bool) :
    expectedState m a sensor k<mq m := by
  unfold expectedState mq
  have h1 := Nat.mod_lt k (by decide : 0<24)
  have h2 := Nat.mod_lt (a+(if sensor then 1 else 0)) hm
  split <;> omega

theorem expectedState_step (m a k : Nat) (_hm : 0<m) (ha : a<m) (hk : k<24)
    (sensor data : Bool) (Hs : k=5 → data=sensor) :
    (scanRow m (expectedState m a sensor k) (if data then 2 else 1) 0 0).dest=
      expectedState m a sensor (k+1) := by
  have hmod : k%24=k := Nat.mod_eq_of_lt hk
  have hphase : expectedState m a sensor k%24=k := by
    unfold expectedState
    rw [hmod]
    simp [hmod]
  have hres : expectedState m a sensor k/24=(if k<6 then a else (a+(if sensor then 1 else 0))%m) := by
    unfold expectedState
    rw [hmod,Nat.mul_add_div (by decide : 0<24),Nat.div_eq_of_lt hk,Nat.add_zero]
  have hpos : (if data then 2 else 1)≠0 := by cases data <;> decide
  have hnot : (if data then 2 else 1)≠3 := by cases data <;> decide
  unfold scanRow
  simp only [hpos,hnot,if_false]
  rw [hphase,hres]
  unfold expectedState
  by_cases h5:k=5
  · subst k
    have he := Hs rfl
    subst data
    cases sensor <;> simp [Nat.mul_comm]
  · by_cases h6:k<6
    · have h6' : k+1<6 := by omega
      simp [h6,h6',h5,Nat.mod_eq_of_lt ha,Nat.add_comm,Nat.mul_comm]
    · have h6' : ¬k+1<6 := by omega
      simp [h6,h6',h5,Nat.add_comm,Nat.mul_comm]

/-- Finite unrolling of the actual generic native checker through all 24
    elapsed rows of one tautology block, with its true input head.
    Only the sixth raw data bit controls the residue. No assumption on
    other raw bits or hidden work fields. -/
theorem generic_block_checkpoint (M : Model) (HV : Satisfies M V0.Axiom)
    (m : Nat) (hm : 0<m) (r x j : M.Num) (hjr : strict M j r) (hrx : M.le r x)
    (E W F : M.Str) (hE : FixedBits M E (markedCode m)) (hW : RankBits M W (mq m))
    (V : RowsView M (nv M (mq m)) (nv M (width (mq m))) (M.mul (nv M 24) x)
      (suc M (M.mul (nv M 24) r)) E W F)
    (a : Nat) (ha : a<m)
    (hstart : stateAt M (nv M (mq m)) (nv M (width (mq m))) (M.mul (nv M 24) x)
      (suc M (M.mul (nv M 24) r)) W (elapsed M j 0) (nv M (24*a)))
    (hhead : inputAt M (nv M (mq m)) (nv M (width (mq m))) (M.mul (nv M 24) x)
      (suc M (M.mul (nv M 24) r)) W (elapsed M j 0) (elapsed M j 0)) :
    ∀ k≤24,
      stateAt M (nv M (mq m)) (nv M (width (mq m))) (M.mul (nv M 24) x)
        (suc M (M.mul (nv M 24) r)) W (elapsed M j k)
        (nv M (expectedState m a (readBit M F (posM M j 5)) k)) ∧
      inputAt M (nv M (mq m)) (nv M (width (mq m))) (M.mul (nv M 24) x)
        (suc M (M.mul (nv M 24) r)) W (elapsed M j k) (elapsed M j k) := by
  classical
  let BF := basic_facts M HV (strings E W F)
  intro k
  induction k with
  | zero=>
    intro _
    exact ⟨by simpa [expectedState] using hstart,hhead⟩
  | succ k ih=>
    intro hk
    have hk' : k<24 := by omega
    obtain ⟨hC,hH⟩ := ih (by omega)
    let data : Bool := readBit M F (posM M j k)
    let sensor : Bool := readBit M F (posM M j 5)
    let c := expectedState m a sensor k
    have hcr := expectedState_bound m a k hm ha sensor
    have hpos := pos_bound M HV (strings E W F) j r hjr k hk'
    have hposx := strict_le_trans BF HV (strings E W F) _ _ _ hpos (mul_mono_left BF HV (strings E W F) _ _ _ hrx)
    have htime : strict M (elapsed M j k) (suc M (M.mul (nv M 24) r)) :=
      ⟨suc_le_suc BF _ _ hpos.1,fun he=>hpos.2 (BF.B2 _ _ he)⟩
    have hheadx : strict M (elapsed M j k) (suc M (M.mul (nv M 24) x)) :=
      ⟨suc_le_suc BF _ _ hposx.1,fun he=>hposx.2 (BF.B2 _ _ he)⟩
    have hsym (v : M.Num) (hs : symbolM M (M.mul (nv M 24) x) F (elapsed M j k) v) :
      v=nv M (if data then 2 else 1) := by
      rcases symbol_data M BF _ _ F _ hposx hs with ⟨hn,h⟩|⟨hy,h⟩
      · have hd : data=false := by simp [data,readBit,hn]
        rw [hd,h]
        exact (nv_one BF HV (strings E W F)).symm
      · have hd : data=true := by simp [data,readBit,hy]
        rw [hd,h]
        rfl
    obtain ⟨hs,hh⟩ := live_step_fixed M HV m hm _ _ _ _ E W F hE hW V htime c hcr
      hC hH hheadx (if data then 2 else 1) (by cases data <;> decide) hsym
    have hS : k=5→data=sensor := by intro h; subst k; rfl
    have he := expectedState_step m a k hm ha hk' sensor data hS
    rw [he,← elapsed_next M HV (strings E W F)] at hs
    rw [← elapsed_next M HV (strings E W F)] at hh
    exact ⟨hs,hh⟩

theorem elapsed_zero (M : Model) (HV : Satisfies M V0.Axiom) (s : SEnv M) :
    elapsed M M.zero 0=suc M M.zero := by
  let F := basic_facts M HV s
  unfold elapsed posM
  rw [F.B5]
  change suc M (M.add M.zero M.zero)=suc M M.zero
  rw [F.B3]

theorem elapsed_block_end (M : Model) (HV : Satisfies M V0.Axiom) (s : SEnv M) (j : M.Num) :
    elapsed M j 24=elapsed M (suc M j) 0 := by
  let F := basic_facts M HV s
  unfold elapsed posM
  rw [F.B6]
  change suc M (M.add (M.mul (nv M 24) j) (nv M 24)) = suc M (M.add (M.add (M.mul (nv M 24) j) (nv M 24)) M.zero)
  rw [F.B3]

theorem generic_initial_checkpoint (M : Model) (HV : Satisfies M V0.Axiom)
    (m : Nat) (hm : 0<m) (r x : M.Num) (E W F : M.Str)
    (hE : FixedBits M E (markedCode m)) (hW : RankBits M W (mq m))
    (V : RowsView M (nv M (mq m)) (nv M (width (mq m))) (M.mul (nv M 24) x)
      (suc M (M.mul (nv M 24) r)) E W F) :
    stateAt M (nv M (mq m)) (nv M (width (mq m))) (M.mul (nv M 24) x)
      (suc M (M.mul (nv M 24) r)) W (elapsed M M.zero 0) M.zero ∧
    inputAt M (nv M (mq m)) (nv M (width (mq m))) (M.mul (nv M 24) x)
      (suc M (M.mul (nv M 24) r)) W (elapsed M M.zero 0) (elapsed M M.zero 0) := by
  let BF := basic_facts M HV (strings E W F)
  have ht : strict M M.zero (suc M (M.mul (nv M 24) r)) :=
    ⟨BF.B9 _,(BF.B1 _).symm⟩
  have hh : strict M M.zero (suc M (M.mul (nv M 24) x)) :=
    ⟨BF.B9 _,(BF.B1 _).symm⟩
  obtain ⟨hs,hh'⟩ := live_step_fixed M HV m hm _ _ M.zero M.zero E W F hE hW V ht 0
    (by unfold mq; omega) V.initState V.initHead hh 0 (by decide)
    (fun a H=>symbol_left M BF _ F a H)
  rw [elapsed_zero M HV (strings E W F)]
  exact ⟨hs,hh'⟩

theorem generic_successor_checkpoint (M : Model) (HV : Satisfies M V0.Axiom)
    (m : Nat) (hm : 0<m) (r x j : M.Num) (hjr : strict M j r) (hrx : M.le r x)
    (E W F : M.Str) (hE : FixedBits M E (markedCode m)) (hW : RankBits M W (mq m))
    (V : RowsView M (nv M (mq m)) (nv M (width (mq m))) (M.mul (nv M 24) x)
      (suc M (M.mul (nv M 24) r)) E W F)
    (a : Nat) (ha : a<m)
    (hstart : stateAt M (nv M (mq m)) (nv M (width (mq m))) (M.mul (nv M 24) x)
      (suc M (M.mul (nv M 24) r)) W (elapsed M j 0) (nv M (24*a)))
    (hhead : inputAt M (nv M (mq m)) (nv M (width (mq m))) (M.mul (nv M 24) x)
      (suc M (M.mul (nv M 24) r)) W (elapsed M j 0) (elapsed M j 0)) :
    stateAt M (nv M (mq m)) (nv M (width (mq m))) (M.mul (nv M 24) x)
      (suc M (M.mul (nv M 24) r)) W (elapsed M (suc M j) 0)
      (nv M (24*((a+(if readBit M F (posM M j 5)  then 1 else 0))%m))) ∧
    inputAt M (nv M (mq m)) (nv M (width (mq m))) (M.mul (nv M 24) x)
      (suc M (M.mul (nv M 24) r)) W (elapsed M (suc M j) 0) (elapsed M (suc M j) 0) := by
  have H := generic_block_checkpoint M HV m hm r x j hjr hrx E W F hE hW V a ha hstart hhead 24 (by decide)
  rw [elapsed_block_end M HV (strings E W F)] at H
  simpa [expectedState] using H

/-- Actual original generic validity provides the rank and live row projections
    used above in arbitrary bare V0 models. -/
theorem generic_valid_scan_frame (M : Model) (HV : Satisfies M V0.Axiom)
    (m : Nat) (n T : M.Num) (E W F : M.Str)
    (H : Eval M (env (nv M (mq m)) (nv M (width (mq m))) n T) (strings E W F)
      (PaperI.RankFormula.validNativeTraceFormula .search)) :
    RankBits M W (mq m) ∧ RowsView M (nv M (mq m)) (nv M (width (mq m))) n T E W F := by
  have HS := H.1.1
  have Hrank := (PaperI.RankFormula.renameSformula_eval M (fun _=>1) PaperI.RankFormula.rankFormula _ _).mp HS
  have HR : Eval M (pairEnv (nv M (mq m)) (nv M (width (mq m)))) (fun _=>W)
      PaperI.RankFormula.rankFormula := by
    apply (formula_local PaperI.RankFormula.rankFormula PaperI.RankFormula.rankFormula_scoped
      (n:=env (nv M (mq m)) (nv M (width (mq m))) n T)
      (s:=strings E W F ∘ fun _=>1) (n':=pairEnv (nv M (mq m)) (nv M (width (mq m)))) (s':=fun _=>W)
      ?_ ?_).mp Hrank
    · intro i hi
      have h:i=0 ∨ i=1 := by omega
      rcases h with rfl|rfl <;> rfl
    · intro i hi; rfl
  exact ⟨rank_model_bits M HV _ W HR,dynamic_rows_view M HV _ _ _ _ E W F H.2⟩

end ATGPaperIIIGenericScanBlock
#print axioms ATGPaperIIIGenericScanBlock.pos_bound
#print axioms ATGPaperIIIGenericScanBlock.elapsed_next
#print axioms ATGPaperIIIGenericScanBlock.expectedState_bound
#print axioms ATGPaperIIIGenericScanBlock.expectedState_step
#print axioms ATGPaperIIIGenericScanBlock.generic_block_checkpoint
#print axioms ATGPaperIIIGenericScanBlock.elapsed_zero
#print axioms ATGPaperIIIGenericScanBlock.elapsed_block_end
#print axioms ATGPaperIIIGenericScanBlock.generic_initial_checkpoint
#print axioms ATGPaperIIIGenericScanBlock.generic_successor_checkpoint
#print axioms ATGPaperIIIGenericScanBlock.generic_valid_scan_frame
