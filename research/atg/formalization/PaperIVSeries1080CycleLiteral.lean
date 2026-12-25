import PaperIVSeries1080Code
namespace ATG.PaperIVSeries1080.Candidate
open ATG.PaperIVSeries1077 ATG.PaperIVSeries1078 ATG.PaperIVSeries1079
open PaperI.NativeFormula ATG.TwoSorted

/-- Any actual supplied unary old-language candidate trace of the
literal dense cycle agrees with the executable target throughout
the independently verified horizon. No assumption that a checked
trace exists is used in this implication. -/
theorem literal_cycle_trace_horizon (j c n b : Nat) (hj : c≤j)
    (hn : n≤2^(ultraDen j^c)) (W : List Bool)
    (h : Eval listModel (numEnv (ultraDen j) n b)
      (strEnv (cycleCode (ultraNum j) (ultraDen j)) W) traceF) :
    b=checkerBit n := by
  have hc := (trace_exact _ _ _ _ _).mp h
  have hb := hc.2.2.2.1
  have he := literal_candidate_sound _ _ _ _ _ h
  obtain ⟨hu,hM,hv⟩ := cycleCode_decode (ultraNum j) (ultraDen j)
    (ultra_den_pos j) (num_lt_den j).le
  rw [hu,hM,hv,rational_cycle_exact _ _ _ (ultra_den_pos j),
    ←checker_binary_horizon j c hj n hn] at he
  have hb' : checkerBit n≤1 := by
    rw [(checker_correct n).2]
    exact mechanical_bit ultraSchedule.slope ultraSchedule.slope_pos.le
      (ultraSchedule.slope_lt_one rfl rfl).le n
  have h0 : b=0∨b=1 := by omega
  have h1 : checkerBit n=0∨checkerBit n=1 := by omega
  rcases h0 with h0|h0 <;> rcases h1 with h1|h1 <;>
    rw [h0,h1] at he ⊢ <;> simp at he ⊢
end ATG.PaperIVSeries1080.Candidate
