import PNP.TM.ReplayClock

/-! Spend a physical replay-clock unit from the visited certificate cursor.
The saved return address is used, cleared, and reinstalled on the exact
updated clock/gap layout. The exterior master/state and data are preserved. -/
namespace PNP.TM.CertificateClock
open PNP.Strings SegmentScan

def cursor (spare index clock bound gap used : Nat) (bits master cert : BitString) (word state data : List Symbol) : Tape :=
  MasterRoute.masterTape spare index clock bound gap used bits cert word (CertificateRoute.sourceFrame master state) data

def debit : TM 54 := seq MasterRoute.returnMachine ReplayClock.machine
def machine : TM 75 := seq debit MasterRoute.visit

def distance (spare index clock bound gap used : Nat) (bits cert : BitString) (word : List Symbol) : Nat :=
  (MasterRoute.path spare index clock bits).length + gap + bound + word.length + cert.length + used

theorem run (spare index clock bound gap used : Nat) (bits master cert : BitString) (word state data : List Symbol)
    (hb : 5 ≤ bound) (hw : FrameRoutes.Safe word) :
    ∃ k, k ≤ 2 * distance spare index (clock + 1) bound gap used bits cert word +
      2 * spare + 2 * index + 4 * clock + 8 * bits.length + 59 ∧
      steps machine ⟨.running machine.start, cursor spare index (clock + 1) bound gap used bits master cert word state data⟩ k =
        ⟨.halted .accept, cursor spare index clock bound (gap + 1) used bits master cert word state data⟩ := by
  obtain ⟨a, ha, ht⟩ := MasterRoute.return_run spare index (clock + 1) bound gap used bits cert word
    (CertificateRoute.sourceFrame master state) data hb hw
  obtain ⟨b, hbc, hu⟩ := ReplayClock.route_run spare index clock bound gap used bits master cert word state data
  obtain ⟨c, hc, hv⟩ := seq_bounded_runs MasterRoute.returnMachine ReplayClock.machine _ _ _ a b .accept ht hu
  obtain ⟨d, hd, hx⟩ := MasterRoute.visit_run spare index clock bound (gap + 1) used bits cert word
    (CertificateRoute.sourceFrame master state) data hb hw
  obtain ⟨k, hk, hy⟩ := seq_bounded_runs debit MasterRoute.visit _ _ _ c d .accept hv hx
  exact ⟨k, by unfold distance; have he := ReplayClock.route_cost_preserved spare index clock gap bits; omega, hy⟩

theorem empty (spare index bound gap used : Nat) (bits master cert : BitString) (word state data : List Symbol)
    (hb : 5 ≤ bound) (hw : FrameRoutes.Safe word) :
    ∃ k tape, k ≤ distance spare index 0 bound gap used bits cert word + spare + index + 23 ∧
      steps machine ⟨.running machine.start, cursor spare index 0 bound gap used bits master cert word state data⟩ k = ⟨.halted .reject, tape⟩ := by
  obtain ⟨a, ha, ht⟩ := MasterRoute.return_run spare index 0 bound gap used bits cert word
    (CertificateRoute.sourceFrame master state) data hb hw
  obtain ⟨b, tape, hbc, hu⟩ := ReplayClock.route_empty spare index bound gap used bits master cert word state data
  obtain ⟨c, hc, hv⟩ := seq_bounded_runs MasterRoute.returnMachine ReplayClock.machine _ _ _ a b .reject ht hu
  obtain ⟨k, hk, hx⟩ := seq_bounded_reject debit MasterRoute.visit _ _ c hv
  exact ⟨k, tape, by unfold distance; omega, hx⟩

end PNP.TM.CertificateClock
