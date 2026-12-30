import TMLocal2445
import ValuationBridge
import PhysicalVerifier2455

namespace ATG.PhysicalRun2455
open ATG.PaperII.TMLocal2445 ATG.PaperII.LocalTableau2445
open ATG.C2438 G2444 PNP.TM PNP.Strings PNP.Complexity
noncomputable section
set_option maxHeartbeats 1500000

/-- Use the actual finite physical transition rule. Only the initial
row is a parameter, provided by the separate formed source selector. -/
def program {k d B : Nat} (tm : TM k) (hB : 0<B)
    (ip : Fin (fieldCount k B) → Fin (d+1))
    (ib : Fin (fieldCount k B) → Bool → Bool) :
    LocalProgram d (fieldCount k B) (portCount k) where
  initPort := ip
  initBit := ib
  ports := localPort hB
  localBit := localBit tm
  accept := ⟨k,by unfold fieldCount;omega⟩

/-- Exact actual machine row at every time, including saturated halt
rows and blank padding outside the physical stack extent. -/
theorem run_physical {k d B : Nat} (tm : TM k) (hB : 0<B)
    (ip : Fin (fieldCount k B) → Fin (d+1))
    (ib : Fin (fieldCount k B) → Bool → Bool)
    (input : Fin (d+1)→Bool) (raw : BitString) (T : Nat)
    (hcap : raw.length+T≤B)
    (hinit : ∀ j,ib j (input (ip j))=realRow (initConfig tm raw) j) :
    ∀ t≤T,run (program tm hB ip ib) input t =
      realRow (steps tm (initConfig tm raw) t) := by
  intro t
  induction t with
  | zero =>
    intro _
    funext j
    exact hinit j
  | succ t ih =>
    intro ht
    funext j
    change localBit tm j (fun i=>run (program tm hB ip ib) input t (localPort hB j i)) = _
    rw [ih (by omega)]
    have hs:=steps_tape_lengths tm (initConfig tm raw) t
    have hl:(initConfig tm raw).tape.left.length≤raw.length:=by
      cases raw <;>simp [initConfig,initTape]
    have hr:(initConfig tm raw).tape.right.length≤raw.length:=by
      cases raw <;>simp [initConfig,initTape]
    rw [steps_succ]
    exact localStep_exact hB tm _ j (by omega) (by omega)

theorem accept_bit {k d B : Nat} (tm : TM k) (hB : 0<B)
    (ip : Fin (fieldCount k B) → Fin (d+1))
    (ib : Fin (fieldCount k B) → Bool → Bool)
    (input : Fin (d+1)→Bool) (raw : BitString) (T : Nat)
    (hcap : raw.length+T≤B)
    (hinit : ∀ j,ib j (input (ip j))=realRow (initConfig tm raw) j) :
    run (program tm hB ip ib) input T (program tm hB ip ib).accept=true ↔
      (steps tm (initConfig tm raw) T).state = .halted .accept := by
  classical
  rw [run_physical tm hB ip ib input raw T hcap hinit T le_rfl]
  unfold program realRow
  rw [decide_eq_true_eq]
  unfold rowTruth
  have h : k < k+2 := by omega
  simp only [h,if_true]
  exact stateNum_accept _

#print axioms run_physical
#print axioms accept_bit
end
end ATG.PhysicalRun2455
