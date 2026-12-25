import PaperIVNativeTableauCount1088
import PaperIVVerifierInitCircuit1088
namespace ATG.PaperIVNativeLayerCount1088
open ATG.PaperIVNativeCounting1088 ATG.PaperIVNativeTableauCount1088 ATG.PaperIVVerifier1088

def LayerAccepting (V : ClockVerifier) (x : List Bool) :=
  {w : Fin (width V x) → Bool //
    verifierCircuit V.tm x (clockBudget V x) w=true}

theorem nativeCount_layers (V : ClockVerifier) (x : List Bool) :
    nativeCount V x=Nat.card (LayerAccepting V x) := by
  rw [count_acceptedBits]
  apply Nat.card_congr
  exact Equiv.subtypeEquivRight (fun w =>
    (clockAccept_iff V x (List.ofFn w)).trans
      (verifier_circuit_exact V.tm x (clockBudget V x) w).symm)

#print axioms nativeCount_layers
end ATG.PaperIVNativeLayerCount1088
