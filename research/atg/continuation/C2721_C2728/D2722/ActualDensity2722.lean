import CircuitCounting2626
import NaturalBarrier2722
namespace D2722
open ATG.BinaryPVCut ATG.BinaryPVFormation D2626
open Finset Classical
noncomputable section

-- The domain is the entire paid description range, including malformed
-- codes.  Outputs are the exact historical formed Code4 evaluator.
def actualMap (t n g : Nat) : Fin (codeCap n g) → Fin (2^t.size) :=
  fun c => ⟨evalCode prefixCode ![t,n,g,c], (literal_prefix t n g c).1⟩

theorem actual_image_bound (t n g : Nat) :
    (image (actualMap t n g)).card ≤ 2^(codeBits n g) := by
  simpa [codeCap] using image_bound (actualMap t n g)

theorem actual_omitted_count (t n g : Nat) :
    2^t.size - 2^(codeBits n g) ≤ ((image (actualMap t n g))ᶜ).card := by
  simpa [codeCap] using omitted_count (actualMap t n g)

theorem actual_verified_inverse_bound (t n g : Nat)
    (inv : Fin (2^t.size) → Option (Fin (codeCap n g))) :
    ((univ : Finset (Fin (2^t.size))).filter
      (fun y => (inv y).map (actualMap t n g) = some y)).card ≤ 2^(codeBits n g) := by
  simpa [codeCap] using verified_inversion_bound (actualMap t n g) inv

theorem actual_sample_no_cert (t n g : Nat) {Seed W : Type}
    (sampler : Seed → Fin (codeCap n g)) (accept : Fin (2^t.size) → W → Prop)
    (sound : ∀ y w, accept y w → y ∉ image (actualMap t n g))
    (seed : Seed) :
    ¬ ∃ w, accept (actualMap t n g (sampler seed)) w :=
  no_sound_certificate_on_samples (actualMap t n g) sampler accept sound seed

#print axioms actual_image_bound
#print axioms actual_omitted_count
#print axioms actual_verified_inverse_bound
#print axioms actual_sample_no_cert
end
end D2722
