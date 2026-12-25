import PaperIVNativeCounting1088
import PaperIVCoordinateOracle1087
import PNP.TM.CleanTransducer
namespace ATG.PaperIVCountingReduction1088
open PNP.TM PNP.Complexity PNP.Strings
open ATG.PaperIVNativeCounting1088 ATG.PaperIVCoordinate1087
open ATG.PaperIVFixedWitness1088 ATG.PaperIVPrimeSupply1079

/-- Actual clean polynomial-time transducer (not closure under
precomposition, nor mere polynomial output length). -/
def Parsimonious (f g : List Bool → Nat) : Prop :=
  ∃ r : List Bool → List Bool, CleanPolyTimeFunction r ∧
    ∀ x, f x=g (r x)

def ManyOne (L K : List Bool → Prop) : Prop :=
  ∃ r : List Bool → List Bool, CleanPolyTimeFunction r ∧
    ∀ x, L x ↔ K (r x)

/-- These are precisely the parsimonious and fixed-modulo reduction
quantifiers whose computational witnesses must be supplied. -/
def HashHard (g : List Bool → Nat) : Prop :=
  ∀ f, InHashP f → Parsimonious f g
def ModHard (p : Nat) (K : List Bool → Prop) : Prop :=
  ∀ L, InModP p L → ManyOne L K

theorem parsimonious_trans {f g h : List Bool → Nat}
    (hfg : Parsimonious f g) (hgh : Parsimonious g h) :
    Parsimonious f h := by
  obtain ⟨r,hr,hfr⟩ := hfg
  obtain ⟨s,hs,hgs⟩ := hgh
  exact ⟨s ∘ r,hr.comp hs,fun x => (hfr x).trans (hgs (r x))⟩

theorem parsimonious_mod (f g : List Bool → Nat) (p : Nat)
    (h : Parsimonious f g) :
    ManyOne (fun x => f x%p≠0) (fun x => g x%p≠0) := by
  obtain ⟨r,hr,hfr⟩ := h
  exact ⟨r,hr,fun x => by change f x%p≠0 ↔ g (r x)%p≠0; rw [hfr]⟩

theorem hashHard_modHard (g : List Bool → Nat) (p : Nat)
    (h : HashHard g) : ModHard p (fun x => g x%p≠0) := by
  intro L hL
  obtain ⟨V,hV⟩ := hL
  obtain ⟨r,hr,hred⟩ := h (nativeCount V) ⟨V,fun _ => rfl⟩
  exact ⟨r,hr,fun x => (hV x).trans (by rw [hred])⟩

/-- Exact conditional interface: the existing counting reduction has
its semantic correctness verified. Supplying its native clean
transducer proof makes the composition a genuine polynomial reduction. -/
theorem coord_parsimonious_of_native_reduction (d : Nat) (hd : 2≤d)
    (h : CleanPolyTimeFunction reduction) :
    Parsimonious sourceCount (acceptedCount d) :=
  ⟨reduction,h,fun x => (reduction_count_all x d hd).symm⟩

theorem coordinate_hashHard_of_native_bridges (d : Nat) (hd : 2≤d)
    (hS : HashHard sourceCount) (hR : CleanPolyTimeFunction reduction) :
    HashHard (acceptedCount d) :=
  fun f hf => parsimonious_trans (hS f hf) (coord_parsimonious_of_native_reduction d hd hR)

theorem coordinate_modHard_of_native_bridges (p d : Nat) (hd : 2≤d)
    (hS : HashHard sourceCount) (hR : CleanPolyTimeFunction reduction) :
    ModHard p (fun x => modAccept p d x=true) := by
  have h := hashHard_modHard (acceptedCount d) p
    (coordinate_hashHard_of_native_bridges d hd hS hR)
  intro L hL
  obtain ⟨r,hr,hLr⟩ := h L hL
  exact ⟨r,hr,fun x => (hLr x).trans (by simp [modAccept])⟩

/-- Every native verifier's count, if it has a genuine parsimonious
CNF compilation, is recovered exactly from the finite coordinate
residue query schedule. This establishes the exact combined numerical
algorithm, not a native runtime of the query emitter or CRT routine. -/
theorem recover_nativeCount (V : ClockVerifier) (r : List Bool → List Bool)
    (hR : ∀ x, nativeCount V x=sourceCount (r x))
    (O : Nat → List Bool → Nat) (x : List Bool)
    (hO : ∀ p ys,(p,ys)∈requestList (r x) → O p ys=acceptedCount 2 ys%p) :
    oracleRecover O (r x)=nativeCount V x := by
  rw [oracleRecover_correct O (r x) hO,← hR]

/-- If compiler output is bounded by a polynomial in the original
input length, the number of actual field queries is bounded by an
explicit composed polynomial. All queried prime values share it. -/
theorem recover_query_bounds (r : List Bool → List Bool) (B : Nat → Nat)
    (h : ∀ x, (r x).length≤B x.length) (x : List Bool) :
    (requestList (r x)).length ≤ 64*(B x.length+2)^2+1 ∧
    ∀ p ys,(p,ys)∈requestList (r x) →
      p≤64*(B x.length+2)^2 ∧
      ys.length≤8*(B x.length)^2+16*B x.length+6 := by
  have hx := h x
  have hpow := Nat.pow_le_pow_left (show (r x).length+2≤B x.length+2 by omega) 2
  have hpow' := Nat.pow_le_pow_left (h x) 2
  have hl := requestList_count (r x)
  unfold primeBound at hl
  refine ⟨by omega,?_⟩
  intro p ys hreq
  obtain ⟨_,_,hp,hy⟩ := requestList_prime_bound (r x) p ys hreq
  unfold primeBound at hp
  have hred := reduction_bound_all (r x)
  rw [hy]
  exact ⟨by omega,by omega⟩

#print axioms parsimonious_trans
#print axioms parsimonious_mod
#print axioms hashHard_modHard
#print axioms coord_parsimonious_of_native_reduction
#print axioms coordinate_hashHard_of_native_bridges
#print axioms coordinate_modHard_of_native_bridges
#print axioms recover_nativeCount
#print axioms recover_query_bounds
end ATG.PaperIVCountingReduction1088
