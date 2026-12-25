import PaperIVCRTBitFold1089
import PaperIVCoordinateOracle1087
namespace ATG.PaperIVCRTOracleBit1089
open ATG.PaperIVCRTBitFold1089 ATG.PaperIVCRTWidths1088 ATG.PaperIVPrimeSupply1079
open ATG.PaperIVCoordinate1087 ATG.BinaryPVCut

def crtWidth (B : Nat) := B*(B+1)+1

theorem reconstruct_odd (n : Nat) (r : Nat → Nat)
    (h : ∀ p∈oddPrimeList n,r p<p) :
    let B := primeBound n
    let s := reconstruct (crtWidth B) (residueInput (oddPrimeList n) r)
    s.modulus.length=crtWidth B ∧ s.answer.length=crtWidth B ∧
    decodeBits s.answer=crtList (oddPrimeList n) r ∧
    s.ticks≤(B+1)*stageBudget B (crtWidth B)+2*crtWidth B+2 := by
  let l := oddPrimeList n
  let B := primeBound n
  have hlen : l.length≤B+1 := by
    unfold l oddPrimeList
    exact (List.length_filter_le _ _).trans (by simp [B])
  have hp : ∀ p∈l,p.Prime ∧ p≤B ∧ r p<p := by
    intro p hp
    have hm : p < primeBound n+1 ∧ p.Prime ∧ p≠2 := by
      simpa [l,oddPrimeList] using hp
    exact ⟨hm.2.1,by dsimp [B]; omega,h p hp⟩
  have hsize : l.prod<2^(crtWidth B) :=
    CRT_product_bitbound l B hlen (fun p hp' => (hp p hp').2.1)
  obtain ⟨hmw,haw,_,hval,ht⟩ := reconstruct_exact (crtWidth B) B l r
    (by unfold crtWidth; omega) (oddPrimeList_nodup n) hp hsize
  have hmul := Nat.mul_le_mul_right (stageBudget B (crtWidth B)) hlen
  change (reconstruct (crtWidth B) (residueInput l r)).ticks≤l.length*stageBudget B (crtWidth B)+2*crtWidth B+2 at ht
  refine ⟨hmw,haw,hval,?_⟩
  change (reconstruct (crtWidth B) (residueInput l r)).ticks≤(B+1)*stageBudget B (crtWidth B)+2*crtWidth B+2
  exact ht.trans (Nat.add_le_add_right (Nat.add_le_add_right hmul _) _)

theorem reconstruct_count (n a : Nat) (ha : a≤2^n) (r : Nat → Nat)
    (hr : ∀ p∈oddPrimeList n,r p=a%p) :
    let B := primeBound n
    let s := reconstruct (crtWidth B) (residueInput (oddPrimeList n) r)
    decodeBits s.answer=a ∧
    s.ticks≤(B+1)*stageBudget B (crtWidth B)+2*crtWidth B+2 := by
  have hp : ∀ p∈oddPrimeList n,r p<p := by
    intro p hp
    have hp' : p.Prime := by simp [oddPrimeList] at hp; exact hp.2.1
    rw [hr p hp]
    exact Nat.mod_lt _ hp'.pos
  obtain ⟨_,_,hval,ht⟩ := reconstruct_odd n r hp
  exact ⟨hval.trans (crtList_recovers_count n a ha r hr),ht⟩

#print axioms reconstruct_odd
#print axioms reconstruct_count
end ATG.PaperIVCRTOracleBit1089
