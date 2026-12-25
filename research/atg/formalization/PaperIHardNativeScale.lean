import PaperIHardNativeShort
import PaperIHardNativeExtraction

/-! Actual manuscript scale: N=2^t, q=N^2, h=k=floor(t/2).
All trie, answer and product-layer states fit in disjoint live ranges;
padding rows remain legal. This is independent of any PMM lower bound. -/
namespace PaperI.HardNative
open PaperI.Native
open ATG.PaperII.RawParser
set_option maxHeartbeats 1000000
noncomputable section

def widthN (t : Nat) := 2^t
def heightK (t : Nat) := t/2

def hardLayout (t : Nat) (next : Nat→Nat→Nat) : Layout :=
  ⟨widthN t*widthN t,heightK t,widthN t,heightK t,next,hardwiredAnswer (heightK t)⟩

theorem exp_room (t : Nat) (ht : 3≤t) : t+3≤2^t := by
  obtain ⟨s,rfl⟩:=Nat.exists_eq_add_of_le ht
  clear ht
  induction s with
  | zero=>decide
  | succ s ih=>
    rw [show 3+(s+1)=3+s+1 by omega,pow_succ]
    omega

theorem hardLayout_fits (t : Nat) (ht : 3≤t) (P : Nat→Nat→Nat)
    (hP : ∀ i<heightK t,∀ v<widthN t,P i v<widthN t) :
    Fits (hardLayout t P) := by
  let L:=hardLayout t P
  refine ⟨by exact Nat.pow_pos (by decide),?_,hP,hardwired_len _⟩
  have hTrie : trieEnd L≤widthN t := by
    change 2^(t/2+1)≤2^t
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hN : 2*(heightK t)+3≤widthN t := by
    unfold heightK widthN
    have h:=exp_room t ht
    omega
  have hpath : pathBase L≤widthN t*(heightK t+2) := by
    change trieEnd L+trieEnd L*(heightK t+1)≤widthN t*(heightK t+2)
    calc
      _=trieEnd L*(heightK t+2) := by ring
      _≤_ := Nat.mul_le_mul_right _ hTrie
  change pathBase L+(heightK t+1)*widthN t≤widthN t*widthN t
  calc
    _≤widthN t*(heightK t+2)+(heightK t+1)*widthN t := Nat.add_le_add_right hpath _
    _=widthN t*(2*(heightK t)+3) := by ring
    _≤_ := Nat.mul_le_mul_left _ hN

theorem actual_hard_code_valid (t : Nat) (ht : 3≤t) (P : Nat→Nat→Nat)
    (hP : ∀ i<heightK t,∀ v<widthN t,P i v<widthN t) :
    parseMarked .search (marked (hardLayout t P))=some (code (hardLayout t P)) :=
  marked_valid _ (hardLayout_fits t ht P hP)

theorem actual_hard_code_short (t : Nat) (ht : 3≤t) (P : Nat→Nat→Nat)
    (hP : ∀ i<heightK t,∀ v<widthN t,P i v<widthN t) (F a : Bits) (T d : Nat)
    (hn : F.length≤heightK t) (ha : verify (mark F) (mark a)=true) (hd : 2≤d) :
    let L:=hardLayout t P
    let c:=runAt L F T ((F.length+2)^d)
    c.state=L.q ∧ verify (mark F) (mark c.output)=true :=
  actual_short_success_all_clocks _ (hardLayout_fits t ht P hP) rfl F a T d hn ha hd

theorem actual_hard_code_long_extract (t : Nat) (ht : 3≤t) (P : Nat→Nat→Nat)
    (hP : ∀ i<heightK t,∀ v<widthN t,P i v<widthN t) (F W : Bits) (d j v : Nat)
    (hn : heightK t<F.length) (hd : 2≤d) (hj : j≤heightK t) (hv : v<widthN t)
    (hc : checkPackedTrace .search (marked (hardLayout t P)) (mark F) ((F.length+2)^d) W=true) :
    let L:=hardLayout t P
    pathRead L F W ((F.length+2)^d) j v=true↔v=pathVertex L j :=
  supplied_clock_path _ (hardLayout_fits t ht P hP) F W d j v hc hn hd (by
    change heightK t≤heightK t+1;omega) hj hv

#print axioms exp_room
#print axioms hardLayout_fits
#print axioms actual_hard_code_valid
#print axioms actual_hard_code_short
#print axioms actual_hard_code_long_extract
end
end PaperI.HardNative
