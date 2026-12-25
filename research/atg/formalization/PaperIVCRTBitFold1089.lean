import PaperIVCRTBitMultiply1089
namespace ATG.PaperIVCRTBitFold1089
open ATG.BinaryPVCut ATG.PaperIVCoordinate1088 ATG.PaperIVCRTMerge1089 ATG.PaperIVCRTSearch1089
open ATG.PaperIVCRTBitMultiply1089 ATG.PaperIVPrimeSupply1079

structure CRTState where
  modulus : List Bool
  answer : List Bool
  ticks : Nat

/-- Explicit unary prime/residue fields, large registers always bit
words. An invalid merge returns zero; correctness is asserted for the
literal list of distinct primes and valid residue responses. -/
def reconstruct (k : Nat) : List (List Unit × List Unit) → CRTState
  | [] => ⟨oneReg k,zeroReg k,2*k+2⟩
  | (p,t)::ps =>
    let previous := reconstruct k ps
    let z := merge p t previous.answer previous.modulus
    let w := mulSmall previous.modulus p (zeroReg k)
    ⟨w.bits,z.value.getD (zeroReg k), previous.ticks+z.ticks+w.ticks+2*k+2⟩

def residueInput (l : List Nat) (r : Nat → Nat) : List (List Unit × List Unit) :=
  l.map (fun p => (List.replicate p (),List.replicate (r p) ()))

def stageBudget (B k : Nat) : Nat :=
  B*((12*B+5)*k+1+2*(B+B+1)+2*(k+1)+1)+(2*(k+1)+1)*B+1+2*k+2

theorem reconstruct_exact (k B : Nat) (l : List Nat) (r : Nat → Nat)
    (hk : 0<k) (hn : l.Nodup) (hp : ∀ p∈l,p.Prime ∧ p≤B ∧ r p<p)
    (hsize : l.prod<2^k) :
    let s := reconstruct k (residueInput l r)
    s.modulus.length=k ∧ s.answer.length=k ∧
      decodeBits s.modulus=l.prod ∧ decodeBits s.answer=crtList l r ∧
      s.ticks≤l.length*stageBudget B k+2*k+2 := by
  induction l with
  | nil =>
    simp [reconstruct,residueInput,oneReg_length,zeroReg_length,oneReg_decode k hk,zeroReg_decode,crtList]
  | cons p ps ih =>
    obtain ⟨hpr,hpB,htr⟩ := hp p (by simp)
    have hrest : ∀ q∈ps,q.Prime ∧ q≤B ∧ r q<q := fun q hq => hp q (by simp [hq])
    have hps : ∀ q∈ps,q.Prime := fun q hq => (hrest q hq).1
    have Mpos := primeList_prod_pos ps hps
    have pd : ps.prod≤p*ps.prod := by
      simpa using Nat.mul_le_mul_right ps.prod (show 1≤p from hpr.pos)
    have hb : ps.prod<2^k := pd.trans_lt hsize
    have hc : p.Coprime ps.prod :=
      Nat.coprime_list_prod_right_iff.mpr fun q hq =>
        (Nat.coprime_primes hpr (hps q hq)).mpr (fun he => (List.nodup_cons.mp hn).1 (he.symm ▸ hq))
    let s := reconstruct k (residueInput ps r)
    obtain ⟨hmw,haw,hmv,hav,htick⟩ := ih (List.nodup_cons.mp hn).2 hrest hb
    have hmw' : s.modulus.length=k := hmw
    have haw' : s.answer.length=k := haw
    have hmv' : decodeBits s.modulus=ps.prod := hmv
    have hav' : decodeBits s.answer=crtList ps r := hav
    have htick' : s.ticks≤ps.length*stageBudget B k+2*k+2 := htick
    let pp := List.replicate p ()
    let tt := List.replicate (r p) ()
    have hpp : pp.length=p := by simp [pp]
    have htt : tt.length=r p := by simp [tt]
    have hcop : pp.length.Coprime (decodeBits s.modulus) := by rw [hpp,hmv']; exact hc
    have hvsize : pp.length*decodeBits s.modulus<2^s.answer.length := by rwa [hpp,hmv',haw']
    have hlt : decodeBits s.answer<decodeBits s.modulus := by rw [hav',hmv']; exact (crtList_spec ps r (List.nodup_cons.mp hn).2 hps).1
    obtain ⟨⟨out,hout,how,hov⟩,hmerge⟩ := merge_correct pp tt s.answer s.modulus
      (by rw [hpp]; exact hpr.pos) (by rwa [hmv']) hlt
      (by rwa [hpp,htt]) hcop (haw'.trans hmw'.symm) hvsize
    obtain ⟨hprodw,hprodv,hprodt⟩ := mulSmall_zero s.modulus pp (by rwa [hmw',hpp,hmv'])
    have hcand : decodeBits out=crtList (p::ps) r := by
      rw [hov,crtList,dif_pos hc,htt,hav']
      have he : ∀ h : pp.length.Coprime (decodeBits s.modulus),
          (Nat.chineseRemainder h (r p) (crtList ps r)).val=(Nat.chineseRemainder hc (r p) (crtList ps r)).val := by
        rw [hpp,hmv']
        intro h
        rfl
      exact he hcop
    have hmerge' : (merge pp tt s.answer s.modulus).ticks≤
        B*((12*B+5)*k+1+2*(B+B+1)+2*(k+1)+1) := by
      rw [hpp,htt,haw'] at hmerge
      apply hmerge.trans
      apply Nat.mul_le_mul hpB
      have htB : r p≤B := htr.le.trans hpB
      have hmul := Nat.mul_le_mul_right k (show 12*p+5≤12*B+5 by omega)
      omega
    have hprodt' : (mulSmall s.modulus pp (zeroReg k)).ticks≤(2*(k+1)+1)*B+1 := by
      rw [hmw',hpp] at hprodt
      rw [hprodt]
      exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hpB) _
    change (mulSmall s.modulus pp (zeroReg k)).bits.length=k ∧
      ((merge pp tt s.answer s.modulus).value.getD (zeroReg k)).length=k ∧
      decodeBits (mulSmall s.modulus pp (zeroReg k)).bits=(p::ps).prod ∧
      decodeBits ((merge pp tt s.answer s.modulus).value.getD (zeroReg k))=crtList (p::ps) r ∧ _
    rw [hout]
    simp only [Option.getD_some]
    rw [hmw'] at hprodw
    have hprodv' : decodeBits (mulSmall s.modulus pp (zeroReg k)).bits=p*ps.prod := by
      rw [hmw',hpp,hmv'] at hprodv
      exact hprodv
    refine ⟨hprodw,how.trans haw',hprodv',hcand,?_⟩
    change s.ticks+(merge pp tt s.answer s.modulus).ticks+
      (mulSmall s.modulus pp (zeroReg k)).ticks+2*k+2≤_
    rw [List.length_cons,Nat.add_mul,one_mul]
    unfold stageBudget at *
    omega

#print axioms reconstruct_exact
end ATG.PaperIVCRTBitFold1089
