import PaperIMFVGuardedRead

/-! An existing genuine one-hot prefix suffices to test every residue
copy at an interval using only its two supplied endpoint rows. No new
counting is performed by the test. -/
namespace PaperI.MFV
open PaperI.Native PaperI.NativeFormula ATGPaperIIIModSyntax
noncomputable section
set_option maxHeartbeats 1800000

def cumulative (X : Bits) : Nat→Nat
  | 0=>0
  | i+1=>cumulative X i+ATGPaperIIITrace.bitNat (X.getD i false)

theorem intervalSum_endpoints (X : Bits) (j h l : Nat) :
    cumulative X (min j l)+intervalSum X j h l=cumulative X (min j (l+2^h)) := by
  induction h generalizing l with
  | zero=>
    unfold intervalSum prefixBit
    by_cases hj:l<j
    · rw [min_eq_right hj.le,min_eq_right (by simp;omega)]
      cases hb:X.getD l false <;> simp [cumulative,hj,ATGPaperIIITrace.bitNat,List.getD_eq_getElem?_getD] at hb ⊢ <;> simp [hb]
    · rw [min_eq_left (by omega),min_eq_left (by simp;omega)]
      simp [hj]
  | succ h ih=>
    have h1:=ih l
    have h2:=ih (l+2^h)
    simp only [intervalSum,pow_succ]
    have he:l+2^h*2=l+2^h+2^h := by ring
    rw [he]
    omega

theorem prefix_bits_cumulative (q t : Nat) (X Z : Bits) (hm:ModLocal q t X Z)
    (j k : Nat) (hj:j≤t) (hk:k<q) :
    bitAt Z (j*q+k)↔cumulative X j%q=k := by
  have hq:0<q := by omega
  induction j generalizing k with
  | zero=>
    obtain ⟨a,ha,hrow⟩:=hm.2.2.2.1 0 (Nat.zero_le _)
    have h0:a=0 := (hrow 0 hq).mp (by simpa using hm.2.2.1)
    rw [hrow k hk,h0];simp [cumulative]
  | succ j ih=>
    obtain ⟨a,ha,hA⟩:=hm.2.2.2.1 j (by omega)
    obtain ⟨b,hb,hB⟩:=hm.2.2.2.1 (j+1) hj
    have ha':cumulative X j%q=a := (ih a (by omega) ha).mp ((hA a ha).mpr rfl)
    have hstep:=hm.2.2.2.2 j (by omega) a ha b hb ((hA a ha).mpr rfl) ((hB b hb).mpr rfl)
    rw [hB k hk,hstep,cumulative]
    rw [Nat.add_mod a, Nat.add_mod (cumulative X j), ha', Nat.mod_eq_of_lt ha]

/-- Two row lookup, with the target residue verified by ordinary
small modular arithmetic. -/
def intervalLookup (q : Nat) (Z : Bits) (j h l k : Nat) : Bool :=
  (List.range q).any fun a=>(List.range q).any fun b=>
    Z.getD (min j l*q+a) false && Z.getD (min j (l+2^h)*q+b) false &&
      decide ((b+q-a)%q=k)

theorem intervalLookup_exact (q : Nat) (hq:q=2∨q=3) (t : Nat) (X Z : Bits)
    (hm:ModLocal q t X Z) (j h l k : Nat) (hj:j≤t) (hk:k<q) :
    intervalLookup q Z j h l k=true ↔ intervalSum X j h l%q=k := by
  have hq0:0<q := by omega
  let L:=cumulative X (min j l)%q
  let R:=cumulative X (min j (l+2^h))%q
  have hL:L<q := Nat.mod_lt _ hq0
  have hR:R<q := Nat.mod_lt _ hq0
  have he:=congrArg (fun n=>n%q) (intervalSum_endpoints X j h l)
  change (cumulative X (min j l)+intervalSum X j h l)%q=cumulative X (min j (l+2^h))%q at he
  rw [Nat.add_mod] at he
  change (L+intervalSum X j h l%q)%q=R at he
  have hS:=Nat.mod_lt (intervalSum X j h l) hq0
  have harith:(R+q-L)%q=intervalSum X j h l%q := by
    rcases hq with rfl|rfl <;> omega
  simp only [intervalLookup,List.any_eq_true,List.mem_range,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨a,ha,b,hb,⟨hA,hB⟩,hK⟩
    have hA':L=a := (prefix_bits_cumulative q t X Z hm _ _ (by omega) ha).mp hA
    have hB':R=b := (prefix_bits_cumulative q t X Z hm _ _ (by omega) hb).mp hB
    rw [←hA',←hB',harith] at hK
    exact hK
  · intro h
    exact ⟨L,hL,R,hR,⟨(prefix_bits_cumulative q t X Z hm _ _ (by omega) hL).mpr rfl,
      (prefix_bits_cumulative q t X Z hm _ _ (by omega) hR).mpr rfl⟩,harith.trans h⟩

#print axioms intervalSum_endpoints
#print axioms prefix_bits_cumulative
#print axioms intervalLookup_exact
end
end PaperI.MFV
