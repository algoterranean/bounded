import PaperINativeFormula
namespace ATG.PaperI.Clock3355
open PaperI PaperI.Native PaperI.NativeFormula

/-- Economical comparison: saturation within the bitlength of the cap.
No enormous b^d or unary d is materialized by this function. -/
def shortClip (b t d : Nat) : Nat :=
  PaperI.capped b t (min d (t.log2+1))

theorem shortClip_exact(b t d:Nat)(hb:2≤b)(ht:1≤t):
    shortClip b t d = min t (b^d):=by
  unfold shortClip
  rw [PaperI.capped_eq _ _ _ (by omega) ht]
  by_cases h:d≤t.log2+1
  · rw [Nat.min_eq_left h]
  · have h1:t<2^(t.log2+1):=((Nat.log2_eq_iff (by omega : t≠0)).mp rfl).2
    have h2:2^(t.log2+1)≤b^(t.log2+1):=Nat.pow_le_pow_left hb _
    have h3:t≤b^(t.log2+1):=by omega
    have h4:b^(t.log2+1)≤b^d:=Nat.pow_le_pow_right (by omega) (by omega)
    rw [Nat.min_eq_right (by omega : t.log2+1≤d),Nat.min_eq_left h3,
      Nat.min_eq_left (Nat.le_trans h3 h4)]

theorem shortClip_iff(b t d:Nat)(hb:2≤b)(ht:1≤t):
    shortClip b t d=t↔t≤b^d:=by
  rw [shortClip_exact _ _ _ hb ht]
  exact ⟨fun h=>h ▸ Nat.min_le_right t (b^d),Nat.min_eq_left⟩

theorem shortClip_iters(t d:Nat):min d (t.log2+1)≤t.log2+1:=Nat.min_le_right _ _

theorem actual_clock_to_shortClip(b t d:Nat)(w:Bits)(hb:2≤b)(h:checkPackedClock b t d w=true):
    shortClip b t d=t:=by
  have hl:ClockLocal b t d w:=(clockLocal_checker _ _ _ _).mpr h
  exact (shortClip_iff b t d hb hl.2.2.1).mpr (packedClock_sound (by omega) hl.2.2.1 h)

theorem actual_clock_pays(b t d:Nat)(w:Bits)(h:checkPackedClock b t d w=true):
    d<w.length∧t<w.length:=by
  have hl:ClockLocal b t d w:=(clockLocal_checker _ _ _ _).mpr h
  rw [hl.1]
  constructor
  · have h:=Nat.mul_le_mul_left (d+1) (show 1≤t+1 by omega)
    simp at h;omega
  · have h:=Nat.mul_le_mul_right (t+1) (show 1≤d+1 by omega)
    simp at h;omega

/-- Exact original one-hot rectangle, only constructed when both
numeric row count and cap are paid by a supplied physical word. -/
def paidClock(b t d:Nat)(pay:Bits):Bits :=
  if d≤pay.length∧t≤pay.length then
    packClock t d ((List.range (d+1)).map (fun i=>oneHot (t+1) (shortClip b t i)))
  else []

theorem paidClock_exact(b t d:Nat)(pay:Bits)(hb:2≤b)(ht:1≤t)
    (hp:d≤pay.length∧t≤pay.length)(hs:shortClip b t d=t):
    checkPackedClock b t d (paidClock b t d pay)=true:=by
  let vs := (List.range (d+1)).map (shortClip b t)
  let W := vs.map (oneHot (t+1))
  have hv : ∀ i, i≤d → vs.getD i 0=shortClip b t i := by
    intro i hi
    simp [vs,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range (by omega : i<d+1)]
  have hg : (clockCodec t d).good W := by
    unfold clockCodec
    rw [listCodec_good]
    constructor
    · simp [W,vs]
    · intro w hw
      obtain ⟨a,ha,he⟩ := List.mem_map.mp hw
      rw [← he];exact oneHot_length _ _
  have hd : decodeList (decodeHot (t+1)) W=some vs := by
    apply decodeList_map
    intro a ha
    obtain ⟨i,_,he⟩ := List.mem_map.mp ha
    have hh:=shortClip_exact b t i hb ht
    have hm:=Nat.min_le_left t (b^i)
    exact decodeHot_exact.mpr ⟨by omega,rfl⟩
  have hc : _root_.PaperI.ClockCert b t d (fun i=>vs.getD i 0) := by
    constructor
    · change vs.getD 0 0=1
      rw [hv _ (by omega),shortClip_exact _ _ _ hb ht]
      simp [Nat.min_eq_right ht]
    constructor
    · intro i hi
      change vs.getD (i+1) 0=min t (b*vs.getD i 0)
      rw [hv _ (by omega),hv _ (by omega),shortClip_exact _ _ _ hb ht,shortClip_exact _ _ _ hb ht]
      rw [←PaperI.capped_eq _ _ _ (by omega) ht,PaperI.capped,PaperI.capped_eq _ _ _ (by omega) ht]
    · change vs.getD d 0=t
      rw [hv _ (by omega),hs]
  have hcheck : checkClockVals b t d vs=true:=(checkClockVals_exact _ _ _ _).mpr ⟨by simp [vs],hc⟩
  have hu : unpackClock t d (packClock t d W)=some W := by
    simp [unpackClock,packClock,unmark_mark,((clockCodec t d).exact_decode _ _).mpr ⟨hg,rfl⟩]
  have he : paidClock b t d pay=packClock t d W:=by
    simp [paidClock,hp,W,vs,List.map_map,Function.comp_def]
  rw [he]
  simp [checkPackedClock,hu,hd,hcheck]

theorem paidClock_length_le(b t d:Nat)(pay:Bits)(hp:d≤pay.length∧t≤pay.length):
    (paidClock b t d pay).length≤ (pay.length+1)^2+1:=by
  unfold paidClock
  rw [if_pos hp]
  have hg:(clockCodec t d).good ((List.range (d+1)).map (fun i=>oneHot (t+1) (shortClip b t i))) := by
    unfold clockCodec
    rw [listCodec_good]
    constructor
    · simp
    · intro w hw
      obtain ⟨a,ha,he⟩:=List.mem_map.mp hw
      rw [←he];exact oneHot_length _ _
  unfold packClock
  simp only [mark,List.length_append,List.length_cons,List.length_nil,Nat.zero_add]
  rw [(clockCodec t d).encode_size _ hg]
  simp [clockCodec,listCodec_size,bitsCodec,Nat.pow_succ]
  exact Nat.mul_le_mul (by omega) (by omega)

#print axioms shortClip_exact
#print axioms shortClip_iff
#print axioms shortClip_iters
#print axioms actual_clock_to_shortClip
#print axioms actual_clock_pays
#print axioms paidClock_exact
#print axioms paidClock_length_le
end ATG.PaperI.Clock3355
