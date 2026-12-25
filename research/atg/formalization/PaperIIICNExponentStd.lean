import PaperIIICNExponent
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Bitwise

namespace ATGPaperIIICNExponentStd
open ATGPaperIIICNExponent

theorem dvdN_iff {a b : Nat} (ha : 0<a) : DvdN a b ↔ a∣b := by
  constructor
  · rintro ⟨q,_,h⟩; exact ⟨q,h.symm⟩
  · rintro ⟨q,rfl⟩
    exact ⟨q,Nat.le_mul_of_pos_left q ha,rfl⟩

theorem pow2N_iff (x : Nat) : Pow2N x ↔ ∃ k,x=2^k := by
  constructor
  · induction x using Nat.strong_induction_on with
    | h x ih=>
      intro ⟨hx,H⟩
      by_cases h1 : x=1
      · exact ⟨0,h1⟩
      · have h2 := H x (Nat.le_refl _) ⟨by omega,⟨1,by omega,by simp⟩⟩
        obtain ⟨q,hq,he⟩ := h2
        have hp : 0<q := by omega
        have hpow : Pow2N q := by
          refine ⟨hp,?_⟩
          intro y hy hY
          have hd := (dvdN_iff (by omega : 0<y)).mp hY.2
          have hx' : y∣x := he ▸ dvd_mul_of_dvd_right hd 2
          exact H y (by omega) ⟨hY.1,(dvdN_iff (by omega)).mpr hx'⟩
        obtain ⟨k,hk⟩ := ih q (by omega) hpow
        exact ⟨k+1,by rw [← he,hk,Nat.pow_succ,Nat.mul_comm]⟩
  · rintro ⟨k,rfl⟩
    refine ⟨Nat.two_pow_pos _,?_⟩
    intro y _ hY
    obtain ⟨j,hj,he⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp ((dvdN_iff (by omega : 0<y)).mp hY.2)
    cases j with
    | zero=>simp at he; omega
    | succ j=>
      subst y
      exact (dvdN_iff (by decide : 0<2)).mpr ⟨2^j,by rw [Nat.pow_succ,Nat.mul_comm]⟩

theorem qr_value {x y q r : Nat} (H : QRN x y q r) : x/y=q ∧ x%y=r := by
  obtain ⟨he,hr⟩ := H
  constructor
  · rw [he,Nat.mul_add_div (by omega : 0<y),Nat.div_eq_of_lt hr,Nat.add_zero]
  · rw [he,Nat.mul_add_mod,Nat.mod_eq_of_lt hr]

theorem rem_iff {x y r : Nat} (hy : 0<y) : RemN x y r ↔ x%y=r := by
  constructor
  · rintro ⟨q,_,H⟩; exact (qr_value H).2
  · intro h; subst r
    exact ⟨x/y,Nat.div_le_self _ _,by rw [Nat.add_comm,Nat.mod_add_div],Nat.mod_lt _ hy⟩

theorem ext_iff {u z v : Nat} (hu : 0<u) : ExtN u z v ↔ (z/u)%u=v := by
  constructor
  · rintro ⟨q,_,r,_,H,hv⟩
    rw [(qr_value H).1]
    exact (rem_iff hu).mp hv
  · intro h
    refine ⟨z/u,Nat.div_le_self _ _,z%u,Nat.le_of_lt (Nat.mod_lt _ hu),?_,(rem_iff hu).mpr h⟩
    exact ⟨by rw [Nat.add_comm,Nat.mod_add_div],Nat.mod_lt _ hu⟩

theorem lenBit_power_iff (j m : Nat) : LenBitN (2^j) m ↔ m.testBit j=true := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨q,_,r,_,H,hb⟩
    rw [(qr_value H).1]
    exact (rem_iff (by decide : 0<2)).mp hb
  · intro h
    refine ⟨m/(2^j),Nat.div_le_self _ _,m%(2^j),Nat.le_of_lt (Nat.mod_lt _ (Nat.two_pow_pos _)),?_,(rem_iff (by decide)).mpr h⟩
    exact ⟨by rw [Nat.add_comm,Nat.mod_add_div],Nat.mod_lt _ (Nat.two_pow_pos _)⟩

theorem pow_mod3 (j : Nat) : 2^j%3=(if j%2=0 then 1 else 2) := by
  induction j with
  | zero=>decide
  | succ j ih=>
    rw [Nat.pow_succ,Nat.mul_mod,ih]
    by_cases h:j%2=0
    · have he : (j+1)%2≠0 := by omega
      simp [h,he]
    · have he : (j+1)%2=0 := by omega
      simp [h,he]

theorem pow4_power (j : Nat) : Pow4N (2^j) ↔ j%2=0 := by
  unfold Pow4N
  rw [rem_iff (by decide : 0<3),pow_mod3]
  have hp := (pow2N_iff (2^j)).mpr ⟨j,rfl⟩
  by_cases h:j%2=0 <;> simp [hp,h]

def scale (i : Nat) : Nat := 2^(2^i)

theorem scale_succ (i : Nat) : scale (i+1)=scale i*scale i := by
  unfold scale
  rw [Nat.pow_succ, Nat.mul_two,Nat.pow_add]

theorem scale_strict {i j : Nat} (h : i<j) : scale i<scale j :=
  Nat.pow_lt_pow_right (by decide) (Nat.pow_lt_pow_right (by decide) h)

def maskCode : Nat→Nat
  | 0=>scale 0
  | i+1=>maskCode i ||| scale (i+1)

theorem maskCode_bits (k j : Nat) : (maskCode k).testBit j=true ↔ ∃ i≤k,j=2^i := by
  induction k with
  | zero=>
    change (2^(2^0)).testBit j=true ↔ _
    rw [Nat.testBit_two_pow,decide_eq_true_eq]
    constructor
    · intro h; exact ⟨0,by omega,h.symm⟩
    · rintro ⟨i,hi,h⟩
      have he : i=0 := by omega
      subst i; exact h.symm
  | succ k ih=>
    simp only [maskCode,Nat.testBit_or,Bool.or_eq_true,ih,scale,Nat.testBit_two_pow,decide_eq_true_eq]
    constructor
    · rintro (⟨i,hi,he⟩|he)
      · exact ⟨i,by omega,he⟩
      · exact ⟨k+1,by omega,he.symm⟩
    · rintro ⟨i,hi,he⟩
      by_cases h:i=k+1
      · subst i; exact Or.inr he.symm
      · exact Or.inl ⟨i,by omega,he⟩

theorem maskCode_bound (i : Nat) : maskCode i<2*scale i := by
  induction i with
  | zero=>decide
  | succ i ih=>
    have hlt : scale i<scale (i+1) := scale_strict (by omega)
    have hleft : maskCode i<2^(2^(i+1)+1) := by
      rw [Nat.pow_succ,Nat.mul_comm]
      exact lt_trans ih (Nat.mul_lt_mul_of_pos_left hlt (by decide))
    have hright : scale (i+1)<2^(2^(i+1)+1) := by
      exact Nat.pow_lt_pow_right (by decide) (by omega)
    unfold maskCode
    have h := Nat.or_lt_two_pow hleft hright
    rwa [Nat.pow_succ,Nat.mul_comm] at h

theorem mask_sound (m : Nat) (H : MaskN m) (j : Nat)
    (hj : m.testBit j=true) : ∃ i,j=2^i := by
  induction j using Nat.strong_induction_on with
  | h j ih=>
    by_cases j0:j=0
    · subst j; exact False.elim (H.1 ((lenBit_power_iff 0 m).mpr hj))
    by_cases j1:j=1
    · exact ⟨0,j1⟩
    have hj2 : 1<j := by omega
    have ht : 2^j≤m := by
      apply Nat.le_of_not_gt
      intro hbad
      rw [Nat.testBit_lt_two_pow hbad] at hj; contradiction
    have hp := (pow2N_iff (2^j)).mpr ⟨j,rfl⟩
    have htc : 2<2^j := Nat.pow_lt_pow_right (by decide : 1<2) hj2
    obtain ⟨h4,u,hu,hs,hbit⟩ := (H.2.2 (2^j) ht ⟨hp,htc⟩).mp ((lenBit_power_iff j m).mpr hj)
    have heven := (pow4_power j).mp h4
    let l := j/2
    have hjl : j=l+l := by dsimp [l]; omega
    have hsq : (2^l)*(2^l)=2^j := by rw [← Nat.pow_add,hjl] -- may rewrite j unexpectedly
    have hu' : u=2^l := by
      have hh := (Nat.eq_sqrt).mpr hs
      rw [← hsq,Nat.sqrt_eq] at hh
      exact hh
    rw [hu'] at hbit
    have hbl := (lenBit_power_iff l m).mp hbit
    obtain ⟨i,he⟩ := ih l (by dsimp [l]; omega) hbl
    exact ⟨i+1,by rw [hjl,he,Nat.pow_succ,Nat.mul_two]⟩

theorem scale_double_le (i : Nat) : 2*scale i≤scale (i+1) := by
  rw [scale_succ]
  have h : 2≤scale i := by
    unfold scale
    exact Nat.pow_le_pow_right (by decide : 0<2) (Nat.two_pow_pos i)
  exact Nat.mul_le_mul_right _ h

theorem scale_le_code (i : Nat) : scale i≤maskCode i := by
  apply Nat.le_of_not_gt
  intro h
  have hb := (maskCode_bits i (2^i)).mpr ⟨i,Nat.le_refl _,rfl⟩
  exact Bool.false_ne_true ((Nat.testBit_lt_two_pow h).symm.trans hb)

theorem maskCode_valid (k : Nat) : MaskN (maskCode k) := by
  refine ⟨?_,?_,?_⟩
  · intro h
    obtain ⟨i,hi,he⟩ := (maskCode_bits k 0).mp ((lenBit_power_iff 0 _).mp h)
    have hh := Nat.two_pow_pos i
    omega
  · exact (lenBit_power_iff 1 _).mpr ((maskCode_bits k 1).mpr ⟨0,by omega,rfl⟩)
  · intro t ht ⟨hp,h2⟩
    obtain ⟨j,rfl⟩ := (pow2N_iff t).mp hp
    have hj : 1<j := by
      by_contra! h
      have hf := Nat.pow_le_pow_right (by decide : 0<2) h
      omega
    constructor
    · intro h
      obtain ⟨i,hi,he⟩ := (maskCode_bits k j).mp ((lenBit_power_iff j _).mp h)
      cases i with
      | zero=>simp at he; omega
      | succ i=>
        have hj' : j=2^i+2^i := by rw [he,Nat.pow_succ,Nat.mul_two]
        have hp4 := (pow4_power j).mpr (by omega)
        have hs : (scale i)*(scale i)=2^j := by unfold scale; rw [← Nat.pow_add,← hj']
        have hbound : scale i≤2^j := by
          rw [← hs]
          exact Nat.le_mul_self _
        have hsqrt : SqrtN (2^j) (scale i) := by
          have hh : scale i=Nat.sqrt (2^j) := by rw [← hs,Nat.sqrt_eq]
          exact (Nat.eq_sqrt).mp hh
        exact ⟨hp4,scale i,hbound,hsqrt,(lenBit_power_iff (2^i) _).mpr
          ((maskCode_bits k _).mpr ⟨i,by omega,rfl⟩)⟩
    · rintro ⟨hp4,u,hu,hs,hbit⟩
      have heven := (pow4_power j).mp hp4
      let l:=j/2
      have hj' : j=l+l := by dsimp [l]; omega
      have he : (2^l)*(2^l)=2^j := by rw [← Nat.pow_add,← hj']
      have hu' : u=2^l := by rw [(Nat.eq_sqrt).mpr hs,← he,Nat.sqrt_eq]
      rw [hu'] at hbit
      obtain ⟨i,hi,he'⟩ := (maskCode_bits k l).mp ((lenBit_power_iff l _).mp hbit)
      have hj'' : j=2^(i+1) := by rw [hj',he',Nat.pow_succ,Nat.mul_two]
      have hik : i+1≤k := by
        by_contra! h
        have hscale : scale (k+1)≤scale (i+1) := by
          rcases Nat.eq_or_lt_of_le (by omega : k+1≤i+1) with heq|hlt
          · rw [heq]
          · exact Nat.le_of_lt (scale_strict hlt)
        have ht' : scale (i+1)≤maskCode k := by unfold scale; rwa [hj''] at ht
        exact (Nat.not_le_of_lt (maskCode_bound k)) ((scale_double_le k).trans (hscale.trans ht'))
      exact (lenBit_power_iff j _).mpr ((maskCode_bits k j).mpr ⟨i+1,hik,hj''⟩)

theorem ppow2N_iff (u : Nat) : PPow2N u ↔ ∃ i,u=scale i := by
  constructor
  · rintro ⟨hp,m,hm,hml,hmask,hbit⟩
    obtain ⟨j,rfl⟩ := (pow2N_iff u).mp hp
    obtain ⟨i,he⟩ := mask_sound m hmask j ((lenBit_power_iff j m).mp hbit)
    exact ⟨i,by unfold scale; rw [he]⟩
  · rintro ⟨i,rfl⟩
    refine ⟨(pow2N_iff _).mpr ⟨2^i,rfl⟩,maskCode i,?_,?_,maskCode_valid i,?_⟩
    · rw [← Nat.two_mul]; exact Nat.le_of_lt (maskCode_bound i)
    · rw [← Nat.two_mul]; exact maskCode_bound i
    · exact (lenBit_power_iff (2^i) _).mpr ((maskCode_bits i _).mpr ⟨i,Nat.le_refl _,rfl⟩)

def digit (u z : Nat) := (z/u)%u
theorem digit_lt (u z : Nat) (hu : 0<u) : digit u z<u := Nat.mod_lt _ hu
theorem scale_pos (i : Nat) : 0<scale i := Nat.two_pow_pos _
theorem scale_inj {i j : Nat} (h : scale i=scale j) : i=j :=
  Nat.pow_right_injective (by decide : 2≤2) (Nat.pow_right_injective (by decide : 2≤2) h)
theorem scale_le_index {i j : Nat} (h : scale i≤scale j) : i≤j := by
  by_contra! hh
  exact Nat.not_le_of_lt (scale_strict hh) h
theorem scale_mono {i j : Nat} (h : i≤j) : scale i≤scale j := by
  rcases Nat.eq_or_lt_of_le h with he|ht
  · rw [he]
  · exact Nat.le_of_lt (scale_strict ht)

theorem step_digits (a b i : Nat) (H : StepN (scale i) a b)
    (h : digit (scale i) b=2^(digit (scale i) a)) :
    digit (scale (i+1)) b=2^(digit (scale (i+1)) a) := by
  obtain ⟨a0,_,b0,_,a1,_,b1,_,ha0,hb0,ha1,hb1,hs⟩ := H
  have heA0 := (ext_iff (scale_pos i)).mp ha0
  have heB0 := (ext_iff (scale_pos i)).mp hb0
  have heA1 := (ext_iff (by rw [← scale_succ]; exact scale_pos _)).mp ha1
  have heB1 := (ext_iff (by rw [← scale_succ]; exact scale_pos _)).mp hb1
  change digit (scale i) a=a0 at heA0
  change digit (scale i) b=b0 at heB0
  change digit (scale i*scale i) a=a1 at heA1
  change digit (scale i*scale i) b=b1 at heB1
  rw [← scale_succ] at heA1 heB1
  rw [heA0,heB0] at h
  rw [heA1,heB1]
  rcases hs with ⟨hA,hB⟩|⟨hA,hB⟩
  · rw [hA,hB,h,Nat.pow_add]
  · rw [hA,hB,h,Nat.pow_succ,Nat.pow_add,Nat.mul_two]

theorem expN_sound (x y : Nat) (H : ExpN x y) : y=2^x := by
  rcases H with ⟨rfl,rfl⟩|⟨a,_,b,_,_,_,hx,hy,hstartA,hstartB,hstep,u,hu,hpu,hendA,hendB⟩
  · rfl
  · obtain ⟨k,rfl⟩ := (ppow2N_iff u).mp hpu
    have hYA := (ext_iff (scale_pos k)).mp hendA
    have hYB := (ext_iff (scale_pos k)).mp hendB
    have hk : 0<k := by
      cases k with
      | zero=>
        have hh := digit_lt (scale 0) b (scale_pos _)
        change digit (scale 0) b=y at hYB
        rw [hYB] at hh
        have h0 : scale 0=2 := rfl
        omega
      | succ k=>omega
    have hchain (j : Nat) (hj : j≤k) (hj1 : 0<j) :
        digit (scale j) b=2^(digit (scale j) a) := by
      induction j with
      | zero=>omega
      | succ j ih=>
        cases j with
        | zero=>
          have hA := (ext_iff (by decide : 0<4)).mp hstartA
          have hB := (ext_iff (by decide : 0<4)).mp hstartB
          change digit 4 b=2^(digit 4 a)
          change digit 4 a=1 at hA
          change digit 4 b=2 at hB
          rw [hA,hB]; rfl
        | succ j=>
          have hs : scale (j+1)≤y := by
            have hs' := scale_mono hj
            rw [scale_succ] at hs'
            exact Nat.le_of_not_gt (fun hbad=>Nat.not_le_of_lt (Nat.mul_self_lt_mul_self hbad) (hs'.trans hu))
          have h4 : 4≤scale (j+1) := scale_mono (by omega : 1≤j+1)
          have hstep' := hstep (scale (j+1)) hs ⟨h4,(ppow2N_iff _).mpr ⟨_,rfl⟩⟩
          exact step_digits a b (j+1) hstep' (ih (by omega) (by omega))
    have hh := hchain k (Nat.le_refl _) hk
    change digit (scale k) a=x at hYA
    change digit (scale k) b=y at hYB
    rwa [hYA,hYB] at hh

theorem digit_preserve (a v i k : Nat) (hik : i≤k) :
    digit (scale i) (a+scale (k+1)*v)=digit (scale i) a := by
  have hd : scale i*scale i ∣ scale (k+1) := by
    rw [← scale_succ]
    unfold scale
    exact Nat.pow_dvd_pow _ (Nat.pow_le_pow_right (by decide : 0<2) (by omega))
  obtain ⟨z,hz⟩ := hd
  unfold digit
  rw [← Nat.mod_mul_right_div_self,← Nat.mod_mul_right_div_self,hz,Nat.mul_assoc,
    Nat.add_mul_mod_self_left]

theorem digit_append (a v i : Nat) (ha : a<scale (i+1)) (hv : v<scale (i+1)) :
    digit (scale (i+1)) (a+scale (i+1)*v)=v := by
  unfold digit
  rw [Nat.add_mul_div_left _ _ (scale_pos _),Nat.div_eq_of_lt ha,Nat.zero_add,Nat.mod_eq_of_lt hv]

theorem append_bound (a v i : Nat) (ha : a<scale (i+1)) (hv : v<scale (i+1)) :
    a+scale (i+1)*v<scale (i+1)*scale (i+1) := by
  have h := Nat.mul_le_mul_left (scale (i+1)) (by omega : v+1≤scale (i+1))
  rw [Nat.mul_succ] at h
  omega

theorem two_pow_ge (x : Nat) : x≤2^x := by
  induction x with
  | zero=>decide
  | succ x ih=>rw [Nat.pow_succ]; have h:=Nat.two_pow_pos x; omega

def Record (x : Nat) : Prop :=
  ∃ k,0<k ∧ ∃ a b,
    a<scale k*scale k ∧ b<scale k*scale k ∧
    2^x<scale k ∧ scale k≤2^x*2^x ∧
    ExtN (scale k) a x ∧ ExtN (scale k) b (2^x) ∧ PositiveN x (2^x) a b

theorem ext_preserve (a v i k t : Nat) (hik : i≤k) :
    ExtN (scale i) (a+scale (k+1)*v) t ↔ ExtN (scale i) a t := by
  rw [ext_iff (scale_pos i),ext_iff (scale_pos i)]
  exact Iff.of_eq (congrArg (fun z=>z=t) (digit_preserve a v i k hik))

theorem scale_sq_le_cancel {i y : Nat} (h : scale (i+1)≤y*y) : scale i≤y := by
  rw [scale_succ] at h
  exact Nat.le_of_not_gt (fun hbad=> Nat.not_le_of_lt (Nat.mul_self_lt_mul_self hbad) h)

theorem record_exists (x : Nat) (hx : 0<x) : Record x := by
  induction x using Nat.strong_induction_on with
  | h x ih=>
    by_cases h1 : x=1
    · subst x
      have hA : ExtN 4 4 1 := (ext_iff (by decide)).mpr (by decide)
      have hB : ExtN 4 8 2 := (ext_iff (by decide)).mpr (by decide)
      refine ⟨1,by decide,4,8,by decide,by decide,by decide,by decide,hA,hB,by decide,by decide,hA,hB,?_,?_⟩
      · intro u hu hpu; omega
      · exact ⟨4,by decide,(ppow2N_iff 4).mpr ⟨1,rfl⟩,hA,hB⟩
    let z:=x/2
    have hz : 0<z := by dsimp [z]; omega
    have hzx : z<x := by dsimp [z]; omega
    obtain ⟨k,hk,a,b,ha,hb,hkv,hvk,hAend0,hBend0,H⟩ := ih z hzx hz
    let y:=2^x
    let v:=2^z
    let U:=scale k
    let W:=scale (k+1)
    have hUV : v<U := hkv
    have hUvv : U≤v*v := hvk
    have hW : W=U*U := scale_succ k
    have hcase : x=z+z ∨ x=z+z+1 := by dsimp [z]; omega
    have hycase : (x=z+z ∧ y=v*v) ∨ (x=z+z+1 ∧ y=v*v+v*v) := by
      rcases hcase with h|h
      · exact Or.inl ⟨h,by dsimp [y,v]; rw [h,Nat.pow_add]⟩
      · exact Or.inr ⟨h,by dsimp [y,v]; rw [h,Nat.pow_succ,Nat.pow_add,Nat.mul_two]⟩
    have hUy : U≤y := by rcases hycase with ⟨_,he⟩|⟨_,he⟩ <;> omega
    have hWyy : W≤y*y := by rw [hW]; exact Nat.mul_self_le_mul_self hUy
    have hgap : 2*v≤U := by
      have hzx' : z<2^k := by
        apply Nat.lt_of_not_ge
        intro h
        exact Nat.not_le_of_lt hUV (Nat.pow_le_pow_right (by decide : 0<2) h)
      change 2*(2^z)≤2^(2^k)
      rw [Nat.mul_comm,← Nat.pow_succ]
      exact Nat.pow_le_pow_right (by decide : 0<2) (by omega)
    have hyW : y<W := by
      have hp : 0<v := Nat.two_pow_pos _
      have hh : (2*v)*(2*v)≤W := by rw [hW]; exact Nat.mul_self_le_mul_self hgap
      have hh' : v*v+v*v < (2*v)*(2*v) := by
        have hpos : 0<v*v := Nat.mul_pos hp hp
        simp only [Nat.two_mul,Nat.add_mul,Nat.mul_add]
        omega
      rcases hycase with ⟨_,he⟩|⟨_,he⟩ <;> omega
    have hxW : x<W := lt_of_le_of_lt (two_pow_ge x) hyW
    let a' := a+W*x
    let b' := b+W*y
    have haW : a<W := by rw [hW]; exact ha
    have hbW : b<W := by rw [hW]; exact hb
    have ha' := append_bound a x k haW hxW
    have hb' := append_bound b y k hbW hyW
    have hAend := (ext_iff (scale_pos (k+1))).mpr (digit_append a x k haW hxW)
    have hBend := (ext_iff (scale_pos (k+1))).mpr (digit_append b y k hbW hyW)
    obtain ⟨hz0,hv1,hAfirst,hBfirst,hsteps,_,_,_,_,_⟩ := H
    have hfirstA : ExtN 4 a' 1 := (ext_preserve a x 1 k 1 hk).mpr hAfirst
    have hfirstB : ExtN 4 b' 2 := (ext_preserve b y 1 k 2 hk).mpr hBfirst
    refine ⟨k+1,by omega,a',b',ha',hb',hyW,hWyy,hAend,hBend,hx,?_,hfirstA,hfirstB,?_,W,hWyy,
      (ppow2N_iff W).mpr ⟨k+1,rfl⟩,hAend,hBend⟩
    · have hle : 2≤y := Nat.pow_le_pow_right (by decide : 0<2) hx
      omega
    · intro u huv ⟨h4,hpp⟩
      obtain ⟨j,rfl⟩ := (ppow2N_iff u).mp hpp
      have hjk : j≤k := by
        by_contra! h
        have h := scale_mono (by omega : k+1≤j)
        exact Nat.not_le_of_lt hyW (h.trans huv)
      by_cases hj : j=k
      · subst j
        have hzU : z≤U := (two_pow_ge z).trans (Nat.le_of_lt hUV)
        have hvU : v≤U := Nat.le_of_lt hUV
        refine ⟨z,hzU,v,hvU,x,?_,y,?_,(ext_preserve a x k k z (Nat.le_refl _)).mpr hAend0,
          (ext_preserve b y k k v (Nat.le_refl _)).mpr hBend0,?_,?_,hycase⟩
        · rw [← scale_succ]; exact Nat.le_of_lt hxW
        · rw [← scale_succ]; exact Nat.le_of_lt hyW
        · rwa [← scale_succ]
        · rwa [← scale_succ]
      · have hj' : j+1≤k := by omega
        have hju : scale j≤v := scale_sq_le_cancel ((scale_mono hj').trans hUvv)
        obtain ⟨a0,h0,b0,h1,a1,h2,b1,h3,ha0,hb0,ha1,hb1,hs⟩ :=
          hsteps (scale j) hju ⟨h4,hpp⟩ -- hpp retained after subst?
        refine ⟨a0,h0,b0,h1,a1,h2,b1,h3,(ext_preserve a x j k a0 hjk).mpr ha0,
          (ext_preserve b y j k b0 hjk).mpr hb0,?_,?_,hs⟩
        · rw [← scale_succ] at ha1 ⊢
          exact (ext_preserve a x (j+1) k a1 hj').mpr ha1
        · rw [← scale_succ] at hb1 ⊢
          exact (ext_preserve b y (j+1) k b1 hj').mpr hb1

theorem expN_complete (x : Nat) : ExpN x (2^x) := by
  cases x with
  | zero=>exact Or.inl ⟨rfl,rfl⟩
  | succ x=>
    obtain ⟨k,hk,a,b,ha,hb,hy,hu,_,_,hp⟩ := record_exists (x+1) (by omega)
    have he := Nat.mul_self_le_mul_self hu
    exact Or.inr ⟨a,Nat.le_of_lt (lt_of_lt_of_le ha he),b,Nat.le_of_lt (lt_of_lt_of_le hb he),
      lt_of_lt_of_le ha he,lt_of_lt_of_le hb he,hp⟩

theorem expN_exact (x y : Nat) : ExpN x y ↔ y=2^x := by
  exact ⟨expN_sound x y,fun e=>e.symm ▸ expN_complete x⟩

open ATG.TwoSorted ATG.TwoSorted.FullFormula PaperI.NativeFormula
open ATGPaperIIIPureBitLength ATGPaperIIIModEntail ATGPaperIIIV0Arith

theorem cnExp_standard_exact (n v : Nat) (s : SEnv listModel) :
    Rel listModel cnExp s n v ↔ v=2^n :=
  (cnExp_eval n v s).trans (expN_exact n v)

theorem cnExp_standard_laws (s : SEnv listModel) : GraphLaws listModel cnExp s := by
  refine ⟨(cnExp_standard_exact 0 1 s).mpr rfl,?_,?_,?_,?_⟩
  · intro i v hv
    change Nat at i v
    have he := (cnExp_standard_exact i v s).mp hv
    change 0≤v ∧ 0≠v
    have hp := Nat.two_pow_pos i
    omega
  · intro i v w hv hw
    exact ((cnExp_standard_exact i v s).mp hv).trans ((cnExp_standard_exact i w s).mp hw).symm
  · intro i v hv
    change Nat at i v
    apply (cnExp_standard_exact (i+1) (v+v) s).mpr
    rw [(cnExp_standard_exact i v s).mp hv,Nat.pow_succ,Nat.mul_two]
  · intro i v hv
    change Nat at i v
    have ht := (cnExp_standard_exact (i+1) v s).mp hv
    refine ⟨(2:Nat)^i,?_,(cnExp_standard_exact i (2^i) s).mpr rfl,?_⟩
    · change 2^i≤v; rw [ht]; exact Nat.pow_le_pow_right (by decide : 0<2) (by omega)
    · change v=2^i+2^i; rw [ht,Nat.pow_succ,Nat.mul_two]

/-- A single pure bounded local matrix; its universal closure is precisely
    the five graph laws, not a totality axiom. -/
def lawMatrix (G : Formula) : Formula :=
  let i:=free 0
  let v:=free 1
  let w:=free 2
  (and (GraphAt G zero one)
    (and (imp (GraphAt G i v) (lt zero v))
      (and (imp (and (GraphAt G i v) (GraphAt G i w)) (eq v w))
        (and (imp (GraphAt G i v) (GraphAt G (succ i) (add v v)))
          (imp (GraphAt G (succ i) v)
            (existsN v fun a=>and (GraphAt G i a) (eq v (add a a)))))))) 0

theorem lawMatrix_eval (M : Model) (G : Formula) (s : SEnv M) :
    (∀ n : NEnv M,Eval M n s (lawMatrix G)) ↔ GraphLaws M G s := by
  constructor
  · intro H
    have h (i v w : M.Num) := H (fun k=>if k=0 then i else if k=1 then v else w)
    simp only [lawMatrix,PaperI.NativeFormula.and,imp,existsN,lt,eq,add,zero,succ,
      Eval,evalTerm,free,push,if_true,if_false,Nat.one_ne_zero] at h
    refine ⟨(graphAt_eval M G _ _ _ _ _).mp (h M.zero M.zero M.zero).1,?_,?_,?_,?_⟩
    · intro i v hv
      exact (h i v v).2.1 ((graphAt_eval M G _ _ _ _ _).mpr hv)
    · intro i v w hv hw
      exact (h i v w).2.2.1 ⟨(graphAt_eval M G _ _ _ _ _).mpr hv,(graphAt_eval M G _ _ _ _ _).mpr hw⟩
    · intro i v hv
      exact (graphAt_eval M G _ _ _ _ _).mp ((h i v v).2.2.2.1 ((graphAt_eval M G _ _ _ _ _).mpr hv))
    · intro i v hv
      obtain ⟨a,ha,hg,he⟩ := (h i v v).2.2.2.2 ((graphAt_eval M G _ _ _ _ _).mpr hv)
      exact ⟨a,ha,(graphAt_eval M G _ _ _ _ _).mp hg,he⟩
  · intro L n
    simp only [lawMatrix,PaperI.NativeFormula.and,imp,existsN,lt,eq,add,zero,succ,
      Eval,evalTerm,free,push]
    refine ⟨(graphAt_eval M G _ _ _ _ _).mpr L.zero,?_,?_,?_,?_⟩
    · intro hv; exact L.pos _ _ ((graphAt_eval M G _ _ _ _ _).mp hv)
    · intro h; exact L.functional _ _ _ ((graphAt_eval M G _ _ _ _ _).mp h.1)
        ((graphAt_eval M G _ _ _ _ _).mp h.2)
    · intro h
      exact (graphAt_eval M G _ _ _ _ _).mpr (L.forward _ _ ((graphAt_eval M G _ _ _ _ _).mp h))
    · intro h
      obtain ⟨a,ha,hg,he⟩ := L.backward _ _ ((graphAt_eval M G _ _ _ _ _).mp h)
      exact ⟨a,ha,(graphAt_eval M G _ _ _ _ _).mpr hg,he⟩

theorem cnExp_laws_trueBounded (M : Model) (TB : TrueBounded M) (s : SEnv M) :
    GraphLaws M cnExp s := by
  apply (lawMatrix_eval M cnExp s).mp
  intro n
  apply TB (lawMatrix cnExp)
  intro n' s'
  exact (lawMatrix_eval listModel cnExp s').mpr (cnExp_standard_laws s') n'

theorem cnPureH_iff_certificateH (M : Model) (HV : Satisfies M V0.Axiom)
    (TB : TrueBounded M) (m p d : Nat) :
    (∀ n : NEnv M,∀ s : SEnv M,Holds M n s (pureH cnExp m p d)) ↔
    (∀ n : NEnv M,∀ s : SEnv M,Holds M n s (ATGPaperIIIBitGuard.H m p d)) :=
  pureH_iff_H M HV cnExp cnExp_scoped (cnExp_laws_trueBounded M TB) m p d

theorem cn_bitlength_total (M : Model) (HV : Satisfies M V0.Axiom)
    (TB : TrueBounded M) (s : SEnv M) (y : M.Num) :
    ∃ h,M.le h (suc M y) ∧ ∃ Z,Eval M (pairEnv y h) (fun _=>Z) ATGPaperIIIBitGuard.blFormula :=
  blWitness_total_from_graph (basic_facts M HV s) HV s cnExp (cnExp_laws_trueBounded M TB s) y

end ATGPaperIIICNExponentStd
#print axioms ATGPaperIIICNExponentStd.dvdN_iff
#print axioms ATGPaperIIICNExponentStd.pow2N_iff
#print axioms ATGPaperIIICNExponentStd.qr_value
#print axioms ATGPaperIIICNExponentStd.rem_iff
#print axioms ATGPaperIIICNExponentStd.ext_iff
#print axioms ATGPaperIIICNExponentStd.lenBit_power_iff
#print axioms ATGPaperIIICNExponentStd.pow_mod3
#print axioms ATGPaperIIICNExponentStd.pow4_power
#print axioms ATGPaperIIICNExponentStd.scale_succ
#print axioms ATGPaperIIICNExponentStd.scale_strict
#print axioms ATGPaperIIICNExponentStd.maskCode_bits
#print axioms ATGPaperIIICNExponentStd.maskCode_bound
#print axioms ATGPaperIIICNExponentStd.mask_sound
#print axioms ATGPaperIIICNExponentStd.scale_double_le
#print axioms ATGPaperIIICNExponentStd.scale_le_code
#print axioms ATGPaperIIICNExponentStd.maskCode_valid
#print axioms ATGPaperIIICNExponentStd.ppow2N_iff
#print axioms ATGPaperIIICNExponentStd.digit_lt
#print axioms ATGPaperIIICNExponentStd.scale_pos
#print axioms ATGPaperIIICNExponentStd.scale_inj
#print axioms ATGPaperIIICNExponentStd.scale_le_index
#print axioms ATGPaperIIICNExponentStd.scale_mono
#print axioms ATGPaperIIICNExponentStd.step_digits
#print axioms ATGPaperIIICNExponentStd.expN_sound
#print axioms ATGPaperIIICNExponentStd.digit_preserve
#print axioms ATGPaperIIICNExponentStd.digit_append
#print axioms ATGPaperIIICNExponentStd.append_bound
#print axioms ATGPaperIIICNExponentStd.two_pow_ge
#print axioms ATGPaperIIICNExponentStd.ext_preserve
#print axioms ATGPaperIIICNExponentStd.scale_sq_le_cancel
#print axioms ATGPaperIIICNExponentStd.record_exists
#print axioms ATGPaperIIICNExponentStd.expN_complete
#print axioms ATGPaperIIICNExponentStd.expN_exact
#print axioms ATGPaperIIICNExponentStd.cnExp_standard_exact
#print axioms ATGPaperIIICNExponentStd.cnExp_standard_laws
#print axioms ATGPaperIIICNExponentStd.lawMatrix_eval
#print axioms ATGPaperIIICNExponentStd.cnExp_laws_trueBounded
#print axioms ATGPaperIIICNExponentStd.cnPureH_iff_certificateH
#print axioms ATGPaperIIICNExponentStd.cn_bitlength_total
