import BinaryPVFormation
namespace ATG.G2676

/-- Capped value of an arbitrary natural shift. One sentinel, w, represents
every shift at least w. No reading the rest of an enormous shift word. -/
def cappedShift (w s : Nat) := min w s
theorem shift_charge (w s : Nat) : cappedShift w s≤w := Nat.min_le_left _ _
theorem exact_capped_shift (x w s : Nat) (h:x<2^w) :
    x/2^s=x/2^(cappedShift w s) := by
  unfold cappedShift
  by_cases hs:w≤s
  · rw [Nat.min_eq_left hs]
    have hp:2^w≤2^s:=Nat.pow_le_pow_right (by decide) hs
    rw [Nat.div_eq_of_lt (Nat.lt_of_lt_of_le h hp),Nat.div_eq_of_lt h]
  · rw [Nat.min_eq_right (by omega)]

/-- Arbitrary long plus long: only one unknown carry across the lower cut. -/
theorem add_window (a b t l:Nat) :
    ∃ c≤1,((a+b)/2^t)%2^l=
      ((a/2^t)%2^l+(b/2^t)%2^l+c)%2^l := by
  let Q:=2^t
  have hQ:0<Q:=Nat.two_pow_pos t
  have ha:a=Q*(a/Q)+a%Q:=by have :=Nat.mod_add_div a Q;omega
  have hb:b=Q*(b/Q)+b%Q:=by have :=Nat.mod_add_div b Q;omega
  have hs:a+b=(a%Q+b%Q)+Q*(a/Q+b/Q):=by rw [Nat.mul_add];omega
  let c:=(a%Q+b%Q)/Q
  have hc:c≤1:=by
    have h1:=Nat.mod_lt a hQ
    have h2:=Nat.mod_lt b hQ
    exact (Nat.div_le_iff_le_mul hQ).mpr (by omega)
  refine ⟨c,hc,?_⟩
  change ((a+b)/Q)%2^l=((a/Q)%2^l+(b/Q)%2^l+c)%2^l
  rw [hs,Nat.add_mul_div_left _ _ hQ,show (a%Q+b%Q)/Q=c from rfl,
      Nat.add_comm c (a/Q+b/Q)]
  have he:((a/Q)%2^l+(b/Q)%2^l)%2^l=(a/Q+b/Q)%2^l :=
    (Nat.add_mod _ _ _).symm
  rw [Nat.add_mod (a/Q+b/Q) c (2^l),
      Nat.add_mod ((a/Q)%2^l+(b/Q)%2^l) c (2^l),he]

-- Base finite width operations: natural size is the actual binary length.
theorem length_choice (x w:Nat) (h:x<2^w) :
    ∃ j≤w,j=x.size := ⟨x.size,Nat.size_le.mpr h,rfl⟩
theorem hidden_smash_descriptor (x y wx wy:Nat) (hx:x<2^wx) (hy:y<2^wy) :
    ∃ a≤wx,∃ b≤wy,2^(x.size*y.size)=2^(a*b) :=
  ⟨x.size,Nat.size_le.mpr hx,y.size,Nat.size_le.mpr hy,rfl⟩

/-- A fixed recursion-free grammar has a recursively determined polynomial
width ledger; these elementary paid bounds require no oracle. -/
theorem add_width (x y u v:Nat) (hx:x<2^u) (hy:y<2^v) :
    x+y<2^(max u v+1) := by
  have h1:2^u≤2^(max u v):=Nat.pow_le_pow_right (by decide) (Nat.le_max_left _ _)
  have h2:2^v≤2^(max u v):=Nat.pow_le_pow_right (by decide) (Nat.le_max_right _ _)
  rw [Nat.pow_succ]
  omega

theorem mul_width (x y u v:Nat) (hx:x<2^u) (hy:y<2^v) :
    x*y<2^(u+v) := by
  rw [Nat.pow_add]
  have h1: x*y≤x*2^v:=Nat.mul_le_mul_left _ (Nat.le_of_lt hy)
  exact Nat.lt_of_le_of_lt h1 (Nat.mul_lt_mul_of_pos_right hx (Nat.two_pow_pos v))

theorem smash_width (x y u v:Nat) (hx:x<2^u) (hy:y<2^v) :
    2^(x.size*y.size)<2^(u*v+1) := by
  have h1:=Nat.size_le.mpr hx
  have h2:=Nat.size_le.mpr hy
  have hm:=Nat.mul_le_mul h1 h2
  have hp:=Nat.pow_le_pow_right (by decide : 0<2) hm
  rw [Nat.pow_succ]
  have hpos:=Nat.two_pow_pos (u*v)
  omega

open ATG.BinaryPVFormation ATG.BinaryPVCut
noncomputable section

theorem native_msp_charge (x w s:Nat) (h:x<2^w) :
    evalCode .msp ![x,s]=evalCode .msp ![x,cappedShift w s] :=
  exact_capped_shift x w s h

theorem native_len_charge (x w:Nat) (h:x<2^w) :
    ∃ j≤w,evalCode .len (fun _=>x)=j :=
  ⟨x.size,Nat.size_le.mpr h,rfl⟩

theorem native_smash_charge (x y wx wy:Nat) (hx:x<2^wx) (hy:y<2^wy) :
    ∃ a≤wx,∃ b≤wy,evalCode .smash ![x,y]=2^(a*b) :=
  hidden_smash_descriptor x y wx wy hx hy

theorem native_add_window (a b t l:Nat) :
    ∃ c≤1,((evalCode .add ![a,b])/2^t)%2^l=
      ((a/2^t)%2^l+(b/2^t)%2^l+c)%2^l := add_window a b t l

#print axioms native_msp_charge
#print axioms native_len_charge
#print axioms native_smash_charge
#print axioms native_add_window
end

#print axioms shift_charge
#print axioms exact_capped_shift
#print axioms add_window
#print axioms length_choice
#print axioms hidden_smash_descriptor
#print axioms add_width
#print axioms mul_width
#print axioms smash_width
end ATG.G2676
