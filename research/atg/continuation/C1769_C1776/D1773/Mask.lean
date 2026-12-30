import Std

theorem masked_projection {G : Type} (pow : Nat → G) (mul : G → G → G)
    (r : Nat) (hadd : ∀ a b, pow ((a+b)%r) = mul (pow a) (pow b))
    (a b : Nat) (y z : G) (hy : pow a = y) (hz : mul y (pow b) = z) :
    pow ((a+b)%r) = z := by
  rw [hadd,hy,hz]

theorem mask_bijection (r x b : Nat) (hr : 0<r) (hx : x<r) (hb : b<r) :
    ((x+r-b)%r+b)%r=x := by
  have h : x+r-b+b=x+r := by omega
  calc
    ((x+r-b)%r+b)%r = ((x+r-b)%r+b%r)%r := by rw [Nat.mod_eq_of_lt hb]
    _ = (x+r-b+b)%r := (Nat.add_mod _ _ _).symm
    _ = x := by rw [h, Nat.add_mod_right, Nat.mod_eq_of_lt hx]

theorem no_amalgam {F W T : Type} (Valid : F → T → Prop) (Val : F → W → Prop)
    (safe : ∀ f t w, Valid f t → ¬Val f w)
    (f : F) (t : T) (w : W) (accept : Valid f t) (sat : Val f w) : False :=
  safe f t w accept sat

#print axioms masked_projection
#print axioms mask_bijection
#print axioms no_amalgam
