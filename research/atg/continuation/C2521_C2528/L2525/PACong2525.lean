import PAExpansion2525
namespace ATG.PAResearch.L2525
open PNP.Meta.PA ATG.PAResearch.L2517
variable (A : Arithmetic)

def Cong (C:Core A) (m x y:A.α) : Prop :=
  intendedRem A C x m=intendedRem A C y m

theorem rem_self (C:Core A) (x m:A.α) (hm:ltP A A.zero m) (h:ltP A x m) :
    intendedRem A C x m=x := by
  apply Eq.symm
  exact (remainder_unique A C x m x hm).mp ⟨⟨A.zero,by rw [C.mul0,zero_add A C]⟩,h⟩

theorem add_shuffle (C:Core A) (a b c d:A.α) :
    A.add (A.add a b) (A.add c d)=A.add (A.add a c) (A.add b d) := by
  rw [add_assoc A C,add_assoc A C,←add_assoc A C b c d,add_comm A C b c,add_assoc A C c b d]

theorem rem_shift (C:Core A) (x m k:A.α) (hm:ltP A A.zero m) :
    intendedRem A C (A.add x (A.mul m k)) m=intendedRem A C x m := by
  obtain ⟨he,hlt⟩:=intended_div_graph A C x m hm
  let q:=intendedDiv A C x m
  let r:=intendedRem A C x m
  apply Eq.symm
  apply (remainder_unique A C _ _ _ hm).mp
  refine ⟨⟨A.add q k,?_⟩,hlt⟩
  change A.add x (A.mul m k)=A.add (A.mul m (A.add q k)) r
  rw [mul_add A C,he]
  rw [add_assoc A C,add_comm A C r (A.mul m k),←add_assoc A C]

theorem cong_cross (C:Core A) (m x y:A.α) (hm:ltP A A.zero m) :
    Cong A C m x y ↔ ∃ u v,A.add x (A.mul m u)=A.add y (A.mul m v) := by
  constructor
  · intro h
    let q:=intendedDiv A C x m
    let q':=intendedDiv A C y m
    let r:=intendedRem A C x m
    obtain ⟨hx,_⟩:=intended_div_graph A C x m hm
    obtain ⟨hy,_⟩:=intended_div_graph A C y m hm
    change r=intendedRem A C y m at h
    rw [←h] at hy
    refine ⟨q',q,?_⟩
    rw [hx,hy,add_assoc A C,add_comm A C r (A.mul m q'),←add_assoc A C,
      add_comm A C (A.mul m q) (A.mul m q'),add_assoc A C,add_comm A C (A.mul m q) r,
      ←add_assoc A C]
  · rintro ⟨u,v,h⟩
    unfold Cong
    rw [←rem_shift A C x m u hm,←rem_shift A C y m v hm,h]

theorem cong_add (C:Core A) (m x y z w:A.α) (hm:ltP A A.zero m)
    (h1:Cong A C m x y) (h2:Cong A C m z w):
    Cong A C m (A.add x z) (A.add y w) := by
  obtain ⟨u,v,h⟩:=(cong_cross A C _ _ _ hm).mp h1
  obtain ⟨u',v',h'⟩:=(cong_cross A C _ _ _ hm).mp h2
  apply (cong_cross A C _ _ _ hm).mpr
  refine ⟨A.add u u',A.add v v',?_⟩
  rw [mul_add A C,mul_add A C,add_shuffle A C x z (A.mul m u) (A.mul m u'),h,h',
    add_shuffle A C y (A.mul m v) w (A.mul m v')]

theorem cong_cancel (C:Core A) (m x y z:A.α) (hm:ltP A A.zero m)
    (h:Cong A C m (A.add x z) (A.add y z)) : Cong A C m x y := by
  obtain ⟨u,v,he⟩:=(cong_cross A C _ _ _ hm).mp h
  rw [add_assoc A C,add_comm A C z (A.mul m u),←add_assoc A C,
    add_assoc A C y z _,add_comm A C z (A.mul m v),←add_assoc A C] at he
  exact (cong_cross A C _ _ _ hm).mpr ⟨u,v,add_cancel_right A C _ _ _ he⟩

theorem cong_mul_right (C:Core A) (m x y z:A.α) (hm:ltP A A.zero m)
    (h:Cong A C m x y) : Cong A C m (A.mul x z) (A.mul y z) := by
  obtain ⟨u,v,he⟩:=(cong_cross A C _ _ _ hm).mp h
  apply (cong_cross A C _ _ _ hm).mpr
  refine ⟨A.mul u z,A.mul v z,?_⟩
  rw [←mul_assoc A C,←mul_assoc A C,←add_mul A C,←add_mul A C,he]

theorem cong_mul (C:Core A) (m x y z w:A.α) (hm:ltP A A.zero m)
    (h1:Cong A C m x y) (h2:Cong A C m z w) :
    Cong A C m (A.mul x z) (A.mul y w) := by
  have h:=cong_mul_right A C m x y z hm h1
  have h':=cong_mul_right A C m z w y hm h2
  rw [mul_comm A C z y,mul_comm A C w y] at h'
  exact h.trans h'

theorem mod_mul_zero (C:Core A) (m k:A.α) (hm:ltP A A.zero m) :
    Cong A C m (A.mul m k) A.zero := by
  unfold Cong
  simpa only [zero_add A C] using rem_shift A C A.zero m k hm

theorem rem_le (C:Core A) (x m:A.α) (hm:ltP A A.zero m) :
    leP A (intendedRem A C x m) x := by
  obtain ⟨h,_⟩:=intended_div_graph A C x m hm
  refine ⟨A.mul m (intendedDiv A C x m),?_⟩
  rw [add_comm A C]
  exact h.symm

theorem rem_divisor (C:Core A) (x m n:A.α)
    (hm:ltP A A.zero m) (hn:ltP A A.zero n) (hd:∃ d,m=A.mul n d) :
    intendedRem A C (intendedRem A C x m) n=intendedRem A C x n := by
  obtain ⟨d,hd⟩:=hd
  obtain ⟨h,_⟩:=intended_div_graph A C x m hm
  let q:=intendedDiv A C x m
  let r:=intendedRem A C x m
  have he:x=A.add r (A.mul n (A.mul d q)) := by
    change x=A.add r (A.mul n (A.mul d q))
    rw [←mul_assoc A C,←hd,add_comm A C]
    exact h
  calc intendedRem A C r n = intendedRem A C (A.add r (A.mul n (A.mul d q))) n := (rem_shift A C _ _ _ hn).symm
       _ = intendedRem A C x n := congrArg (fun y=>intendedRem A C y n) he.symm

#print axioms cong_cross
#print axioms cong_add
#print axioms cong_cancel
#print axioms cong_mul
#print axioms rem_divisor
end ATG.PAResearch.L2525
