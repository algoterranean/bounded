import Window2668
import Residue2668
namespace ATG.G2668
def highWindows (Q M : Nat) : List (Nat×Nat)→Nat
  | [] => 0
  | (c,x)::xs => c*((x/Q)%M)+highWindows Q M xs

theorem highWindows_exact (Q M:Nat) (xs:List (Nat×Nat)) :
    (highWindows Q M xs)%M=(high Q xs)%M := by
  induction xs with
  | nil => rfl
  | cons cx xs ih =>
    rcases cx with ⟨c,x⟩
    simp only [highWindows,high]
    rw [Nat.add_mod (c*((x/Q)%M)) (highWindows Q M xs) M,
      Nat.add_mod (c*(x/Q)) (high Q xs) M,Nat.mul_mod_mod,ih]

theorem full_local_window (X Y D t l:Nat) (pos neg:List (Nat×Nat))
    (hd:D%2=1) (h:total pos = D*(X*Y)+total neg) :
    ∃ a cp cn cb rho,
      (D*a)%2^l = 1%2^l ∧
      cp≤weight pos ∧ cn≤weight neg ∧ cb≤1 ∧ rho<D ∧
      ((X*Y)/2^t)%2^l =
      (a*(((high (2^t) pos+cp)%2^l+2^l-
        ((rho+high (2^t) neg+cn+cb)%2^l))%2^l))%2^l := by
  let Q:=2^t
  let cp:=low Q pos/Q
  let cn:=low Q neg/Q
  let cb:=((D*(X*Y))%Q+(total neg)%Q)/Q
  let rho:=D*((X*Y)%Q)/Q
  have hQ:0<Q:=Nat.two_pow_pos t
  have hD:0<D:=by omega
  obtain ⟨a,ha⟩:=inverse_exists D l hd
  refine ⟨a,cp,cn,cb,rho,ha,small_carry Q pos hQ,
    small_carry Q neg hQ,one_carry Q (D*(X*Y)) (total neg) hQ,
    denom_carry Q D (X*Y) hQ hD,?_⟩
  have he:=actual_window_identity Q D X Y pos neg hQ h
  change D*((X*Y)/Q)+rho+high Q neg+cn+cb=high Q pos+cp at he
  have h' : D*((X*Y)/Q)+(rho+high Q neg+cn+cb)=high Q pos+cp:=by omega
  exact recover_residue D (2^l) ((X*Y)/Q) (high Q pos+cp)
    (rho+high Q neg+cn+cb) a h' (Nat.two_pow_pos l) ha

#print axioms highWindows_exact
#print axioms full_local_window
end ATG.G2668
