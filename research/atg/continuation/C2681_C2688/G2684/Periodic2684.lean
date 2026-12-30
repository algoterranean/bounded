import Std
namespace ATG.G2684

def pack (B:Nat) : List Nat→Nat
  | [] => 0
  | a::as => a+B*pack B as

def carryAt (B:Nat) : List Nat→Nat→Nat→Nat
  | _,c,0 => c
  | [],c,_+1 => c
  | a::as,c,k+1 => carryAt B as ((a+c)/B) k

theorem carryBound (B A:Nat) (hB:0<B) (ds:List Nat) (c k:Nat)
    (hc:c≤A) (hd:∀ d∈ds,d≤A*(B-1)) :
    carryAt B ds c k≤A := by
  induction ds generalizing k c with
  | nil => cases k <;> exact hc
  | cons d ds ih =>
    cases k with
    | zero => exact hc
    | succ k =>
      simp only [carryAt]
      have h:=hd d (by simp)
      have hb:A*(B-1)+A=A*B:=by
        rw [←Nat.mul_succ]
        congr 1
        omega
      have hu:(d+c)/B≤A:=(Nat.div_le_iff_le_mul hB).mpr (by omega)
      exact ih _ _ hu (fun d hd' => hd d (by simp [hd']))

/-- Full radix quotient has exactly the propagated carry plus unprocessed
raw columns, including carries from arbitrarily many previous blocks. -/
theorem quotient_full (B:Nat) (hB:0<B) (ds:List Nat) (c k:Nat)
    (hk:k≤ds.length) :
    (c+pack B ds)/B^k=carryAt B ds c k+pack B (ds.drop k) := by
  induction ds generalizing k c with
  | nil =>
    simp at hk
    subst k
    simp [pack,carryAt]
  | cons d ds ih =>
    cases k with
    | zero => simp [carryAt]
    | succ k =>
      have hk':k≤ds.length:=by simpa using hk
      rw [Nat.pow_succ,Nat.mul_comm (B^k) B,←Nat.div_div_eq_div_mul]
      change ((c+(d+B*pack B ds))/B)/B^k=carryAt B ds ((d+c)/B) k+pack B (ds.drop k)
      have he:(c+(d+B*pack B ds))/B=(d+c)/B+pack B ds:=by
        rw [show c+(d+B*pack B ds)=(d+c)+B*pack B ds by omega,
          Nat.add_mul_div_left _ _ hB,Nat.add_comm]
      rw [he]
      exact ih _ _ hk'

theorem pair_window (u v a b c A t l:Nat)
    (h:u+v≤A) (hc:c≤A) :
    ∃ eta≤A,((u*a+v*b+c)/2^t)%2^l=
      ((u*((a/2^t)%2^l)+v*((b/2^t)%2^l)+eta)%2^l) := by
  let Q:=2^t
  let M:=2^l
  let eta:=(u*(a%Q)+v*(b%Q)+c)/Q
  have hQ:0<Q:=Nat.two_pow_pos t
  have ha:u*(a%Q)≤u*(Q-1):=Nat.mul_le_mul_left _ (by have :=Nat.mod_lt a hQ;omega)
  have hb:v*(b%Q)≤v*(Q-1):=Nat.mul_le_mul_left _ (by have :=Nat.mod_lt b hQ;omega)
  have hh: u*(Q-1)+v*(Q-1)≤A*(Q-1):=by
    rw [←Nat.add_mul];exact Nat.mul_le_mul_right _ h
  have heq:A*(Q-1)+A=A*Q:=by
    rw [←Nat.mul_succ];congr 1;omega
  have heta:eta≤A:=(Nat.div_le_iff_le_mul hQ).mpr (by omega)
  refine ⟨eta,heta,?_⟩
  have eqa:a=Q*(a/Q)+a%Q:=by have :=Nat.mod_add_div a Q;omega
  have eqb:b=Q*(b/Q)+b%Q:=by have :=Nat.mod_add_div b Q;omega
  have he:u*a+v*b+c=(u*(a%Q)+v*(b%Q)+c)+Q*(u*(a/Q)+v*(b/Q)):=by
    calc
      u*a+v*b+c=u*(Q*(a/Q)+a%Q)+v*(Q*(b/Q)+b%Q)+c:=by rw [←eqa,←eqb]
      _=_:=by simp only [Nat.mul_add];ac_rfl
  change ((u*a+v*b+c)/Q)%M=((u*((a/Q)%M)+v*((b/Q)%M)+eta)%M)
  rw [he,Nat.add_mul_div_left _ _ hQ]
  change ((eta+(u*(a/Q)+v*(b/Q)))%M)=_
  rw [Nat.add_comm eta (u*(a/Q)+v*(b/Q))]
  rw [Nat.add_mod (u*(a/Q)+v*(b/Q)) eta M,
      Nat.add_mod (u*((a/Q)%M)+v*((b/Q)%M)) eta M,
      Nat.add_mod (u*(a/Q)) (v*(b/Q)) M,
      Nat.add_mod (u*((a/Q)%M)) (v*((b/Q)%M)) M,
      Nat.mul_mod_mod,Nat.mul_mod_mod]

/-- In a larger packed word, upper radix blocks do not affect a window
strictly contained in the current radix block. -/
theorem upper_irrelevant (a higher p t l:Nat) (h:t+l≤p) :
    ((a+2^p*higher)/2^t)%2^l=(a/2^t)%2^l := by
  have ep:2^p=2^t*(2^l*2^(p-t-l)):=by
    rw [←Nat.pow_add,←Nat.pow_add];congr 1;omega
  rw [ep,Nat.mul_assoc,Nat.add_mul_div_left _ _ (Nat.two_pow_pos t),
      Nat.mul_assoc]
  rw [Nat.add_mul_mod_self_left]

theorem periodic_local (ds:List Nat) (p A c k lo hi u v t l:Nat)
    (hc:c≤A) (hd:∀ d∈ds,d≤A*(2^p-1)) (hk:k<ds.length)
    (hu:u+v≤A) (hraw:ds[k]=u*lo+v*hi) (hw:t+l≤p) :
    ∃ eta≤A,((c+pack (2^p) ds)/2^(p*k+t))%2^l =
       (u*((lo/2^t)%2^l)+v*((hi/2^t)%2^l)+eta)%2^l := by
  rw [Nat.pow_add,Nat.pow_mul,←Nat.div_div_eq_div_mul,
      quotient_full (2^p) (Nat.two_pow_pos p) ds c k (by omega)]
  rw [List.drop_eq_getElem_cons hk]
  simp only [pack]
  rw [←Nat.add_assoc, hraw,upper_irrelevant _ _ _ _ _ hw]
  have hcb:=carryBound (2^p) A (Nat.two_pow_pos p) ds c k hc hd
  simpa only [Nat.add_comm (carryAt (2^p) ds c k)] using
    pair_window u v lo hi (carryAt (2^p) ds c k) A t l hu hcb

#print axioms carryBound
#print axioms quotient_full
#print axioms pair_window
#print axioms upper_irrelevant
#print axioms periodic_local
end ATG.G2684
