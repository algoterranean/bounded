import FivePowerDegree
import Mathlib.Data.Fin.Basic

/-! General homogeneous power-chain reduction, for arbitrary field and
degree. The n+1 actual projective coordinates are indexed by Fin (n+1).
No finite-field irreducibility premise is needed for normalization. -/
namespace ATG.PaperIVPowerChain1087
variable {K : Type*} [Field K]

def Chain (n d:Nat) (a t:K) (x:Fin (n+1)→K):Prop :=
  (t≠0 ∨ ∃ i,x i≠0) ∧
  (∀ i:Fin n, x i.succ * t^(d-1) = x i.castSucc ^ d) ∧
  x (Fin.last n)^d = a*t^d

def Affine (n d:Nat)(a:K)(y:Fin (n+1)→K):Prop :=
  (∀ i:Fin n, y i.succ=y i.castSucc^d) ∧ y (Fin.last n)^d=a

theorem chain_chart_nonzero (n d:Nat)(a t:K)(x:Fin (n+1)→K)(hd:2≤d)
    (h:Chain n d a t x):t≠0 :=by
  intro ht
  obtain ⟨hNZ,hr,hl⟩:=h
  have hd0:d≠0:=by omega
  have hd1:d-1≠0:=by omega
  have hzero (i:Fin (n+1)):x i=0:=by
    by_cases hi:i.val<n
    · let j:Fin n:=⟨i.val,hi⟩
      have he:j.castSucc=i:=Fin.ext rfl
      have hh:=hr j
      rw [he,ht,zero_pow hd1, mul_zero] at hh
      by_contra hn
      exact (pow_ne_zero _ hn) hh.symm
    · have he:i=Fin.last n:=Fin.ext (by simp;omega)
      rw [he]
      rw [ht,zero_pow hd0,mul_zero] at hl
      by_contra hn
      exact (pow_ne_zero _ hn) hl
  rcases hNZ with hn|⟨i,hi⟩
  · exact hn ht
  · exact hi (hzero i)

theorem chain_affine (n d:Nat)(a t:K)(x:Fin (n+1)→K)(hd:2≤d)
    (h:Chain n d a t x):Affine n d a (fun i=>x i/t) :=by
  have ht:=chain_chart_nonzero n d a t x hd h
  obtain ⟨_,hr,hl⟩:=h
  refine ⟨?_,?_⟩
  · intro i
    rw [div_pow]
    apply (div_eq_div_iff ht (pow_ne_zero _ ht)).mpr
    calc
      x i.succ * t^d = (x i.succ * t^(d-1))*t :=by
        rw [mul_assoc,←pow_succ,show d-1+1=d by omega]
      _ = x i.castSucc^d*t :=by rw [hr i]
  · rw [div_pow]
    exact (div_eq_iff (pow_ne_zero _ ht)).mpr hl

theorem affine_chain_one (n d:Nat)(a:K)(y:Fin (n+1)→K)(h:Affine n d a y):
    Chain n d a 1 y :=by
  refine ⟨Or.inl one_ne_zero,?_,?_⟩
  · intro i
    simpa using h.1 i
  · simpa using h.2

theorem affine_power (n d:Nat)(a:K)(y:Fin (n+1)→K)(h:Affine n d a y)(i:Fin (n+1)):
    y i=(y 0)^(d^i.val) :=by
  induction i using Fin.induction with
  | zero=>simp
  | succ i ih =>
    have hh:=h.1 i
    rw [hh,ih,Fin.val_castSucc,Fin.val_succ,←pow_mul,pow_succ]

theorem affine_root (n d:Nat)(a:K)(y:Fin (n+1)→K)(h:Affine n d a y):
    (y 0)^(d^(n+1))=a :=by
  have he:=affine_power n d a y h (Fin.last n)
  have hh:=h.2
  rw [he,←pow_mul,←pow_succ] at hh
  exact hh

theorem root_affine (n d:Nat)(a b:K)(h:b^(d^(n+1))=a):
    Affine n d a (fun i=>b^(d^i.val)) :=by
  refine ⟨?_,?_⟩
  · intro i
    simp only [Fin.val_succ,Fin.val_castSucc,←pow_mul,pow_succ]
  · simpa only [Fin.val_last,←pow_mul,←pow_succ] using h

def Root (n d:Nat)(a:K):Type _ := {b:K // b^(d^(n+1))=a}
def Point (n d:Nat)(a:K):Type _ := {y:Fin (n+1)→K // Affine n d a y}

def rootPointEquiv (n d:Nat)(a:K):Root n d a ≃ Point n d a where
  toFun b:=⟨fun i=>b.val^(d^i.val), root_affine n d a b.val b.property⟩
  invFun y:=⟨y.val 0,affine_root n d a y.val y.property⟩
  left_inv b:=by apply Subtype.ext; simp
  right_inv y:=by
    apply Subtype.ext
    funext i
    exact (affine_power n d a y.val y.property i).symm

theorem affine_nonzero (n d:Nat)(a:K)(y:Fin (n+1)→K)(ha:a≠0)(hd:d≠0)
    (h:Affine n d a y)(i:Fin (n+1)):y i≠0 :=by
  have h0:y 0≠0:=by
    intro hz
    have hh:=affine_root n d a y h
    rw [hz,zero_pow (pow_ne_zero _ hd)] at hh
    exact ha hh.symm
  rw [affine_power n d a y h i]
  exact pow_ne_zero _ h0

#print axioms chain_chart_nonzero
#print axioms chain_affine
#print axioms rootPointEquiv
end ATG.PaperIVPowerChain1087
