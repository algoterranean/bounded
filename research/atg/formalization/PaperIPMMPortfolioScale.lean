import PaperIPMMPortfolioUniform

namespace PaperI.PMM
open PaperI.HardNative ATG.CoordinateResourcePrograms
open ATG.GuardedAdviceEncoding ATG.GuardedAdviceEnumerate
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000

theorem joinedPoly_growth : Growth joinedPoly := by
  have hx : Growth (fun n=>n):=⟨1,fun n=>by simp⟩
  have hq:=growth_mul hx hx
  have hp:=growth_add hx (growth_const 1)
  have hcode:=growth_add (growth_add (growth_add hq (growth_const 1))
    (growth_mul (growth_mul hq (growth_const 36)) (growth_add hq (growth_const 14)))) (growth_const 1)
  have hcount:=growth_add (growth_add (growth_add hp (growth_mul (growth_mul hp hx) hx)) (growth_const 1)) (growth_mul (growth_mul hx hx) hx)
  have hsize:=growth_add (growth_const 6) (growth_mul growth_base
    (growth_add (growth_mul (growth_const 3) (growth_mul hp hx)) (growth_const 6)))
  exact growth_add (growth_add hcode (growth_mul hcount hsize)) (growth_const 1)

theorem joinedLength_exp : ∃ a,∀ t≥3,joinedLength t≤2^(a*t) := by
  obtain ⟨d,hd⟩:=joinedPoly_growth
  refine ⟨2*d,fun t ht=>?_⟩
  have hpos:0<widthN t:=Nat.pow_pos (by decide : 0<2)
  have h:=joined_bound t ht (fun _ _=>0) (fun _ _ _ _=>hpos)
  have h2:2^t+2≤2^(2*t):=by
    have hp : 2≤2^t:=Nat.pow_le_pow_right (by decide : 0<2) (show 1≤t by omega)
    rw [Nat.mul_comm 2 t,pow_mul,pow_two]
    nlinarith
  calc
    _≤joinedPoly (widthN t):=h
    _≤(widthN t+2)^d:=hd _
    _≤(2^(2*t))^d:=Nat.pow_le_pow_left h2 _
    _=2^(2*d*t):=by rw [←pow_mul];congr 1;ring

theorem portfolio_scale (a : Nat) (hA:∀ t≥3,joinedLength t≤2^(a*t)) (c K : Nat) :
    ∃ b V,∀ t≥V,
      packSize (joinedLength t) K≤2^((a+2)*t)+2 ∧
      portfolioCount c K (joinedLength t)≤2^(b*t) ∧
      2^((a+2)*t)+2≤2^(b*t) := by
  let b:=max ((a+1)*K+1) (a+3)
  refine ⟨b,max (max (26*K+4) c) 30,fun t ht=>?_⟩
  have ht3:3≤t:=by omega
  have hlen:=hA t ht3
  let n:=2^(a*t)
  have hn:0<n:=Nat.pow_pos (by decide : 0<2)
  have h26:26≤2^t:=by have h:=Nat.lt_pow_self (a:=2) (n:=t) (by decide : 1<2);omega
  have hc:c≤2^t:=by have h:=Nat.lt_pow_self (a:=2) (n:=t) (by decide : 1<2);omega
  have hK:26*K+4≤2^t:=by have h:=Nat.lt_pow_self (a:=2) (n:=t) (by decide : 1<2);omega
  have hwidth:adviceWidth (joinedLength t)≤2^((a+1)*t):=by
    unfold adviceWidth T
    calc
      _ ≤ 26*n:=by dsimp [n] at *;nlinarith
      _ ≤ 2^t*n:=Nat.mul_le_mul_right _ h26
      _ = _:=by unfold n;rw [←pow_add];congr 1;ring
  have hpack:packSize (joinedLength t) K≤2^((a+1)*t):=by
    unfold packSize start adviceWidth T
    calc
      _ ≤ (26*K+4)*n:=by dsimp [n] at *; nlinarith [Nat.mul_le_mul_left K hlen]
      _ ≤ 2^t*n:=Nat.mul_le_mul_right _ hK
      _ = _:=by unfold n;rw [←pow_add];congr 1;ring
  have htotal:portfolioCount c K (joinedLength t)≤2^(((a+1)*K+1)*t):=by
    unfold portfolioCount choiceCount
    calc
      _ ≤ 2^t*(2^((a+1)*t))^K:=Nat.mul_le_mul hc (Nat.pow_le_pow_left hwidth _)
      _ = _:=by rw [←pow_mul,←pow_add];congr 1;ring
  have hhost:2^((a+2)*t)+2≤2^((a+3)*t):=by
    have h2:2≤2^t:=Nat.pow_le_pow_right (by decide : 0<2) (show 1≤t by omega)
    have h1:2≤2^((a+2)*t):=Nat.pow_le_pow_right (by decide : 0<2) (show 1≤(a+2)*t by nlinarith)
    rw [show (a+3)*t=(a+2)*t+t by ring,pow_add]
    nlinarith
  have hpack' : 2^((a+1)*t)≤2^((a+2)*t):=
    Nat.pow_le_pow_right (by decide : 0<2) (show (a+1)*t≤(a+2)*t by nlinarith)
  exact ⟨hpack.trans (hpack'.trans (Nat.le_add_right _ _)),
    htotal.trans (Nat.pow_le_pow_right (by decide : 0<2) (Nat.mul_le_mul_right _ (le_max_left _ _))),
    hhost.trans (Nat.pow_le_pow_right (by decide : 0<2) (Nat.mul_le_mul_right _ (le_max_right _ _)))⟩

#print axioms joinedPoly_growth
#print axioms joinedLength_exp
#print axioms portfolio_scale
end
end PaperI.PMM
