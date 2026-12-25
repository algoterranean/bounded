import PaperIPMMDepthReduction
import PaperISubpowerAvoidance

/-! Explicit integer calibration on an unbounded arithmetic progression
of t. Taking t divisible by a fixed denominator is enough for finite
avoidance; no floor loss, real logarithm, or independent asymptotic
probability assumption is used. -/
namespace PaperI.PMM
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000

def SmallAtScale (H : Nat→Nat) : Prop :=
  ∀ a e : Nat,0<a→∃ T,∀ t≥T,(H t+1)^e≤2^(t/a)

theorem polynomial_half (a r s : Nat) :
    ∃ U,∀ u≥U,∀ k≤a*u, 2*r^s*(s*k+1)^(r*s)≤2^(u/2) := by
  let C:=2*r^s*(3*s*a+1)^(r*s)
  obtain ⟨V,hV⟩:=ATG.OppositeModNetwork.eventually_coeff_pow C (r*s)
  refine ⟨2*V+4,fun u hu k hk=>?_⟩
  let w:=u/2
  have hw:1≤w:=by dsimp [w];omega
  have hwu:u≤3*w:=by dsimp [w];omega
  have hVw:V≤w:=by dsimp [w];omega
  have h1 : s*k+1≤(3*s*a+1)*w := by
    have h2:=Nat.mul_le_mul_left (s*a) hwu
    have h3:=Nat.mul_le_mul_left s hk
    calc
      _ ≤ s*(a*u)+1:=Nat.add_le_add_right h3 _
      _ ≤ (s*a)*(3*w)+w:=by rw [←Nat.mul_assoc];exact Nat.add_le_add h2 hw
      _ = _:=by ring
  calc
    _ ≤ 2*r^s*((3*s*a+1)*w)^(r*s):=Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 _)
    _ = C*w^(r*s):=by unfold C;rw [mul_pow];ring
    _ ≤ 2^w:=(hV _ hVw).le

theorem small_poly_combined (H : Nat→Nat) (hH:SmallAtScale H) (a r s : Nat) (ha:0<a) :
    ∃ U,∀ u≥U,∀ k≤a*u,2*( (H (a*u)+1)*r)^s*(s*k+1)^(r*s)≤2^u := by
  obtain ⟨U,hU⟩:=polynomial_half a r s
  obtain ⟨T,hT⟩:=hH (a*2) s (by positivity)
  refine ⟨max U T,fun u hu k hk=>?_⟩
  have htu:T≤a*u:= (le_max_right U T).trans (hu.trans (by simpa using Nat.mul_le_mul_right u ha))
  have hsmall:=hT (a*u) htu
  rw [Nat.mul_div_mul_left _ _ ha] at hsmall
  have hp:=hU u ((le_max_left U T).trans hu) k hk
  calc
    _ = (H (a*u)+1)^s*(2*r^s*(s*k+1)^(r*s)):=by rw [mul_pow];ring
    _ ≤ 2^(u/2)*2^(u/2):=Nat.mul_le_mul hsmall hp
    _ ≤ 2^u:=by rw [←pow_add];exact Nat.pow_le_pow_right (by decide) (by omega)

def stageS (a c : Nat) := 4*(a*c+3)

theorem calibrated_margin (H : Nat→Nat) (hH:SmallAtScale H) (a c r : Nat) (ha:0<a) (hr:0<r) :
    ∃ V,∀ v≥V,∀ k≤a*(4*(r+1)*v),∀ m≤2^(c*(a*(4*(r+1)*v))),
      let u:=4*(r+1)*v
      let n:=2^u
      let l:=2^v
      let s:=stageS a c
      0<l ∧ s≤l ∧ l≤n ∧ 2*(r*s)*(r*s)≤l ∧
        n*m*scaleNumerator k (H (a*u)+1) l r s<(n+1-s)^s := by
  let s:=stageS a c
  obtain ⟨U,hU⟩:=small_poly_combined H hH a r s ha
  refine ⟨max U (2*(r*s)*(r*s)+s+2),fun v hv k hk m hm=>?_⟩
  let u:=4*(r+1)*v
  let n:=2^u
  let l:=2^v
  have hv2:2≤v:=by omega
  have hvu:v≤u:=by dsimp [u];nlinarith
  have hu2:2≤u:=hv2.trans hvu
  have hUu:U≤u:=(le_max_left _ _).trans (hv.trans hvu)
  have hp:=hU u hUu k hk
  have hvbig:2*(r*s)*(r*s)+s+2≤v:=(le_max_right _ _).trans hv
  have hs2:s≤2^(u-1):=by
    have hh:u-1<2^(u-1):=Nat.lt_pow_self (by decide)
    omega
  have hsl:s≤l:=by
    have hh:v<2^v:=Nat.lt_pow_self (by decide)
    omega
  have hroom:2*(r*s)*(r*s)≤l:=by
    have hh:v<2^v:=Nat.lt_pow_self (by decide)
    omega
  have hsub:2^(u-1)≤n+1-s:=by
    have he:u-1+1=u:=by omega
    have he':n=2^(u-1)+2^(u-1):=by
      calc
        n = 2^(u-1+1):=by change 2^u=_;rw [he]
        _ = _:=by rw [pow_succ];omega
    omega
  have hlt : c*(a*u)+2*u+v*(r*s)+v*s < (u-1)*s := by
    have he : (c*(a*u)+2*u+v*(r*s)+v*s)+u = u*(2*(a*c+3)) := by
      dsimp [s,stageS,u];ring
    have he1 : c*(a*u)+2*u+v*(r*s)+v*s < u*(2*(a*c+3)) := by omega
    have he2 : u*(2*(a*c+3))≤(u-1)*s := by
      calc
        _ ≤ ((u-1)*2)*(2*(a*c+3)) := Nat.mul_le_mul_right _ (by omega)
        _ = _:=by dsimp [s,stageS];ring
    exact he1.trans_le he2
  refine ⟨Nat.pow_pos (by decide),hsl,Nat.pow_le_pow_right (by decide) hvu,hroom,?_⟩
  calc
    n*m*scaleNumerator k (H (a*u)+1) l r s =
      n*m*(2*((H (a*u)+1)*r)^s*(s*k+1)^(r*s))*l^(r*s)*l^s := by unfold scaleNumerator;ring
    _ ≤ 2^u*2^(c*(a*u))*2^u*l^(r*s)*l^s :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left n hm) hp) le_rfl) le_rfl
    _ = 2^(c*(a*u)+2*u+v*(r*s)+v*s) := by dsimp [l];rw [←pow_mul,←pow_mul,←pow_add,←pow_add,←pow_add,←pow_add]; congr 1;omega
    _ < 2^((u-1)*s) := Nat.pow_lt_pow_right (by decide) hlt
    _ = (2^(u-1))^s := by rw [pow_mul]
    _ ≤ _ := Nat.pow_le_pow_left hsub _

#print axioms polynomial_half
#print axioms small_poly_combined
#print axioms calibrated_margin
end
end PaperI.PMM
