import Scan2612
import Length2604
namespace ATG.G2612
open ATG.G2604 (ell ell_le_iff)
def capOrbit (C : Nat) (x : Nat) : Nat→Nat
  | 0 => x
  | h+1 => capOrbit C (clip C (E x)) h
theorem capOrbit_exact (C x h : Nat) :
    capOrbit C (clip C x) h=clip C (orb x h) := by
  induction h generalizing x with
  | zero => rfl
  | succ h ih =>
    simp only [capOrbit,orb]
    rw [clip_E]
    exact ih _
def limit (C r : Nat) := ell C+r+2
theorem saturation_of_count (C r x n : Nat) (h:limit C r≤n) :
    C≤orb x (n-r) := by
  have hh : ell C+1≤n-r:=by unfold limit at h;omega
  have hp:=orbit_power_lower x (ell C)
  have hc := (ell_le_iff C (ell C)).mp (by omega)
  exact Nat.le_trans (Nat.le_of_lt hc) (Nat.le_trans hp (orb_mono_count x _ _ hh))
theorem level_saturation (C r k x : Nat) (h:limit C r≤k) :
    C≤Q r k x := by
  unfold Q
  apply saturation_of_count
  have hk : k≤2^k := Nat.le_of_lt (E_gt k)
  exact Nat.le_trans h (Nat.le_trans hk (trace_count_bound k x))
def qClip (C r k x : Nat) : Nat :=
  let L:=limit C r
  if C≤x then C else
  if L≤k then C else
  match scan L k (clip L x) L with
  | none => C
  | some a => capOrbit C (clip C x) (a.2-r)
theorem qClip_exact (C r k x : Nat) :
    qClip C r (clip (limit C r) k) (clip (max C (limit C r)) x) = clip C (Q r k x) := by
  unfold qClip
  by_cases hx : C≤x
  · have hxx : C≤clip (max C (limit C r)) x:=Nat.le_min.mpr ⟨Nat.le_max_left ..,hx⟩
    rw [if_pos hxx]
    have hh := Nat.le_trans hx (orb_ge x ((trace k x).2-r))
    exact (Nat.min_eq_left hh).symm
  · have hxc : clip (max C (limit C r)) x=x:=Nat.min_eq_right (by omega)
    rw [hxc,if_neg hx]
    by_cases hk : limit C r≤k
    · rw [show clip (limit C r) k=limit C r by exact Nat.min_eq_left hk,if_pos (Nat.le_refl _)]
      exact (Nat.min_eq_left (level_saturation C r k x hk)).symm
    · have hkc : clip (limit C r) k=k := Nat.min_eq_right (by omega)
      rw [hkc,if_neg hk]
      rw [scan_exact _ _ _ _ (Nat.le_refl _)]
      unfold report
      by_cases hs : (trace k x).2<limit C r
      · simp only [if_pos hs]
        exact capOrbit_exact C x _
      · simp only [if_neg hs]
        exact (Nat.min_eq_left (saturation_of_count C r x _ (by omega))).symm
def towerClip (C r h x : Nat) : Nat :=
  if C≤x then C else
  if limit C r≤h then C else
  capOrbit C (clip C x) (h-r)
theorem towerClip_exact (C r h x : Nat) :
    towerClip C r (clip (limit C r) h) (clip C x) = clip C (towerPeel r h x) := by
  unfold towerClip towerPeel
  by_cases hx : C≤x
  · rw [show clip C x=C by exact Nat.min_eq_left hx,if_pos (Nat.le_refl _)]
    exact (Nat.min_eq_left (Nat.le_trans hx (orb_ge x _))).symm
  · have hxc : clip C x=x:=Nat.min_eq_right (by omega)
    rw [hxc,if_neg hx]
    by_cases hh:limit C r≤h
    · rw [show clip (limit C r) h=limit C r by exact Nat.min_eq_left hh,if_pos (Nat.le_refl _)]
      exact (Nat.min_eq_left (saturation_of_count C r x _ hh)).symm
    · rw [show clip (limit C r) h=h by exact Nat.min_eq_right (by omega),if_neg hh]
      exact capOrbit_exact C x _
#print axioms capOrbit_exact
#print axioms saturation_of_count
#print axioms qClip_exact
#print axioms towerClip_exact
end ATG.G2612
