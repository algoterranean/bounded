import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
namespace Z2859
open Filter Set
variable {W:Type}(height:W→Nat)(U:Ultrafilter Nat)

-- All fixed powers of logarithmic length are bounded by the nonstandard
-- generator index. This is an intersection cut, not an external degree.
def QPCut (z:Nat→W):Prop :=
  ∀k:Nat,{m|height (z m)^k≤m}∈U

theorem qp_downward {a b:Nat→W}(hb:QPCut height U b)
    (hle:{m|height (a m)≤height (b m)}∈U):QPCut height U a:=by
  intro k
  exact mem_of_superset (inter_mem hle (hb k))
    (fun m hm=>Nat.le_trans (Nat.pow_le_pow_left hm.1 k) hm.2)

-- Fixed quasipolynomial-time function symbols with log-size growth
-- height(out)≤max(height(x),height(y))^d, or on a large set. Constant
-- overhead handled by height≥2 and increasing d.
theorem qp_binary {x y out:Nat→W}(hx:QPCut height U x)(hy:QPCut height U y)
    (d:Nat)(growth:{m|height (out m)≤(max (height (x m)) (height (y m)))^d}∈U):
    QPCut height U out:=by
  intro k
  refine mem_of_superset (inter_mem growth (inter_mem (hx (d*k)) (hy (d*k)))) ?_
  intro m hm
  have hmax:(max (height (x m)) (height (y m)))^(d*k)≤m:=by
    rcases le_total (height (x m)) (height (y m)) with h|h
    · rw [max_eq_right h];exact hm.2.2
    · rw [max_eq_left h];exact hm.2.1
  calc
    height (out m)^k≤((max (height (x m)) (height (y m)))^d)^k:=
      Nat.pow_le_pow_left hm.1 k
    _=(max (height (x m)) (height (y m)))^(d*k):=(Nat.pow_mul _ _ _).symm
    _≤m:=hmax

theorem qp_constant (w:W)(hU:(U:Filter Nat)≤atTop):QPCut height U (fun _=>w):=by
  intro k
  exact hU (mem_atTop_sets.mpr ⟨height w ^ k,fun _ h=>h⟩)

-- Hardness measured by a fixed positive power of logarithmic length.
-- No optimizers or proof-search assumptions in the kernel.
theorem qp_failure (Accept:Nat→W→Prop)(k:Nat)
    (hard:{m|∀q,height q^k≤m→¬Accept m q}∈U)
    (z:Nat→W)(hz:QPCut height U z):
    {m|Accept m (z m)}∉U:=by
  have hn:({m|Accept m (z m)}:Set Nat)ᶜ∈U:=
    mem_of_superset (inter_mem hard (hz k)) (fun m hm=>hm.1 (z m) hm.2)
  exact Ultrafilter.compl_mem_iff_notMem.mp hn

theorem qp_transfer_failure {F p:Nat→W}
    (P Q:W→W→Prop)(hF:QPCut height U F)(hp:QPCut height U p)
    (hP:{m|P (F m) (p m)}∈U)(k:Nat)
    (hard:{m|∀z,height z^k≤m→¬Q (F m) z}∈U):
    (QPCut height U F ∧ ∃p,QPCut height U p∧{m|P (F m) (p m)}∈U)∧
      (∀q,QPCut height U q→{m|Q (F m) (q m)}∉U):=by
  exact ⟨⟨hF,⟨p,hp,hP⟩⟩,fun q hq=>qp_failure height U (fun m z=>Q (F m) z) k hard q hq⟩

#print axioms qp_downward
#print axioms qp_binary
#print axioms qp_constant
#print axioms qp_failure
#print axioms qp_transfer_failure
end Z2859
