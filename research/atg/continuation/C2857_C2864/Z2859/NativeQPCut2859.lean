import QPCut2859
import HardFamily2859
import Mathlib.Data.Nat.Log
namespace Z2859
open Filter Set ATG.PaperII

def heightWord (z:Word):Nat:=Nat.log2 (z.length+2)+2

theorem height_mono (a b:Word)(h:a.length≤b.length):
    heightWord a≤heightWord b:=by
  unfold heightWord
  rw [Nat.log2_eq_log_two,Nat.log2_eq_log_two]
  exact Nat.add_le_add_right (Nat.log_mono_right (by omega)) _

theorem proof_height_lower (z:Word)(a:Nat)(h:2^a≤z.length):a≤heightWord z:=by
  unfold heightWord
  rw [Nat.log2_eq_log_two]
  have hp:2^a≤z.length+2:=by omega
  exact Nat.le_trans (Nat.le_log_of_pow_le (by decide) hp) (by omega)

theorem hard_exp_omit (P:Checker)(G:Nat→Word)(U:Ultrafilter Nat)(a:Nat→Nat)(k:Nat)
    (hard:{m|∀z,P (G m) z=true→2^(a m)≤z.length}∈U)
    (large:{m|m<(a m)^k}∈U)
    (z:Nat→Word)(hz:QPCut heightWord U z):
    {m|P (G m) (z m)=true}∉U:=by
  apply qp_failure heightWord U (fun m q=>P (G m) q=true) k _ z hz
  refine mem_of_superset (inter_mem hard large) ?_
  intro m hm q hq yes
  have h:=proof_height_lower q (a m) (hm.1 q yes)
  have hpow:=Nat.pow_le_pow_left h k
  have hlt:m<(a m)^k:=hm.2
  omega

theorem hard_family_cut (P:Checker)(G:Nat→Word)(U:Ultrafilter Nat)(a:Nat→Nat)(k:Nat)
    (hG:QPCut heightWord U G)
    (hproof:QPCut heightWord U namedProof)
    (hard:{m|∀z,P (G m) z=true→2^(a m)≤z.length}∈U)
    (large:{m|m<(a m)^k}∈U):
    (QPCut heightWord U G∧∃p,QPCut heightWord U p∧
      {m|familyChecker P G (G m) (p m)=true}∈U) ∧
    (∀q,QPCut heightWord U q→{m|P (G m) (q m)=true}∉U):=by
  refine ⟨⟨hG,⟨namedProof,hproof,?_⟩⟩,?_⟩
  · convert (Filter.univ_mem : (Set.univ : Set Nat)∈(U:Filter Nat)) using 1
    ext m
    simp [family_accept]
  · exact hard_exp_omit P G U a k hard large

#print axioms height_mono
#print axioms proof_height_lower
#print axioms hard_exp_omit
#print axioms hard_family_cut
end Z2859
