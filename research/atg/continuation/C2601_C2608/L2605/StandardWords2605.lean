import GuardedTruth2597
import NativeExec2605
namespace ATG.PAResearch.L2605
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2541 ATG.PAResearch.L2549 ATG.PAResearch.L2581 ATG.PAResearch.L2589 ATG.PAResearch.L2597
open Arithmetic (feval)
local notation "S" => StandardNat
local notation "P" => StandardNat_PA
local notation "C0" => core_of_literal_PA S P
local notation "E" => expanded S C0
local notation "H" => expanded_base S C0
local notation "Q" => expanded_half S C0
local notation "G" => actualWordGraphs E H (expanded_beta S C0) (expanded_induction S C0) Q (expanded_length_laws S C0)
local notation "M" => actual_PA_words S P

theorem half_std (z:Nat):(Q).half z=z/2 := by
  apply Eq.symm
  apply ((Q).graph z (z/2)).mp
  change leP S (2*(z/2)) z∧ltP S z (2*(z/2)+2)
  rw [std_le,std_lt]
  constructor
  · omega
  · omega

theorem rem_std (z b:Nat) (hb:0<b):(E).rem z b=z%b := by
  apply Eq.symm
  apply ((H).remainder z b (z%b) ((std_lt 0 b).mpr hb)).mp
  change (∃q:Nat,z=b*q+z%b)∧ltP S (z%b) b
  refine ⟨⟨z/b,?_⟩,(std_lt _ _).mpr (Nat.mod_lt _ hb)⟩
  exact (Nat.div_add_mod z b).symm

theorem div_std (z i y:Nat):
    divRel E Q z i y↔y=z/(2^i) := by
  induction i generalizing y with
  | zero=>
    rw [show (2:Nat)^0=1 from rfl,Nat.div_one]
    exact div_at_zero S P z y
  | succ i ih=>
    rw [show (2:Nat)^(i+1)=2^i*2 from Nat.pow_succ _ _,←Nat.div_div_eq_div_mul]
    constructor
    · intro h
      obtain ⟨x,hx,hy⟩:=(div_at_succ S P z i y).mp h
      rw [hy,half_std,(ih x).mp hx]
    · intro h
      exact (div_at_succ S P z i y).mpr ⟨z/(2^i),(ih _).mpr rfl,by rw [half_std];exact h⟩

theorem power_std (b k y:Nat):PowGraph S P b k y↔y=b^k := by
  induction k generalizing y with
  | zero=>
    constructor
    · intro h;exact power_zero_graph S P _ _ h
    · intro h
      obtain ⟨u,hu,_⟩:=pow_graph_total_unique S P b (0:Nat)
      have hu':u=(1:Nat):=power_zero_graph S P _ _ hu
      rw [hu'] at hu
      rw [h];exact hu
  | succ k ih=>
    constructor
    · intro h
      obtain ⟨u,hu,hy⟩:=power_next_graph S P b k y h
      rw [hy,(ih u).mp hu]
      change b*b^k=b^(k+1)
      rw [Nat.pow_succ,Nat.mul_comm]
    · intro h
      obtain ⟨u,hu,_⟩:=pow_graph_total_unique S P b (k+1)
      obtain ⟨v,hv,heu⟩:=power_next_graph S P b k u hu
      rw [(ih v).mp hv] at heu
      have he:u=y:=by
        change u=b*b^k at heu
        rw [heu,h,Nat.pow_succ,Nat.mul_comm]
      exact he▸hu

theorem nat_length_rel (z:Nat):LengthRel E Q z (lenNat z) := by
  unfold lenNat
  by_cases hz:z=0
  · rw [if_pos hz];exact Or.inl ⟨hz,rfl⟩
  · rw [if_neg hz]
    refine Or.inr ⟨z.log2,rfl,(div_std z _ _).mpr ?_⟩
    change 1=z/(2^z.log2)
    apply Eq.symm
    apply Nat.div_eq_of_lt_le
    · simpa using Nat.log2_self_le hz
    · have h:=Nat.lt_log2_self (n:=z)
      rw [Nat.pow_succ] at h
      omega

theorem length_std (z:Nat):(M).length z=lenNat z:=by
  have h:=(G).len_exact z (lenNat z)
  exact ((h).mp (nat_length_rel z)).symm

theorem bit_std (z i:Nat):(M).bit i z↔bitNat z i=true:=by
  change BitRel E Q z i↔_
  unfold BitRel bitNat
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨y,hy,hm⟩
    rw [(div_std z i y).mp hy,rem_std _ _ (by decide)] at hm
    exact hm
  · intro h
    refine ⟨z/(2^i),(div_std z i _).mpr rfl,?_⟩
    rw [rem_std _ _ (by decide)];exact h

#print axioms half_std
#print axioms rem_std
#print axioms div_std
#print axioms power_std
#print axioms length_std
#print axioms bit_std
end ATG.PAResearch.L2605
