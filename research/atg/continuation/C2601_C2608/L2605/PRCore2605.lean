import Mathlib.Computability.Primrec
namespace ATG.PAResearch.L2605
open Primrec
set_option maxHeartbeats 800000

theorem nat_pow_PR : Primrec₂ ((·^·):Nat→Nat→Nat) :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

theorem log2_PR : Primrec Nat.log2 := by
  let h:Nat→Nat:=fun z=>Nat.findGreatest (fun i=>2^i≤z) z
  have hh:Primrec h:=nat_findGreatest Primrec.id
    (nat_le.comp (nat_pow_PR.comp (const 2) snd) fst)
  apply hh.of_eq
  intro z
  by_cases hz:z=0
  · subst z;rfl
  · apply Nat.le_antisymm
    · exact (Nat.le_log2 hz).mpr (Nat.findGreatest_spec (P:=fun i=>2^i≤z) (Nat.zero_le z) (show 2^0≤z from Nat.one_le_iff_ne_zero.mpr hz))
    · exact Nat.le_findGreatest (Nat.log2_le_self z) (Nat.log2_self_le hz)

theorem length_PR : Primrec (fun z:Nat=>if z=0 then 0 else z.log2+1) :=
  Primrec.ite (Primrec.eq.comp Primrec.id (const 0)) (const 0) (Primrec.succ.comp log2_PR)

theorem bit_PR : Primrec₂ (fun z i:Nat=>decide ((z/(2^i))%2=1)) :=
  (Primrec.eq.comp
      (nat_mod.comp (nat_div.comp fst (nat_pow_PR.comp (const 2) snd)) (const 2))
      (const 1)).decide

theorem bounded_any_PR {α:Type} [Primcodable α] {b:α→Nat} {g:α×Nat→Bool}
    (hb:Primrec b) (hg:Primrec g):
    Primrec (fun a=>(List.range (b a)).any (fun i=>g (a,i))) := by
  have hr:PrimrecRel (fun i:Nat=>fun a:α=>g (a,i)=true) :=
    Primrec.eq.comp (hg.comp (Primrec.pair snd fst)) (const true)
  have he:=hr.exists_mem_list.comp (list_range.comp hb) Primrec.id
  refine he.decide.of_eq (fun a=>?_ )
  apply Bool.eq_iff_iff.mpr
  simp [List.any_eq_true]

theorem bounded_all_PR {α:Type} [Primcodable α] {b:α→Nat} {g:α×Nat→Bool}
    (hb:Primrec b) (hg:Primrec g):
    Primrec (fun a=>(List.range (b a)).all (fun i=>g (a,i))) := by
  have hr:PrimrecRel (fun i:Nat=>fun a:α=>g (a,i)=true) :=
    Primrec.eq.comp (hg.comp (Primrec.pair snd fst)) (const true)
  have he:=hr.forall_mem_list.comp (list_range.comp hb) Primrec.id
  refine he.decide.of_eq (fun a=>?_ )
  apply Bool.eq_iff_iff.mpr
  simp [List.all_eq_true]

#print axioms nat_pow_PR
#print axioms log2_PR
#print axioms length_PR
#print axioms bit_PR
#print axioms bounded_any_PR
#print axioms bounded_all_PR
end ATG.PAResearch.L2605
