import BitArith2642
namespace D2642

theorem successor_shape (y:Nat):
    ∃ upper k,y=upper*2^(k+1)+(2^k-1):=by
  induction y using Nat.strongRecOn with
  | ind y ih =>
    rcases Nat.mod_two_eq_zero_or_one y with h|h
    · refine ⟨y/2,0,?_⟩
      have hd:=Nat.mod_add_div y 2
      simp;omega
    · have hy:y/2<y:=by omega
      obtain ⟨u,k,hu⟩:=ih (y/2) hy
      refine ⟨u,k+1,?_⟩
      have hd:=Nat.mod_add_div y 2
      have hp:0<2^k:=Nat.two_pow_pos _
      calc
        y=2*(y/2)+1:=by omega
        _=2*(u*2^(k+1)+(2^k-1))+1:=by rw [hu]
        _=u*2^((k+1)+1)+(2^(k+1)-1):=by
          rw [Nat.pow_succ 2 (k+1), show u*(2^(k+1)*2)=2*(u*2^(k+1)) by ac_rfl]
          have hh:=Nat.pow_succ 2 k
          omega

-- Every eligible successor has a carry boundary inside the paid
-- table width. This establishes the interval characteristic without
-- assuming a carry-shape predicate at the proof-source interface.
theorem eligible_successor_interval (y M:Nat)(h:y+1<2^M):
    ∃ k<M,∀ i,(y+1).testBit i=if i<k+1 then !(y.testBit i) else y.testBit i:=by
  obtain ⟨u,k,hy⟩:=successor_shape y
  have hp:=Nat.two_pow_pos k
  have hk:2^k≤y+1:=by rw [hy];omega
  have hlt:k<M:=by
    by_cases hm:k<M
    · exact hm
    · have hb:2^M≤2^k:=Nat.pow_le_pow_right (by decide) (by omega)
      omega
  refine ⟨k,hlt,?_⟩
  intro i
  rw [hy]
  exact successor_toggle u k i

#print axioms successor_shape
#print axioms eligible_successor_interval
end D2642
