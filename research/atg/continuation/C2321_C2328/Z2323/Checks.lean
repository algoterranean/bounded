import Init
namespace Z2323

def pass (yes valid chall : Bool) := if yes then valid else !chall

theorem recovered_no_impossible (valid recovered : Bool)
    (sound : valid = true → recovered = true) (h : recovered=false) :
    valid=false := by
  cases valid <;> simp_all

theorem actual_prefix_recovery (yes valid chall hit : Bool)
    (sound : yes=true → valid=true)
    (recover : chall=true → hit=true)
    (choice : hit=true → yes=true) : pass yes valid chall = true := by
  cases yes <;> cases valid <;> cases chall <;> cases hit <;> simp_all [pass]

theorem same_no_projection {A B : Type} (pref forecast : A)
    (observed : A) (h : observed=pref) (g : pref=forecast)
    (W : A → B) : W observed = W forecast := by rw [h,g]

theorem packed_trace_stride (q n T : Nat) :
    (q+2)+(n+2)+5*(T+1)+10*(T+1) = q+2+n+2+15*(T+1) := by omega

theorem prefix_row_address (h t T : Nat) (ht : t≤h) (hT : h<T) :
    t<T+1 := by omega

theorem bit_frame_length (L : Nat) : L+1+L=2*L+1 := by omega

theorem no_future_row (t h : Nat) (ht : h<t) : ¬ t≤h := by omega

#print axioms recovered_no_impossible
#print axioms actual_prefix_recovery
#print axioms same_no_projection
#print axioms packed_trace_stride
#print axioms prefix_row_address
#print axioms bit_frame_length
#print axioms no_future_row
end Z2323
