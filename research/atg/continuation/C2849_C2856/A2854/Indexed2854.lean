import PaperII
namespace ATG.PaperII.Indexed2854

def m (N K i : Nat) : Nat := N ^ ((K+1)^i)

theorem stage_grow (N K i : Nat) :
    (m N K i)^K * m N K i = m N K (i+1) := by
  unfold m
  rw [←Nat.pow_succ, ←Nat.pow_mul, Nat.pow_succ]

theorem stage_strict (N K i : Nat) (hN : 2≤N) :
    (m N K i)^K < m N K (i+1) := by
  have hm : 2≤m N K i := by
    unfold m
    have hp : 1≤(K+1)^i := Nat.one_le_pow _ _ (by omega)
    calc
      2 ≤ N := hN
      _ = N^1 := by simp
      _ ≤ N^((K+1)^i) := Nat.pow_le_pow_right (by omega) hp
  rw [←stage_grow]
  have hpos : 0 < (m N K i)^K := Nat.pow_pos (by omega)
  simpa using Nat.mul_lt_mul_of_pos_left (show 1 < m N K i from by omega) hpos

theorem stage_final (N K r : Nat) (hN : 2≤N) :
    (m N K r)^K < m N K (r+1) := stage_strict N K r hN

/-- A compact descriptor is not treated as a witness: materialize its output
first, then check the actual original marked raw verifier. -/
theorem actual_indexed_select {C : Type} (F : Word) (decode : C→Word)
    (pool : List C) (h:∃ c∈pool,RawParser.verify F (decode c)=true) :
    ∃ w,(pool.map decode).find? (RawParser.verify F)=some w ∧
      RawParser.verify F w=true := by
  let ws := pool.map decode
  obtain ⟨c,hc,hv⟩ := h
  cases he : ws.find? (RawParser.verify F) with
  | some w => exact ⟨w,rfl,List.find?_some he⟩
  | none =>
    have hbad : ∀ w∈ws,RawParser.verify F w=false := by
      simpa [List.find?_eq_none] using he
    have hm : decode c ∈ ws := List.mem_map.mpr ⟨c,hc,rfl⟩
    rw [hbad _ hm] at hv
    contradiction

theorem clock_bound (d n t : Nat) (h:t≤2^d) : t≤(n+2)^d :=
  Nat.le_trans h (Nat.pow_le_pow_left (by omega) d)

#print axioms stage_grow
#print axioms stage_strict
#print axioms stage_final
#print axioms actual_indexed_select
#print axioms clock_bound
end ATG.PaperII.Indexed2854
