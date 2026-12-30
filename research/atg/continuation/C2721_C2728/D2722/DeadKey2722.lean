import ActualDensity2722
import GuardedInverse2706
namespace D2722
open D2634 D2706
noncomputable section

/-- A zero teacher reply whose semantically dead selectors carry the
entire key. Extra rows repeatedly emit false directly from the public
constant-true wire, so no identity padding proof is needed. -/
def deadSuffix (N m G : Nat) : Rows :=
  List.replicate (G-(3+m)) (N+1,N+1)

def deadRows (N G : Nat) (key : List Bool) : Rows :=
  template N key (deadSuffix N key.length G)

def deadCode (N G : Nat) (key : List Bool) : Nat :=
  packed (N+G).size (deadRows N G key)

theorem deadRows_length (N G : Nat) (key : List Bool) (h : 3+key.length≤G) :
    (deadRows N G key).length=G := by
  simp [deadRows,template,constRows,deadSuffix]
  omega

theorem deadKey_decode (N G : Nat) (key : List Bool)
    (H : ∀ a ∈ flattenRows (deadRows N G key), a < 2^(N+G).size) :
    decode N (N+G).size (deadCode N G key) key.length=key := by
  exact decode_encode N (N+G).size key (deadSuffix N key.length G) H

theorem zeros_from_one (v : List Bool) (i k : Nat)
    (hi : i<v.length) (h : v.getD i false=true) :
    run v (List.replicate k (i,i))=v++List.replicate k false := by
  induction k generalizing v with
  | zero => simp [run]
  | succ k ih =>
    rw [List.replicate_succ]
    change run (evalGate v (i,i)) (List.replicate k (i,i))=_
    have he : evalGate v (i,i)=v++[false] := by
      change v++[nand (v.getD i false) (v.getD i false)]=_
      rw [h];rfl
    rw [he,ih]
    · simp [List.replicate_succ,List.append_assoc]
    · simp;omega
    · rw [getD_append_old _ _ _ hi,h]

theorem deadRows_zero (N G : Nat) (key x : List Bool)
    (hx : x.length=N) (hN : 0<N) (hG : 3+key.length<G) :
    (run x (deadRows N G key)).getD (N+G-1) false=false := by
  let v := run x (constRows N ++ key.map (selector N))
  have hl : v.length=N+3+key.length := by
    simp [v,run_length,constRows,hx];omega
  have ht : v.getD (N+1) false=true := by
    rw [show v=run (run x (constRows N)) (key.map (selector N)) by
      simp [v,run_append]]
    rw [run_old]
    · exact (constants_signal N x hx hN).1
    · simp [run_length,hx,constRows]
  have he : run x (deadRows N G key)=v++List.replicate (G-(3+key.length)) false := by
    unfold deadRows template
    rw [←List.append_assoc,run_append]
    exact zeros_from_one v (N+1) _ (by omega) ht
  rw [he]
  rw [List.getD_eq_getElem?_getD,List.getElem?_append_right (by omega)]
  simp

theorem flatten_cap (rows : Rows) (B : Nat)
    (h : ∀ ab ∈ rows, ab.1<B ∧ ab.2<B) :
    ∀ a ∈ flattenRows rows, a<B := by
  induction rows with
  | nil => simp [flattenRows]
  | cons ab rs ih =>
    have h1 := h ab (by simp)
    have h2 := ih (fun r hr => h r (by simp [hr]))
    intro a ha
    simp only [flattenRows,List.mem_cons] at ha
    rcases ha with ha|ha|ha
    · simpa [ha] using h1.1
    · simpa [ha] using h1.2
    · exact h2 _ ha

theorem deadRows_fieldcap (N G : Nat) (key : List Bool) (hG : 3+key.length<G) :
    ∀ a ∈ flattenRows (deadRows N G key), a < 2^(N+G).size := by
  have hb : N+G < 2^(N+G).size := Nat.lt_size_self _
  apply flatten_cap
  intro ab hab
  simp only [deadRows,template,List.mem_append] at hab
  rcases hab with h|h|h
  · simp only [constRows,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl <;> simp <;> omega
  · obtain ⟨b,_,rfl⟩ := List.mem_map.mp h
    cases b <;> simp [selector] <;> omega
  · have he : ab = (N+1,N+1) := List.eq_of_mem_replicate h
    subst ab
    simp;omega

theorem deadKey_decode_total (N G : Nat) (key : List Bool)
    (hG : 3+key.length<G) :
    decode N (N+G).size (deadCode N G key) key.length=key :=
  deadKey_decode N G key (deadRows_fieldcap N G key hG)

#print axioms deadRows_fieldcap
#print axioms deadKey_decode_total
#print axioms deadRows_length
#print axioms deadKey_decode
#print axioms zeros_from_one
#print axioms deadRows_zero
end
end D2722
