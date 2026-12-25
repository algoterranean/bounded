import PaperIVSeries1080CycleLiteral
import PaperIVSeries1081ReferencePack

namespace ATG.PaperIVSeries1081.Candidate
open ATG.PaperIVSeries1080.Candidate ATG.PaperIVSeries1077
open PaperI.NativeFormula PaperI.Native ATG.TwoSorted
open ATG.PaperIVSeries1081 (row_divmod)
noncomputable section
set_option maxHeartbeats 2000000

theorem fieldBit_eq_one (p : Prop) : fieldBit p=1↔p := by
  classical
  by_cases h:p <;> simp [fieldBit,h]

theorem fieldBit_injective_prop (p q : Prop) :
    fieldBit p=fieldBit q → (p↔q) := by
  intro h
  rw [←fieldBit_eq_one p,←fieldBit_eq_one q,h]

theorem fieldBit_of_one (a : F₂) : fieldBit (a=1)=a := by
  have h : ∀ a : F₂, a=0∨a=1 := by decide
  rcases h a with ha|ha <;> simp [ha,fieldBit]

def stVal (q : Nat) (E : List Bool) (i j : Nat) : F₂ :=
  if hj:j<q then (leftMatrix q E * (bulkMatrix q E)^i) 0 ⟨j,hj⟩ else 0

def parVal (q : Nat) (E : List Bool) (i j k : Nat) : F₂ :=
  ∑ l∈Finset.range k, stVal q E i l * fieldBit (bulk E q l j)

def dotVal (q n : Nat) (E : List Bool) (k : Nat) : F₂ :=
  ∑ l∈Finset.range k, stVal q E n l * fieldBit (right E q l)

def sArea (q n : Nat) : Nat := (n+1)*q

def pArea (q n : Nat) : Nat := n*q*(q+1)

/-- Actual one-hot-independent Boolean layout: row value bits, partial
parity bits for every dot product in each transition, and final output
partial parity bits, all flat and followed by one canonical marker. -/
def packTrace (q n : Nat) (E : List Bool) : List Bool :=
  mark (List.ofFn fun x : Fin (traceArea q n)=>
    if x.val<sArea q n then decide (stVal q E (x.val/q) (x.val%q)=1)
    else if x.val<sArea q n+pArea q n then
      let y:=x.val-sArea q n
      decide (parVal q E (y/(q+1)/q) (y/(q+1)%q) (y%(q+1))=1)
    else decide (dotVal q n E (x.val-(sArea q n+pArea q n))=1))

theorem trace_length (q n : Nat) (E : List Bool) :
    (packTrace q n E).length=traceArea q n+1 := by
  unfold packTrace mark
  rw [List.length_append,List.length_ofFn]
  rfl

theorem trace_mark (q n : Nat) (E : List Bool) :
    bitAt (packTrace q n E) (traceArea q n) := by
  unfold packTrace mark bitAt
  rw [List.getD_eq_getElem?_getD,List.getElem?_append_right (by rw [List.length_ofFn]),
    List.length_ofFn,Nat.sub_self]
  rfl

theorem trace_raw (q n : Nat) (E : List Bool) (a : Nat) (ha:a<traceArea q n) :
    bitAt (packTrace q n E) a ↔
    if a<sArea q n then stVal q E (a/q) (a%q)=1
    else if a<sArea q n+pArea q n then
      parVal q E ((a-sArea q n)/(q+1)/q) ((a-sArea q n)/(q+1)%q) ((a-sArea q n)%(q+1))=1
    else dotVal q n E (a-(sArea q n+pArea q n))=1 := by
  unfold packTrace mark bitAt
  rw [List.getD_eq_getElem?_getD,List.getElem?_append_left (by rw [List.length_ofFn];exact ha),
    List.getElem?_ofFn]
  by_cases h1 : a<sArea q n
  · simp [ha,h1]
  · by_cases h2 : a<sArea q n+pArea q n <;> simp [ha,h1,h2]

theorem state_read (q n : Nat) (E : List Bool) (i j : Nat) (hq:0<q) (hi:i≤n) (hj:j<q) :
    state (packTrace q n E) q i j↔stVal q E i j=1 := by
  have hrow : i*q+j<sArea q n := by
    have h := Nat.mul_le_mul_right q (by omega : i+1≤n+1)
    rw [Nat.add_mul,one_mul] at h
    unfold sArea
    omega
  have ha : stAddr q i j<traceArea q n := by unfold traceArea dotAddr stAddr sArea at *;omega
  unfold state
  rw [trace_raw _ _ _ _ ha]
  change (if i*q+j<sArea q n then _ else _)↔_
  rw [if_pos hrow]
  unfold stAddr
  rw [(row_divmod i q j hq hj).1,(row_divmod i q j hq hj).2]

theorem par_read (q n : Nat) (E : List Bool) (i j k : Nat) (hq:0<q)
    (hi:i<n) (hj:j<q) (hk:k≤q) :
    par (packTrace q n E) q n i j k↔parVal q E i j k=1 := by
  have hrow : i*q+j<n*q := by
    have h := Nat.mul_le_mul_right q (by omega : i+1≤n)
    rw [Nat.add_mul,one_mul] at h
    omega
  have hlow : (i*q+j)*(q+1)+k<pArea q n := by
    have h := Nat.mul_le_mul_right (q+1) (by omega : i*q+j+1≤n*q)
    rw [Nat.add_mul,one_mul] at h
    unfold pArea
    omega
  have ha : parAddr q n i j k<traceArea q n := by
    unfold parAddr traceArea dotAddr pArea at *;omega
  unfold par
  rw [trace_raw _ _ _ _ ha]
  have hno : ¬parAddr q n i j k<sArea q n := by unfold parAddr sArea;omega
  have hy : parAddr q n i j k<sArea q n+pArea q n := by unfold parAddr sArea;obtain h:=hlow;omega
  rw [if_neg hno,if_pos hy]
  have hsub : parAddr q n i j k-sArea q n=(i*q+j)*(q+1)+k := by unfold parAddr sArea;omega
  rw [hsub,(row_divmod (i*q+j) (q+1) k (by omega) (by omega)).1,
    (row_divmod (i*q+j) (q+1) k (by omega) (by omega)).2,
    (row_divmod i q j hq hj).1,(row_divmod i q j hq hj).2]

theorem dot_read (q n : Nat) (E : List Bool) (k : Nat) (hk:k≤q) :
    dotted (packTrace q n E) q n k↔dotVal q n E k=1 := by
  have ha : dotAddr q n k<traceArea q n := by unfold traceArea dotAddr;omega
  unfold dotted
  rw [trace_raw _ _ _ _ ha]
  have h0 : ¬dotAddr q n k<sArea q n := by unfold dotAddr sArea;omega
  have h1 : ¬dotAddr q n k<sArea q n+pArea q n := by unfold dotAddr sArea pArea;omega
  rw [if_neg h0,if_neg h1]
  rw [show dotAddr q n k-(sArea q n+pArea q n)=k by unfold dotAddr sArea pArea;omega]

theorem st_initial (q : Nat) (E : List Bool) (j : Nat) (hj:j<q) :
    stVal q E 0 j=fieldBit (left E j) := by
  unfold stVal
  rw [dif_pos hj,pow_zero,Matrix.mul_one]
  rfl

theorem st_step (q : Nat) (E : List Bool) (i j : Nat) (hj:j<q) :
    stVal q E (i+1) j=parVal q E i j q := by
  unfold stVal
  rw [dif_pos hj,pow_succ,←Matrix.mul_assoc,Matrix.mul_apply]
  change ∑ k : Fin q, (leftMatrix q E * (bulkMatrix q E)^i) 0 k *
      fieldBit (bulk E q k.val j) = _
  have he : (∑ k : Fin q, (leftMatrix q E * (bulkMatrix q E)^i) 0 k *
      fieldBit (bulk E q k.val j)) =
      ∑ k : Fin q, stVal q E i k.val * fieldBit (bulk E q k.val j) := by
    apply Finset.sum_congr rfl
    intro k hk
    unfold stVal
    rw [dif_pos k.isLt]
  rw [he,Fin.sum_univ_eq_sum_range (fun k : Nat=>stVal q E i k*fieldBit (bulk E q k j)) q]
  rfl

theorem dot_terminal (q n : Nat) (E : List Bool) :
    dotVal q n E q=stationary (leftMatrix q E) (bulkMatrix q E) (rightMatrix q E) n := by
  unfold stationary
  rw [Matrix.mul_apply]
  change _ = ∑ k : Fin q,(leftMatrix q E * (bulkMatrix q E)^n) 0 k * fieldBit (right E q k.val)
  have he : (∑ k : Fin q,(leftMatrix q E * (bulkMatrix q E)^n) 0 k * fieldBit (right E q k.val)) =
      ∑ k : Fin q,stVal q E n k.val * fieldBit (right E q k.val) := by
    apply Finset.sum_congr rfl
    intro k hk
    unfold stVal
    rw [dif_pos k.isLt]
  rw [he,Fin.sum_univ_eq_sum_range (fun k : Nat=>stVal q E n k*fieldBit (right E q k)) q]
  rfl

/-- For every valid literal code and supplied unary length, the actual
full packed chronology is accepted, with the actual stationary output.
Every scalar parity prefix (including the terminal dot product) is
materialized and checked. -/
theorem pack_trace_complete (q n b : Nat) (E : List Bool) (hv:cvalid q E)
    (hb:b≤1) (hout:stationary (leftMatrix q E) (bulkMatrix q E) (rightMatrix q E) n=(b:F₂)) :
    CLocal q n b E (packTrace q n E) := by
  have hq := hv.1
  refine ⟨hv,trace_length _ _ _,trace_mark _ _ _,hb,?_,?_,?_,?_,?_⟩
  · intro j hj
    rw [state_read q n E 0 j hq (Nat.zero_le _) hj,st_initial _ _ _ hj,fieldBit_eq_one]
  · intro i hi j hj
    refine ⟨?_,?_,?_⟩
    · rw [par_read _ _ _ _ _ _ hq hi hj (Nat.zero_le _)]
      simp [parVal]
    · intro k hk
      rw [par_read _ _ _ _ _ _ hq hi hj (by omega),
        par_read _ _ _ _ _ _ hq hi hj (by omega),
        state_read _ _ _ _ _ hq (by omega) hk]
      apply fieldBit_injective_prop
      rw [fieldBit_of_one,fieldBit_xor,fieldBit_of_one,fieldBit_and,fieldBit_of_one]
      simp [parVal,Finset.sum_range_succ]
    · rw [state_read _ _ _ _ _ hq (by omega) hj,par_read _ _ _ _ _ _ hq hi hj (le_refl _),st_step _ _ _ _ hj]
  · rw [dot_read _ _ _ _ (Nat.zero_le _)]
    simp [dotVal]
  · intro k hk
    rw [dot_read _ _ _ _ (by omega),dot_read _ _ _ _ (by omega),state_read _ _ _ _ _ hq (le_refl _) hk]
    apply fieldBit_injective_prop
    rw [fieldBit_of_one,fieldBit_xor,fieldBit_of_one,fieldBit_and,fieldBit_of_one]
    simp [dotVal,Finset.sum_range_succ]
  · rw [dot_read _ _ _ _ (le_refl _),dot_terminal,hout]
    have h : b=0∨b=1 := by omega
    rcases h with rfl|rfl <;> simp

theorem literal_candidate_complete (q n : Nat) (E : List Bool) (hv:cvalid q E) :
    ∃ b≤1, Eval listModel (numEnv q n b) (strEnv E (packTrace q n E)) traceF := by
  let a:=stationary (leftMatrix q E) (bulkMatrix q E) (rightMatrix q E) n
  have h : ∀ a:F₂,a=0∨a=1 := by decide
  rcases h a with ha|ha
  · exact ⟨0,by decide,(trace_exact _ _ _ _ _).mpr (pack_trace_complete q n 0 E hv (by decide) ha)⟩
  · exact ⟨1,by decide,(trace_exact _ _ _ _ _).mpr (pack_trace_complete q n 1 E hv (by decide) ha)⟩

end
end ATG.PaperIVSeries1081.Candidate
