import PaperIIPCMPayload

/-! Exact literal size bound for fixed-descriptor PCM certificate
production. A full native trace is explicitly produced, including
timeouts. No hidden certificate cost is assigned unit size. -/
namespace ATG.PaperII.PCMSizeSynthesis
open PaperI.Native PCMNativeCert PCMEnum PCMClocked PCMPayload
open ConePack
open PCMCheckerWord (encodeCert encodePayload)

def clockBudget (F : Word) (d : Nat) : Nat := (F.length+1)^d
def certBudget (A I D : Nat) : Nat :=
  let t := (I+1)^D
  2*(t+D+21*(A+I+t+4)^2 + (2*(D+1)*(t+2)+2*(D+1)+1))+9

theorem rect_encoded_length (b t d : Nat) :
    (encode (ClockRecord.rectangle b t d)).length =
      2*((d+1)*(t+1))+2*(d+1)+1 := by
  rw [encode_exact,ClockRecord.rectangle_rows]
  have h := ClockRecord.rectangle_cells b t d
  simpa [List.length_flatten] using congrArg (fun k => 2*k+2*(d+1)+1) h

theorem encodeCert_length (c : Cert) :
    (encodeCert c).length =
      2*(c.time.length+c.degree.length+c.trace.length+(encode c.clock).length)+9 := by
  rw [encodeCert,encode_exact]
  simp
  omega

theorem produced_trace_bound (k : Kind) (E F : Word) (d : Nat) :
    (produce k E F d).trace.length ≤
      21*(E.length+F.length+clockBudget F d+4)^2 := by
  cases he : parseMarked k E with
  | none => simp [produce,he,dummy]
  | some C =>
    cases hf : unmark F with
    | none => simp [produce,he,hf,dummy]
    | some raw =>
      let t := (raw.length+2)^d
      let Z := makeChain (step k (some C) raw) (initial k (some C) t) t
      have hz : checkRows k (some C) raw t Z = true :=
        (checkRows_exact _ _ _ _ _).mpr
          ⟨makeChain_length _ _ _,makeChain_head _ _ _,makeChain_valid _ _ _⟩
      let w := packTrace k C.q raw.length t (rankRows C.q) (Z.map (encodeWire k C.q raw.length t))
      have hw : checkPackedTrace k E (mark raw) t w = true := checked_packed_roundtrip_valid he hz
      have hbound := checked_packed_length_bound hw
      have hF : F.length+1 = raw.length+2 := by rw [unmark_exact hf]; simp [mark]
      have ht : clockBudget F d = t := by simp [clockBudget,hF,t]
      have hmark : (mark raw).length=F.length := congrArg List.length (unmark_exact hf).symm
      rw [hmark] at hbound
      have hprod : (produce k E F d).trace = w := by simp [produce,he,hf,w,Z,t]
      rwa [hprod,ht]

theorem produced_time_bound (k : Kind) (E F : Word) (d : Nat) :
    (produce k E F d).time.length ≤ clockBudget F d := by
  cases he : parseMarked k E with
  | none => simp [produce,he,dummy]
  | some C =>
    cases hf : unmark F with
    | none => simp [produce,he,hf,dummy]
    | some raw =>
      have hF : F.length+1 = raw.length+2 := by rw [unmark_exact hf]; simp [mark]
      simp [produce,he,hf,clockBudget,hF]

theorem produced_degree_bound (k : Kind) (E F : Word) (d : Nat) :
    (produce k E F d).degree.length ≤ d := by
  cases he : parseMarked k E <;> cases hf : unmark F <;> simp [produce,he,hf,dummy]

theorem produced_clock_bound (k : Kind) (E F : Word) (d : Nat) :
    (encode (produce k E F d).clock).length ≤
      2*(d+1)*(clockBudget F d+2)+2*(d+1)+1 := by
  cases he : parseMarked k E with
  | none =>
    simp [produce,he,dummy,encode]
  | some C =>
    cases hf : unmark F with
    | none => simp [produce,he,hf,dummy,encode]
    | some raw =>
      have hF : F.length+1 = raw.length+2 := by rw [unmark_exact hf]; simp [mark]
      simp [produce,he,hf,clockBudget,hF,rect_encoded_length,Nat.mul_assoc]

theorem clockBudget_mono {F : Word} {d I D : Nat}
    (hF : F.length ≤ I) (hd : d ≤ D) :
    clockBudget F d ≤ (I+1)^D := by
  unfold clockBudget
  exact Nat.le_trans (Nat.pow_le_pow_left (by omega) d)
    (Nat.pow_le_pow_right (by omega) hd)

theorem certBudget_bound (k : Kind) (E F : Word) (d A I D : Nat)
    (hE : E.length≤A) (hF : F.length≤I) (hd : d≤D) :
    (encodeCert (produce k E F d)).length ≤ certBudget A I D := by
  have ht := clockBudget_mono hF hd
  have h1 := Nat.le_trans (produced_time_bound k E F d) ht
  have h2 := Nat.le_trans (produced_degree_bound k E F d) hd
  have hp : (E.length+F.length+clockBudget F d+4)^2 ≤ (A+I+(I+1)^D+4)^2 :=
    Nat.pow_le_pow_left (by omega) 2
  have h3 := Nat.le_trans (produced_trace_bound k E F d) (Nat.mul_le_mul_left 21 hp)
  have hm := Nat.mul_le_mul (show 2*(d+1)≤2*(D+1) by omega)
      (show clockBudget F d+2≤(I+1)^D+2 by omega)
  have h4 := produced_clock_bound k E F d
  rw [encodeCert_length]
  simp only [certBudget]
  omega

theorem encodeList_uniform (cs : List Word) (B : Nat)
    (h : ∀ c∈cs, c.length≤B) :
    (encode cs).length ≤ 2*(cs.length*B)+2*cs.length+1 := by
  have hs : (cs.map List.length).sum ≤ cs.length*B := by
    induction cs with
    | nil => simp
    | cons c cs ih =>
      have hc := h c (by simp)
      have hcs := ih (fun w hw => h w (by simp [hw]))
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
      omega
  rw [encode_exact]
  omega

theorem unaryInput_length (m : Nat) : (PCMBatch.unaryInput m).length=m+1 := by
  simp [PCMBatch.unaryInput,mark]

theorem queryInput_length (m : Nat) (F base : Word) :
    (PCMChecker.queryInput m F base).length=2*m+2*F.length+base.length+4 := by
  simp [PCMChecker.queryInput,RawParser.pairEncode]
  omega

theorem members_length (r i n : Nat) : (members r i n).length=n := by simp [members]
theorem failures_length (i n m : Nat) : (failures i n m).length=n := by simp [failures]

theorem members_encoded_bound (r m A I D : Nat)
    (hE : (specAt r).1.code.length≤A) (hd : (specAt r).1.degree≤D)
    (hI : m+1≤I) :
    (encode ((members r 0 (m+1)).map encodeCert)).length ≤
      2*((m+1)*certBudget A I D)+2*(m+1)+1 := by
  have h := encodeList_uniform ((members r 0 (m+1)).map encodeCert) (certBudget A I D) (by
    intro c hc
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hc
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hz
    have hj' := List.mem_range.mp hj
    unfold decisionProduce
    exact certBudget_bound _ _ _ _ _ _ _ hE (by rw [unaryInput_length]; omega) hd)
  simpa [members_length] using h

theorem failures_encoded_bound (r m A I D : Nat)
    (hE : ∀ j, j<r → (routineAt j).code.length≤A)
    (hd : ∀ j, j<r → (routineAt j).degree≤D)
    (hI : m+1≤I) :
    (encode ((failures 0 r m).map encodeCert)).length ≤
      2*(r*certBudget A I D)+2*r+1 := by
  have h := encodeList_uniform ((failures 0 r m).map encodeCert) (certBudget A I D) (by
    intro c hc
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hc
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hz
    have hj' := List.mem_range.mp hj
    unfold searchProduce
    apply certBudget_bound
    · exact hE (0+j) (by omega)
    · rw [unaryInput_length]; exact hI
    · exact hd (0+j) (by omega))
  simpa [failures_length] using h

theorem makeCert_size (r m A I D : Nat) (F base : Word)
    (hSE : (specAt r).1.code.length≤A) (hSd : (specAt r).1.degree≤D)
    (hQE : (specAt r).2.1.code.length≤A) (hQd : (specAt r).2.1.degree≤D)
    (hHE : ∀ j, j<r → (routineAt j).code.length≤A)
    (hHd : ∀ j, j<r → (routineAt j).degree≤D)
    (hm : m+1≤I) (hq : (PCMChecker.queryInput m F base).length≤I) :
    (makeCert r m F base).length ≤
      2*(r+(2*((m+1)*certBudget A I D)+2*(m+1)+1)+certBudget A I D+
        (2*(r*certBudget A I D)+2*r+1)+base.length)+11 := by
  have ha := members_encoded_bound r m A I D hSE hSd hm
  have hb := certBudget_bound .decision (specAt r).2.1.code (PCMChecker.queryInput m F base)
    (specAt r).2.1.degree A I D hQE hq hQd
  have hc := failures_encoded_bound r m A I D hHE hHd hm
  unfold makeCert encodePayload makePayload
  rw [encode_exact]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,
    List.length_replicate,decisionProduce]
  omega

theorem searchValue_length (r : Routine) (F : Word) :
    (searchValue r F).length ≤ clockBudget F r.degree := by
  cases he : parseMarked .search r.code with
  | none => simp [searchValue,actualLast,he]
  | some C =>
    cases hf : unmark F with
    | none => simp [searchValue,actualLast,he,hf]
    | some raw =>
      let t := (raw.length+2)^r.degree
      let Z := makeChain (step .search (some C) raw) (initial .search (some C) t) t
      have hz : checkRows .search (some C) raw t Z = true :=
        (checkRows_exact _ _ _ _ _).mpr
          ⟨makeChain_length _ _ _,makeChain_head _ _ _,makeChain_valid _ _ _⟩
      have hb := (checked_trace_inv he hz t (by omega)).2.2.2.2.2.2
      have hactual : actualLast .search r.code F r.degree = some (C,Z.getD t (initial .search (some C) t)) := by
        simp [actualLast,he,hf,Z,t,Bind.bind,Option.bind]
      have hF : F.length+1=raw.length+2 := by rw [unmark_exact hf]; simp [mark]
      have ht : clockBudget F r.degree=t := by simp [clockBudget,hF,t]
      rw [searchValue,hactual,ht]
      change (if (Z.getD t (initial .search (some C) t)).state == C.q then (Z.getD t (initial .search (some C) t)).output else []).length≤t
      split
      · exact hb
      · simp

theorem H_length (j m : Nat) :
    (PCMClockedChecker.H j m).length ≤ (m+2)^(routineAt j).degree := by
  simpa [PCMClockedChecker.H,clockBudget,unaryInput_length] using
    searchValue_length (routineAt j) (PCMBatch.unaryInput m)

theorem finite_nat_bound (f : Nat→Nat) (r : Nat) :
    ∃ A : Nat, ∀ j, j<r → f j≤A := by
  induction r with
  | zero => exact ⟨0,by omega⟩
  | succ r ih =>
    obtain ⟨A,hA⟩ := ih
    refine ⟨max A (f r),?_⟩
    intro j hj
    by_cases he : j=r
    · subst j
      exact Nat.le_max_right _ _
    · exact Nat.le_trans (hA j (by omega)) (Nat.le_max_left _ _)

def fixedInputBudget (D m : Nat) : Nat := 2*m+3*(m+2)^D+4

def fixedPayloadBudget (A D r m : Nat) : Nat :=
  let I := fixedInputBudget D m
  let B := certBudget A I D
  2*(r+(2*((m+1)*B)+2*(m+1)+1)+B+(2*(r*B)+2*r+1)+(m+2)^D)+11

/-- Quantitatively a fixed polynomial expression in m: A,D,r are fixed
before m. No uniform exponent in variable descriptors is claimed. -/
theorem fixed_spec_size (r i : Nat) :
    ∃ A D, ∀ m, (makeCert r m (PCMClockedChecker.H i m) (PCMClockedChecker.H 0 m)).length ≤
      fixedPayloadBudget A D r m := by
  obtain ⟨A0,hA0⟩ := finite_nat_bound (fun j => (routineAt j).code.length) r
  obtain ⟨D0,hD0⟩ := finite_nat_bound (fun j => (routineAt j).degree) r
  let A := A0+(specAt r).1.code.length+(specAt r).2.1.code.length
  let D := D0+(specAt r).1.degree+(specAt r).2.1.degree+(routineAt i).degree+(routineAt 0).degree
  refine ⟨A,D,?_⟩
  intro m
  let I := fixedInputBudget D m
  have hi : (PCMClockedChecker.H i m).length ≤ (m+2)^D :=
    Nat.le_trans (H_length i m) (Nat.pow_le_pow_right (by omega) (by dsimp [D]; omega))
  have h0 : (PCMClockedChecker.H 0 m).length ≤ (m+2)^D :=
    Nat.le_trans (H_length 0 m) (Nat.pow_le_pow_right (by omega) (by dsimp [D]; omega))
  have hq : (PCMChecker.queryInput m (PCMClockedChecker.H i m) (PCMClockedChecker.H 0 m)).length≤I := by
    rw [queryInput_length]
    dsimp [I,fixedInputBudget]
    omega
  have h := makeCert_size r m A I D _ _
    (by dsimp [A]; omega) (by dsimp [D]; omega)
    (by dsimp [A]; omega) (by dsimp [D]; omega)
    (fun j hj => by have := hA0 j hj; dsimp [A]; omega)
    (fun j hj => by have := hD0 j hj; dsimp [D]; omega)
    (by dsimp [I,fixedInputBudget]; omega) hq
  simp only [fixedPayloadBudget,I] at *
  omega

#print axioms rect_encoded_length
#print axioms produced_trace_bound
#print axioms produced_time_bound
#print axioms produced_degree_bound
#print axioms produced_clock_bound
#print axioms certBudget_bound
#print axioms members_encoded_bound
#print axioms failures_encoded_bound
#print axioms makeCert_size
#print axioms searchValue_length
#print axioms H_length
#print axioms fixed_spec_size
end ATG.PaperII.PCMSizeSynthesis
