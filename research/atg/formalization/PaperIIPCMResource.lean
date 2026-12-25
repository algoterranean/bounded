import PaperIIPCMExecutable

/-! Exact finite structural bounds for the literal certificate learner.
An event carries only literal indices and binary numeric value; huge
numeric values are never expanded in unary. This module checks actual
list sizes and number bit bounds, not a bytecode step-count theorem
for the whole FP implementation. -/
namespace ATG.PaperII.PCMResource
open PCMEnum PCMLiteralLearner PCMNumericTrace
open PCMNativeCert PCMFiniteLog ConePack
open PCMCheckerWord (encodeCert decodeCert)

theorem wordCode_upperStrong (w : Word) : wordCode w+2 ≤ 2^(w.length+1) := by
  induction w with
  | nil => decide
  | cons b w ih =>
    cases b <;> simp [wordCode,Nat.pow_succ] at * <;> omega

theorem wordCode_upper (w : Word) : wordCode w < 2^(w.length+1) := by
  have := wordCode_upperStrong w
  omega

theorem wordCode_lower (w : Word) : 2^w.length ≤ wordCode w+1 := by
  induction w with
  | nil => decide
  | cons b w ih =>
    cases b <;> simp [wordCode,Nat.pow_succ] at * <;> omega

theorem wordAt_bits (s : Nat) : 2^(wordAt s).length ≤ s+1 := by
  simpa [wordAt_inverse] using wordCode_lower (wordAt s)

theorem eventAt_length (w : Word) : (eventAt w).length ≤ 2 := by
  unfold eventAt
  split
  · split
    · split <;> simp
    · decide
  · split
    · split
      · split <;> simp
      · decide
    · decide
  · decide

theorem round_length (s : Nat) : (round s).length ≤ 3 := by
  have h := eventAt_length (wordAt s)
  simp [round]
  omega

theorem flatMap_bounded {α β : Type} (L : List α) (f : α → List β) (n : Nat)
    (h : ∀ x ∈ L, (f x).length ≤ n) :
    (L.flatMap f).length ≤ L.length*n := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have hxs := ih (fun y hy => h y (by simp [hy]))
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

theorem logAt_length (m : Nat) : (logAt m).length ≤ 3*(m+1) := by
  have h := flatMap_bounded (List.range (m+1)) round 3 (fun s _ => round_length s)
  simpa [logAt,Nat.mul_comm] using h

theorem decoded_component_length {w : Word} {ws : List Word} {a : Word}
    (hd : decode w = some ws) (ha : a ∈ ws) :
    a.length ≤ w.length := by
  have he := decode_sound w ws hd
  have hs : a.length ≤ (ws.map List.length).sum := by
    have hm : a.length ∈ ws.map List.length := List.mem_map.mpr ⟨a,ha,rfl⟩
    clear ha hd he w
    induction ws with
    | nil => simp at hm
    | cons x xs ih =>
      simp only [List.map_cons,List.mem_cons,List.sum_cons] at hm ⊢
      rcases hm with h|h
      · omega
      · have := ih h; omega
  rw [←he,encode_exact]
  omega

theorem numeric_output_length {r j : Nat} {c : Cert} {B : Nat}
    (h : numericCert r j c = some B) :
    B < 2^(tau c+1) := by
  unfold numericCert at h
  cases ha : firstAccept (numericCode r) (PCMBatch.unaryInput j) c with
  | none => simp [ha] at h
  | some w =>
    cases hu : PaperI.Native.unmark w with
    | none => simp [ha,hu] at h
    | some raw =>
      simp [ha,hu,Bind.bind,Option.bind] at h
      subst B
      obtain ⟨C,F,Z,he,hf,hs,_,hw⟩ := firstAccept_sound ha
      have hz := (PaperI.Native.checkRows_exact _ _ _ _ _).mpr hs.1
      have hinv := PaperI.Native.checked_trace_inv he hz (tau c) (by omega)
      have hout := hinv.2.2.2.2.2.2
      rw [hw] at hout
      have hlen : raw.length ≤ tau c := by
        rw [PaperI.Native.unmark_exact hu] at hout
        simp [PaperI.Native.mark] at hout
        omega
      exact Nat.lt_of_lt_of_le (wordCode_upper raw) (Nat.pow_le_pow_right (by omega) (by omega))

#print axioms wordCode_upper
#print axioms wordCode_lower
#print axioms wordAt_bits
#print axioms eventAt_length
#print axioms logAt_length
#print axioms decoded_component_length
#print axioms numeric_output_length
end ATG.PaperII.PCMResource
