import PaperIVCoordinateVerifier1087
namespace ATG.PaperIVCoordinate1087
open ATG.PaperIVCoordinate1077 ATG.PaperIVSeries1082.Word ATG.BinaryPVCut

theorem readUnary_sound (xs : List Bool) (n : Nat) (ys : List Bool)
    (h : readUnary xs=some (n,ys)) : xs=unary n++ys := by
  induction xs generalizing n ys with
  | nil => simp [readUnary] at h
  | cons b xs ih =>
    cases b
    · simp [readUnary] at h
      rcases h with ⟨rfl,rfl⟩
      simp [unary]
    · simp only [readUnary,Option.map_eq_some_iff] at h
      obtain ⟨⟨j,z⟩,hj,he⟩ := h
      have he' : j+1=n ∧ z=ys := Prod.mk.inj he
      rcases he' with ⟨rfl,rfl⟩
      rw [ih j z hj]
      simp [unary,List.replicate_succ]

theorem unary_length (n : Nat) : (unary n).length=n+1 := by simp [unary]

theorem readWords_sound (k s : Nat) (xs : List Bool) (ws : List Nat)
    (h : readWords k s xs=some ws) :
    ws.length=s ∧ (∀ x∈ws,x<2^k) ∧ xs=ws.flatMap (word k) := by
  induction s generalizing xs ws with
  | zero =>
    simp only [readWords] at h
    split at h
    · rename_i he
      simp at he
      cases he
      simp at h
      subst ws
      simp
    · contradiction
  | succ s ih =>
    simp only [readWords] at h
    split at h
    · rename_i hk
      rw [Option.map_eq_some_iff] at h
      obtain ⟨ys,hy,rfl⟩ := h
      obtain ⟨hlen,hsmall,he⟩ := ih (xs.drop k) ys hy
      have ht : (xs.take k).length=k := by simp [Nat.min_eq_left hk]
      have hb : decodeBits (xs.take k)<2^k := by simpa only [ht] using word_bound (xs.take k)
      have hw : word k (decodeBits (xs.take k))=xs.take k := by
        have heq := repack_exact (xs.take k)
        simpa only [ht] using heq
      refine ⟨by simp [hlen],?_,?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl|hx
        · exact hb
        · exact hsmall x hx
      · rw [List.flatMap_cons,hw,← he,List.take_append_drop]
    · contradiction

/-- Every successfully decoded query comes from the displayed serializer;
there are no accepted trailing bytes or unstated packing assumptions. -/
theorem decode_sound (xs : List Bool) (q : Query) (h : decode xs=some q) :
    ∃ k, xs=encode k q ∧ q.target<2^k ∧ ∀ w∈q.weights,w<2^k := by
  unfold decode at h
  cases hN : readUnary xs with
  | none => simp [hN] at h
  | some er =>
    rcases er with ⟨N,x⟩
    cases hk : readUnary x with
    | none => simp [hN,hk] at h
    | some kr =>
      rcases kr with ⟨k,y⟩
      cases hs : readUnary y with
      | none => simp [hN,hk,hs] at h
      | some sr =>
        rcases sr with ⟨s,z⟩
        cases hv : readWords k (s+1) z with
        | none => simp [hN,hk,hs,hv] at h
        | some ws =>
          cases ws with
          | nil => simp [hN,hk,hs,hv] at h
          | cons b ws =>
            simp [hN,hk,hs,hv] at h
            subst q
            obtain ⟨hlen,hsmall,he⟩ := readWords_sound _ _ _ _ hv
            have hls : ws.length=s := by simpa using hlen
            refine ⟨k,?_, hsmall b (by simp),fun w hw => hsmall w (by simp [hw])⟩
            rw [readUnary_sound _ _ _ hN,readUnary_sound _ _ _ hk,
              readUnary_sound _ _ _ hs,he]
            simp [encode,hls,List.append_assoc]

theorem decode_polynomial_bounds (xs : List Bool) (q : Query) (h : decode xs=some q) :
    q.depth≤xs.length ∧ q.weights.length≤xs.length ∧
      q.target<2^xs.length ∧ ∀ w∈q.weights,w<2^xs.length := by
  obtain ⟨k,he,hb,hw⟩ := decode_sound xs q h
  have hl := encode_length k q
  rw [←he] at hl
  have hk : k≤xs.length := by omega
  have hp : 2^k≤2^xs.length := Nat.pow_le_pow_right (by decide) hk
  exact ⟨by omega,by omega,hb.trans_le hp,fun w h => (hw w h).trans_le hp⟩

#print axioms readUnary_sound
#print axioms unary_length
#print axioms readWords_sound
#print axioms decode_sound
#print axioms decode_polynomial_bounds
end ATG.PaperIVCoordinate1087
