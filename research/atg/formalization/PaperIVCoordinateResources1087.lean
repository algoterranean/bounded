import PaperIVCoordinateReduction1087
namespace ATG.PaperIVCoordinate1087
open ATG.PaperIVCoordinate1077 ATG.PaperIVSeries1082.Word ATG.BinaryPVCut

theorem weightedSum_le (ws : List Nat) (bs : List Bool) : weightedSum ws bs≤ws.sum := by
  induction ws generalizing bs with
  | nil => cases bs <;> simp [weightedSum]
  | cons w ws ih =>
    cases bs with
    | nil => simp [weightedSum]
    | cons b bs =>
      cases b <;> simp [weightedSum,List.sum_cons] <;> have h := ih bs <;> omega

theorem sum_bound (ws : List Nat) (B : Nat) (h : ∀ w∈ws,w≤B) :
    ws.sum≤ws.length*B := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
    have hw := h w (by simp)
    have ht := ih (fun x hx => h x (by simp [hx]))
    simp only [List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

/-- Arbitrary successful decode has at most L mask positions and depth L.
Even without the no-wrap promise, all subset sum accumulators, target,
and degree need at most 2L+1 bits when d≤3. A proposed mask can therefore
be checked by at most L bounded-width additions; no scan to d^N occurs. -/
theorem decoded_register_bounds (xs : List Bool) (q : Query) (d : Nat)
    (hd : d≤3) (h : decode xs=some q) :
    q.weights.length≤xs.length ∧ q.depth≤xs.length ∧
    q.weights.sum < 2^(2*xs.length+1) ∧
    q.target < 2^(2*xs.length+1) ∧
    d^q.depth < 2^(2*xs.length+1) ∧
    ∀ bs, weightedSum q.weights bs < 2^(2*xs.length+1) := by
  obtain ⟨hN,hs,hb,hw⟩ := decode_polynomial_bounds xs q h
  have hsum := sum_bound q.weights (2^xs.length) (fun w hw' => (hw w hw').le)
  have hs' : q.weights.sum ≤ xs.length*2^xs.length :=
    hsum.trans (Nat.mul_le_mul_right _ hs)
  have hL : xs.length < 2^xs.length := Nat.lt_two_pow_self
  have hpow : 0 < 2^xs.length := by positivity
  have hm : xs.length*2^xs.length < 2^xs.length*2^xs.length :=
    Nat.mul_lt_mul_of_pos_right hL hpow
  have htwice : 2^(2*xs.length) = 2^xs.length*2^xs.length := by
    rw [Nat.two_mul,pow_add]
  have hnext : 2^(2*xs.length)<2^(2*xs.length+1) := by
    rw [pow_succ]
    have hp : 0<2^(2*xs.length) := by positivity
    omega
  have ht := hb.trans_le (Nat.pow_le_pow_right (by decide) (by omega : xs.length≤2*xs.length+1))
  have hdeg : d^q.depth ≤ 2^(2*xs.length) := by
    calc
      d^q.depth ≤ 4^q.depth := Nat.pow_le_pow_left (by omega) _
      _ ≤ 4^xs.length := Nat.pow_le_pow_right (by decide) hN
      _ = 2^(2*xs.length) := by rw [pow_mul]; rfl
  have hsmax : q.weights.sum<2^(2*xs.length+1) := hs'.trans_lt
    (hm.trans (by rw [← htwice]; exact hnext))
  exact ⟨hs,hN,hsmax,ht,hdeg.trans_lt hnext,
    fun bs => (weightedSum_le _ _).trans_lt hsmax⟩

/-- The exact proposed certificate length is bounded by the actual encoded
input length. Inputs rejected by the promise have no certificate. -/
theorem accepted_witness_size (xs mask : List Bool) (d : Nat)
    (h : verify d xs mask=true) : mask.length≤xs.length := by
  cases hd : decode xs with
  | none => simp [verify,hd] at h
  | some q =>
    simp [verify,hd] at h
    have hb := decode_polynomial_bounds xs q hd
    rw [h.2.1]
    exact hb.2.1

#print axioms weightedSum_le
#print axioms sum_bound
#print axioms decoded_register_bounds
#print axioms accepted_witness_size
end ATG.PaperIVCoordinate1087
