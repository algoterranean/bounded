import GeoSISVerifier1096
import GeoSISPrime1096

/-! Exact marked-input totality and pure vs literal Boolean verifier. -/
namespace ATG.GeoSISMarkedTotal1096
open GeoSISPack1095 GeoSISLift1095 GeoSISBridge1095 GeoSISWord1095
open GeoSISVerifier1096 GeoSISPrime1096

def decodeRows (q n m a : Nat) : List (List Nat) :=
  List.ofFn (fun r : Fin n => List.ofFn (fun i : Fin m => readCell q m a r.val i.val))

theorem decodeRows_length (q n m a : Nat) : (decodeRows q n m a).length=n := by
  simp [decodeRows]

theorem decodeRow_at (q n m a r : Nat) (hr:r<n) :
    (decodeRows q n m a).getD r [] =
      List.ofFn (fun i : Fin m => readCell q m a r i.val) := by
  have h : r<(decodeRows q n m a).length := by rwa [decodeRows_length]
  rw [getD_in_range _ _ _ h]
  unfold decodeRows
  rw [List.getElem_ofFn]

theorem decodeCell_at (q n m a r i : Nat) (hr:r<n) (hi:i<m) :
    denseA (decodeRows q n m a) r i = readCell q m a r i := by
  unfold denseA
  rw [decodeRow_at q n m a r hr]
  have he : i < (List.ofFn (fun j : Fin m => readCell q m a r j.val)).length := by simpa
  rw [getD_in_range _ _ _ he,List.getElem_ofFn]

theorem decodeRows_legal {q n m a : Nat} (h:markedInputSem q n m a) :
    DenseLegal q n m (decodeRows q n m a) := by
  refine ⟨h.1,h.2.1,h.2.2.1,decodeRows_length q n m a,?_⟩
  intro row hrow
  obtain ⟨r,hr,hrow⟩:= List.mem_iff_getElem.mp hrow
  have hrn : r<n := by rwa [decodeRows_length] at hr
  have he :(decodeRows q n m a)[r]=List.ofFn (fun i : Fin m=>readCell q m a r i.val):=by
    rw [←getD_in_range _ _ [] hr,decodeRow_at q n m a r hrn]
  rw [←hrow,he]
  constructor
  · simp
  · intro c hc
    obtain ⟨i,hi,hc⟩:=List.mem_iff_getElem.mp hc
    rw [List.getElem_ofFn] at hc
    rw [←hc]
    exact h.2.2.2.2 r hrn i (by simpa using hi)

theorem point_input_congr {q n m:Nat}{A B W:Nat→Nat→Nat}
    (h:LitPoint q n m A W)
    (he:∀ r i,r<n→i<m→B r i=A r i) :
    LitPoint q n m B W := by
  refine ⟨h.chart,h.residue,h.symm,h.rank,h.square,h.cube,?_,h.nonzero,h.literal⟩
  intro r hr
  unfold weighted
  rw [sum_congr (fun i hi=>congrArg (fun v=>v*W 0 (zi i)) (he r i hr hi))]
  exact h.rows r hr

theorem marked_rank_word_total {q n m a:Nat} (h:markedInputSem q n m a) :
    ∃ w,w<2^(dim m*dim m*bitlen q) ∧
      LitPoint q n m (readCell q m a) (readWord q m w) := by
  obtain ⟨w,hw,hW⟩:=dense_rank_word_total (decodeRows_legal h)
  exact ⟨w,hw,point_input_congr hW (fun r i hr hi=>(decodeCell_at q n m a r i hr hi).symm)⟩

theorem marked_verifier_total (q n m a:Nat) : ∃ w,verify q n m a w=true := by
  by_cases h:markedInputOK q n m a=true
  · obtain ⟨w,hw,hW⟩:=marked_rank_word_total ((markedInput_exact q n m a).1 h)
    exact ⟨w,(verify_exact q n m a w).2 (by simp [verifySem,h,hw,hW])⟩
  · have hf : markedInputOK q n m a=false := by cases h' : markedInputOK q n m a <;> simp_all
    exact ⟨0,by simp [verify,hf]⟩

theorem pure_core_exact (q n m : Nat) (A W : Nat→Nat→Nat) :
    checkCore q n m A W=true ↔ PurePoint q n m A W := by
  simp only [checkCore,Bool.and_eq_true_iff,allN_exact,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩,g⟩,h⟩
    exact ⟨a,(fun i j hi hj=>b i hi j hj),(fun i j hi hj=>c i hi j hj),
      (fun i j hi hj=>d i hi j hj),e,f,g,h⟩
  · intro h
    exact ⟨⟨⟨⟨⟨⟨⟨h.chart,(fun i hi j hj=>h.residue i j hi hj)⟩,
      (fun i hi j hj=>h.symm i j hi hj)⟩,(fun i hi j hj=>h.rank i j hi hj)⟩,
      h.square⟩,h.cube⟩,h.rows⟩,h.nonzero⟩

def verifyPure (q n m a w : Nat) : Bool :=
  if markedInputOK q n m a then
    if sizeNat w ≤ dim m*dim m*bitlen q then
      checkCore q n m (readCell q m a) (readWord q m w)
    else false
  else decide (w=0)

theorem verify_pure_prime_exact (q n m a w : Nat) (hq:3≤q) (hp:Nat.Prime q) :
    verifyPure q n m a w = true ↔ verify q n m a w=true := by
  unfold verifyPure verify
  by_cases h:markedInputOK q n m a=true
  · simp only [h,if_true]
    by_cases hb : sizeNat w ≤ dim m*dim m*bitlen q
    · simp [hb,pure_core_exact,checkLit_exact,pure_iff_literal_prime hq hp]
    · simp [hb]
  · have hf : markedInputOK q n m a=false := by cases h' : markedInputOK q n m a <;> simp_all
    simp [hf]

theorem marked_collision_rank_word {q n m a : Nat} (h : markedInputSem q n m a)
    (php : ∃ k l, k < 2 * 2 ^ (n * bitlen q) ∧
      l < 2 * 2 ^ (n * bitlen q) ∧ k ≠ l ∧
      collisionMap q n m (decodeRows q n m a) k =
      collisionMap q n m (decodeRows q n m a) l) :
    ∃ w,w<2^(dim m*dim m*bitlen q) ∧
      LitPoint q n m (readCell q m a) (readWord q m w) := by
  obtain ⟨w,hw,hW⟩:=dense_collision_word (decodeRows_legal h) php
  exact ⟨w,hw,point_input_congr hW (fun r i hr hi=>(decodeCell_at q n m a r i hr hi).symm)⟩

theorem marked_verifier_from_collision {q n m a : Nat} (h : markedInputSem q n m a)
    (php : ∃ k l, k < 2 * 2 ^ (n * bitlen q) ∧
      l < 2 * 2 ^ (n * bitlen q) ∧ k ≠ l ∧
      collisionMap q n m (decodeRows q n m a) k =
      collisionMap q n m (decodeRows q n m a) l) :
    ∃ w,verify q n m a w=true := by
  obtain ⟨w,hw,hW⟩:=marked_collision_rank_word h php
  exact ⟨w,(verify_exact q n m a w).2 (by simp [verifySem,(markedInput_exact _ _ _ _).2 h,hw,hW])⟩

theorem pure_verifier_total (q n m a : Nat) :
    ∃ w,verifyPure q n m a w=true := by
  obtain ⟨w,hw⟩:=marked_verifier_total q n m a
  refine ⟨w,?_⟩
  unfold verifyPure
  by_cases h : markedInputOK q n m a=true
  · have hs : w<2^(dim m*dim m*bitlen q) ∧
        LitPoint q n m (readCell q m a) (readWord q m w) := by
      simpa [verifySem,h] using (verify_exact q n m a w).1 hw
    simp [h,(size_bound_exact _ _).2 hs.1,pure_core_exact,literal_to_pure hs.2]
  · have hf : markedInputOK q n m a=false := by cases h' : markedInputOK q n m a <;> simp_all
    have hw0 : w=0 := by simpa [verifySem,hf] using (verify_exact q n m a w).1 hw
    simp [hf,hw0]

/-- Checked constant-time-index specification of positional readback.
    A formed binary msp/mod code can use this instead of constructing
    the whole list of digits. -/
theorem digits_getD (B k n i:Nat) (hi:i<n) :
    (digits B k n).getD i 0=(k/B^i)%B := by
  induction i generalizing n k with
  | zero =>
    cases n with
    | zero => omega
    | succ n => simp [digits]
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      simp only [digits,List.getD_cons_succ]
      rw [ih (k/B) n (by omega),Nat.div_div_eq_div_mul,Nat.pow_succ,Nat.mul_comm B (B^i)]

theorem readWord_cell (q m w i j:Nat) (hi:i<dim m) (hj:j<dim m) :
    readWord q m w i j=readCell q (dim m) w i j := by
  unfold readWord readCell
  rw [digits_getD _ _ _ _ (row_major_in_range _ _ _ hi hj),←Nat.pow_mul]

#print axioms marked_verifier_total
#print axioms marked_verifier_from_collision
#print axioms pure_verifier_total
#print axioms readWord_cell
#print axioms verify_pure_prime_exact
end ATG.GeoSISMarkedTotal1096
