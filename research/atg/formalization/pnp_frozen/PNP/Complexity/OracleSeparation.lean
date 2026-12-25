import PNP.Complexity.OracleUniversal

/-! The separation oracle. Stage `k` handles the clocked oracle program with
code `k`: it picks an instance parameter `n` so large that the program's
clock on the instance `sepInstance n` is below `2^n`, runs the program with
the oracle fixed so far, and then either leaves the oracle alone (the
program accepted, so the instance must be a "no") or adds one certificate
of length `n` that the run never queried (the program rejected, so the
instance must be a "yes"). Later stages only add strings longer than
anything this run queried, so by locality the run with the final oracle
`sepOracle` is the run that was simulated, and no clocked oracle program
decides the universal language relative to `sepOracle`:
`¬ HasOracleDecider sepOracle (decideU sepOracle)`. -/
namespace PNP.Complexity.Oracle

open PNP.Strings PNP.TM PNP.TM.Encoding PNP.Complexity

/-! ### Polynomials are eventually below `2^n` -/

def coefSum : Polynomial → Nat
  | [] => 0
  | a :: rest => a + coefSum rest

theorem eval_le_coefSum_mul_pow (p : Polynomial) (n : Nat) :
    Polynomial.eval p n ≤ coefSum p * (n + 1) ^ p.length := by
  induction p with
  | nil => exact Nat.zero_le _
  | cons a rest ih =>
      show a + n * Polynomial.eval rest n ≤ (a + coefSum rest) * (n + 1) ^ (rest.length + 1)
      have hpos : 0 < (n + 1) ^ (rest.length + 1) := Nat.pow_pos (by omega)
      have h1 : a ≤ a * (n + 1) ^ (rest.length + 1) := Nat.le_mul_of_pos_right _ hpos
      have h2 : n * Polynomial.eval rest n ≤ coefSum rest * (n + 1) ^ (rest.length + 1) :=
        calc n * Polynomial.eval rest n ≤ (n + 1) * (coefSum rest * (n + 1) ^ rest.length) :=
              Nat.mul_le_mul (Nat.le_succ n) ih
          _ = coefSum rest * (n + 1) ^ (rest.length + 1) := by
              rw [Nat.pow_succ, Nat.mul_left_comm, Nat.mul_comm ((n + 1) ^ rest.length) (n + 1)]
      rw [Nat.add_mul]
      omega

theorem coef_pow_lt_two_pow (d : Nat) : ∀ S : Nat, ∃ N, ∀ n, N ≤ n → S * (n + 1) ^ d < 2 ^ n := by
  induction d with
  | zero =>
      intro S
      refine ⟨S + 1, fun n hn => ?_⟩
      have : n < 2 ^ n := Nat.lt_two_pow_self
      simp only [Nat.pow_zero, Nat.mul_one]
      omega
  | succ d ih =>
      intro S
      obtain ⟨N', hN'⟩ := ih (S * 2 ^ (d + 1))
      refine ⟨2 * N' + 2, fun n hn => ?_⟩
      have hm : N' ≤ n / 2 := by omega
      have hn1 : n + 1 ≤ 2 * (n / 2 + 1) := by omega
      have hpow : (n + 1) ^ (d + 1) ≤ (2 * (n / 2 + 1)) ^ (d + 1) := Nat.pow_le_pow_left hn1 _
      have hsplit : (2 * (n / 2 + 1)) ^ (d + 1) = 2 ^ (d + 1) * ((n / 2 + 1) ^ d * (n / 2 + 1)) := by
        rw [Nat.mul_pow, Nat.pow_succ (n / 2 + 1) d]
      have hm2 : n / 2 + 1 ≤ 2 ^ (n / 2) := Nat.lt_two_pow_self
      have hih := hN' (n / 2) hm
      have h1 : S * (n + 1) ^ (d + 1) ≤ S * 2 ^ (d + 1) * (n / 2 + 1) ^ d * (n / 2 + 1) := by
        rw [hsplit] at hpow
        have := Nat.mul_le_mul_left S hpow
        rw [← Nat.mul_assoc, ← Nat.mul_assoc] at this
        exact this
      have h2 : S * 2 ^ (d + 1) * (n / 2 + 1) ^ d * (n / 2 + 1) ≤
          S * 2 ^ (d + 1) * (n / 2 + 1) ^ d * 2 ^ (n / 2) := Nat.mul_le_mul_left _ hm2
      have h3 : S * 2 ^ (d + 1) * (n / 2 + 1) ^ d * 2 ^ (n / 2) < 2 ^ (n / 2) * 2 ^ (n / 2) :=
        Nat.mul_lt_mul_of_pos_right hih (Nat.pow_pos (by omega))
      have h4 : 2 ^ (n / 2) * 2 ^ (n / 2) ≤ 2 ^ n := by
        rw [← Nat.pow_add]
        exact Nat.pow_le_pow_right (by omega) (by omega)
      omega

theorem eval_lt_two_pow_eventually (p : Polynomial) :
    ∃ N, ∀ n, N ≤ n → Polynomial.eval p n < 2 ^ n := by
  obtain ⟨N, hN⟩ := coef_pow_lt_two_pow p.length (coefSum p)
  exact ⟨N, fun n hn => Nat.lt_of_le_of_lt (eval_le_coefSum_mul_pow p n) (hN n hn)⟩

/-! ### Pigeonhole on an interval -/

theorem exists_unhit (g : Nat → Nat) : ∀ (k : Nat) (L : List Nat) (lo : Nat), L.length < k →
    (∀ a b, lo ≤ a → a < lo + k → lo ≤ b → b < lo + k → g a = g b → a = b) →
    ∃ c, lo ≤ c ∧ c < lo + k ∧ g c ∉ L
  | 0, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | k + 1, L, lo, hL, hinj => by
      by_cases hc : g (lo + k) ∈ L
      · have hlen : (L.erase (g (lo + k))).length < k := by
          have := List.length_pos_of_mem hc
          rw [List.length_erase_of_mem hc]
          omega
        obtain ⟨c, hlo, hlt, hnot⟩ := exists_unhit g k (L.erase (g (lo + k))) lo hlen
          (fun a b ha1 ha2 hb1 hb2 => hinj a b ha1 (by omega) hb1 (by omega))
        refine ⟨c, hlo, by omega, fun hmem => hnot ?_⟩
        have hne : g c ≠ g (lo + k) := fun he => by
          have := hinj c (lo + k) hlo (by omega) (by omega) (by omega) he
          omega
        exact (List.mem_erase_of_ne hne).mpr hmem
      · exact ⟨lo + k, by omega, by omega, hc⟩

/-! ### Certificate tapes -/

/-- The tape the one-query verifier asks about on the empty input and certificate `w`. -/
def queryCode (w : BitString) : Nat := tapeCode (initTape (encodeSD [] w))

theorem bitToSymbol_inj {a b : Bool} (h : bitToSymbol a = bitToSymbol b) : a = b := by
  cases a <;> cases b <;> simp [bitToSymbol] at h ⊢

theorem map_bitToSymbol_inj : ∀ {v w : BitString}, v.map bitToSymbol = w.map bitToSymbol → v = w
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | a :: v, b :: w, h => by
      simp only [List.map, List.cons.injEq] at h
      rw [bitToSymbol_inj h.1, map_bitToSymbol_inj h.2]

theorem queryCode_inj {v w : BitString} (h : queryCode v = queryCode w) : v = w := by
  have h1 := tapeCode_inj h
  have h2 : (initTape (encodeSD [] v)).right = (initTape (encodeSD [] w)).right := by rw [h1]
  simp only [encodeSD, dbl, List.nil_append, initTape, List.map, List.cons.injEq, true_and] at h2
  exact map_bitToSymbol_inj h2

theorem tapeLength_queryTape (w : BitString) : tapeLength (initTape (encodeSD [] w)) = w.length + 2 := by
  show tapeLength (initTape (false :: true :: w)) = w.length + 2
  simp [initTape, tapeLength]

theorem exists_free_cert (n : Nat) (Q : List Nat) (hQ : Q.length < 2 ^ n) :
    ∃ w : BitString, w.length = n ∧ queryCode w ∉ Q := by
  have hpos : 0 < 2 ^ n := Nat.pow_pos (by omega)
  obtain ⟨c, hlo, hlt, hnot⟩ := exists_unhit (fun c => queryCode (wordDecode c)) (2 ^ n) Q (2 ^ n - 1) hQ
    (fun a b _ _ _ _ he => by
      have := queryCode_inj he
      have := congrArg wordCode this
      rwa [wordCode_decode, wordCode_decode] at this)
  refine ⟨wordDecode c, ?_, hnot⟩
  have hb := wordCode_length_bounds (wordDecode c)
  rw [wordCode_decode] at hb
  have hle : (wordDecode c).length ≤ n := (wordDecode_length_bound c n).mpr (by rw [Nat.pow_succ]; omega)
  have hge : n ≤ (wordDecode c).length := by
    have : 2 ^ n < 2 ^ ((wordDecode c).length + 1) := by omega
    have := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp this
    omega
  omega

/-! ### The separation instances -/

@[irreducible] def sepVerifier : Nat := encodeOracleTM ⟨1, queryMachine⟩

def sepInstance (n : Nat) : BitString := instanceWord sepVerifier 0 n (2 * n + 3)

theorem parseU_sepInstance (n : Nat) : parseU (sepInstance n) = some ⟨sepVerifier, [], n⟩ := by
  rw [sepInstance, parseU_instanceWord, wordDecode_zero]

theorem decodeOracleTM_sepVerifier : decodeOracleTM sepVerifier = some ⟨1, queryMachine⟩ := by
  unfold sepVerifier
  exact decodeOracleTM_encodeOracleTM _

theorem sepInstance_length_ge (n : Nat) : 2 * n + 3 ≤ (sepInstance n).length := by
  rw [sepInstance, instanceWord_length]
  omega

theorem tri_le_sq : ∀ x, tri x ≤ x * x
  | 0 => Nat.le_refl _
  | x + 1 => by
      have := tri_le_sq x
      simp only [tri]
      have h : (x + 1) * (x + 1) = x * x + x + x + 1 := by
        rw [Nat.mul_add, Nat.add_mul, Nat.add_mul]
        omega
      omega

theorem pairCode_succ_le_sq (a b : Nat) : pairCode a b + 1 ≤ (a + b + 1) * (a + b + 1) := by
  unfold pairCode
  have := tri_le_sq (a + b)
  have h : (a + b + 1) * (a + b + 1) = (a + b) * (a + b) + (a + b) + (a + b) + 1 := by
    rw [Nat.mul_add, Nat.add_mul, Nat.add_mul]
    omega
  omega

theorem sq_le_two_pow (x : Nat) : x * x ≤ 2 ^ (2 * x) := by
  have h : x ≤ 2 ^ x := Nat.le_of_lt Nat.lt_two_pow_self
  have := Nat.mul_le_mul h h
  rw [← Nat.pow_add] at this
  rw [Nat.two_mul]
  exact this

theorem wordDecode_length_le_of_le (m k : Nat) (h : m + 1 ≤ 2 ^ k) : (wordDecode m).length ≤ k := by
  have hb := (wordCode_length_bounds (wordDecode m)).1
  rw [wordCode_decode] at hb
  exact (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp (Nat.le_trans hb h)

/-- Stated for an arbitrary verifier code so that no closed numeral is ever
evaluated by the kernel. -/
theorem instanceWord_length_le (v n : Nat) :
    (instanceWord v 0 n (2 * n + 3)).length ≤ 6 * n + (4 * (pairCode v 0 + 1) + 5) := by
  rw [instanceWord_length]
  have hh : (headerWord v 0 n).length ≤ 2 * (pairCode v 0 + n + 1) := by
    rw [headerWord]
    apply wordDecode_length_le_of_le
    exact Nat.le_trans (pairCode_succ_le_sq _ _) (sq_le_two_pow _)
  omega

theorem sepInstance_length_poly : ∃ c, ∀ n, (sepInstance n).length ≤ 6 * n + c :=
  ⟨_, instanceWord_length_le sepVerifier⟩

/-- The additive constant of the linear length bound, kept opaque so that the
kernel never evaluates the verifier code. -/
noncomputable def sepConst : Nat := Classical.choose sepInstance_length_poly

theorem sepInstance_length_le (n : Nat) : (sepInstance n).length ≤ 6 * n + sepConst :=
  Classical.choose_spec sepInstance_length_poly n

theorem decideU_sepInstance (O : Nat → Bool) (n : Nat) (hn : 1 ≤ n) :
    decideU O (sepInstance n) = true ↔ ∃ w, w.length = n ∧ O (queryCode w) = true := by
  rw [decideU_iff]
  constructor
  · rintro ⟨i, hi, V, hV, _, w, hw, hacc⟩
    rw [parseU_sepInstance] at hi
    obtain rfl := Option.some.inj hi
    dsimp only at hV hw hacc
    rw [decodeOracleTM_sepVerifier] at hV
    obtain rfl := Option.some.inj hV
    dsimp only at hacc
    refine ⟨w, hw, ?_⟩
    rw [verifierAccepts_queryMachine O [] w n hn] at hacc
    exact hacc
  · rintro ⟨w, hw, hO⟩
    refine ⟨⟨sepVerifier, [], n⟩, parseU_sepInstance n, ⟨1, queryMachine⟩, decodeOracleTM_sepVerifier,
      ?_, w, hw, ?_⟩
    · have := sepInstance_length_ge n
      simp only [List.length_nil, Nat.mul_zero, Nat.zero_add]
      exact this
    · show verifierAccepts O queryMachine [] w n = true
      rw [verifierAccepts_queryMachine O [] w n hn]
      exact hO

/-- The instance parameter of a stage: above a floor, positive, and with the
program's clock on its instance below `2^n`. -/
theorem exists_stage_n (P : OProgram) (lo : Nat) :
    ∃ n, lo ≤ n ∧ 1 ≤ n ∧ Polynomial.eval P.2 (sepInstance n).length < 2 ^ n := by
  obtain ⟨N, hN⟩ := eval_lt_two_pow_eventually (Polynomial.compose P.2 [sepConst, 6])
  refine ⟨max (max lo 1) N, by omega, by omega, ?_⟩
  have h1 := hN (max (max lo 1) N) (by omega)
  rw [Polynomial.eval_compose] at h1
  have h2 : Polynomial.eval [sepConst, 6] (max (max lo 1) N) = 6 * max (max lo 1) N + sepConst := by
    show sepConst + max (max lo 1) N * (6 + max (max lo 1) N * 0) = _
    rw [Nat.mul_zero, Nat.add_zero, Nat.mul_comm]
    omega
  rw [h2] at h1
  exact Nat.lt_of_le_of_lt (Polynomial.eval_mono P.2 (sepInstance_length_le _)) h1

/-! ### Stages -/

noncomputable def chooseN (P : OProgram) (lo : Nat) : Nat := Classical.choose (exists_stage_n P lo)

theorem chooseN_spec (P : OProgram) (lo : Nat) :
    lo ≤ chooseN P lo ∧ 1 ≤ chooseN P lo ∧
      Polynomial.eval P.2 (sepInstance (chooseN P lo)).length < 2 ^ chooseN P lo :=
  Classical.choose_spec (exists_stage_n P lo)

noncomputable def chooseW (n : Nat) (Q : List Nat) (h : Q.length < 2 ^ n) : BitString :=
  Classical.choose (exists_free_cert n Q h)

theorem chooseW_spec (n : Nat) (Q : List Nat) (h : Q.length < 2 ^ n) :
    (chooseW n Q h).length = n ∧ queryCode (chooseW n Q h) ∉ Q :=
  Classical.choose_spec (exists_free_cert n Q h)

/-- The oracle so far (accepted tape codes), the first length still free,
this stage's instance parameter, and the certificate this stage added. -/
structure Stage where
  accepted : List Nat
  next : Nat
  n : Nat
  added : Option BitString

def stageOracle (st : Stage) : Nat → Bool := fun code => decide (code ∈ st.accepted)

/-- The run of program `P` on the stage instance `n` with the stage oracle. -/
def stageRun (st : Stage) (P : OProgram) (n : Nat) : Config P.1.1 :=
  stepsO (stageOracle st) P.1.2 (initConfig P.1.2.tm (sepInstance n))
    (Polynomial.eval P.2 (sepInstance n).length)

def stageQueries (st : Stage) (P : OProgram) (n : Nat) : List Nat :=
  queriesO (stageOracle st) P.1.2 (initConfig P.1.2.tm (sepInstance n))
    (Polynomial.eval P.2 (sepInstance n).length)

theorem stageQueries_length (st : Stage) (P : OProgram) (n : Nat) :
    (stageQueries st P n).length ≤ Polynomial.eval P.2 (sepInstance n).length :=
  queriesO_length _ _ _ _

theorem stageQueries_lt (st : Stage) (P : OProgram) :
    (stageQueries st P (chooseN P st.next)).length < 2 ^ chooseN P st.next :=
  Nat.lt_of_le_of_lt (stageQueries_length st P _) (chooseN_spec P st.next).2.2

/-- The floor after a valid stage: above every tape the stage run touched. -/
noncomputable def stageNext (st : Stage) (P : OProgram) : Nat :=
  (sepInstance (chooseN P st.next)).length + Polynomial.eval P.2 (sepInstance (chooseN P st.next)).length + 1

noncomputable def stageStep (k : Nat) (st : Stage) : Stage :=
  match decodeOProgram k with
  | none => { accepted := st.accepted, next := st.next, n := 0, added := none }
  | some P =>
      if (stageRun st P (chooseN P st.next)).state.isAccept then
        { accepted := st.accepted, next := stageNext st P, n := chooseN P st.next, added := none }
      else
        { accepted := queryCode (chooseW (chooseN P st.next) (stageQueries st P (chooseN P st.next))
            (stageQueries_lt st P)) :: st.accepted,
          next := stageNext st P, n := chooseN P st.next,
          added := some (chooseW (chooseN P st.next) (stageQueries st P (chooseN P st.next))
            (stageQueries_lt st P)) }

noncomputable def stages : Nat → Stage
  | 0 => { accepted := [], next := 1, n := 0, added := none }
  | k + 1 => stageStep k (stages k)

open Classical in
/-- ⭐ The separation oracle: the union of all stages. -/
noncomputable def sepOracle (code : Nat) : Bool := decide (∃ k, code ∈ (stages k).accepted)

/-! ### Stage invariants -/

theorem stageNext_ge (st : Stage) (P : OProgram) : 2 * chooseN P st.next + 4 ≤ stageNext st P := by
  unfold stageNext
  have := sepInstance_length_ge (chooseN P st.next)
  omega

theorem stageStep_next (k : Nat) (st : Stage) : st.next ≤ (stageStep k st).next := by
  unfold stageStep
  cases decodeOProgram k with
  | none => exact Nat.le_refl _
  | some P =>
      dsimp only
      have hn := (chooseN_spec P st.next).1
      have hz := stageNext_ge st P
      by_cases hacc : (stageRun st P (chooseN P st.next)).state.isAccept = true
      · rw [if_pos hacc]
        show st.next ≤ stageNext st P
        omega
      · rw [if_neg hacc]
        show st.next ≤ stageNext st P
        omega

theorem stageStep_accepted (k : Nat) (st : Stage) (c : Nat) (hc : c ∈ st.accepted) :
    c ∈ (stageStep k st).accepted := by
  unfold stageStep
  cases decodeOProgram k with
  | none => exact hc
  | some P =>
      dsimp only
      by_cases hacc : (stageRun st P (chooseN P st.next)).state.isAccept = true
      · rw [if_pos hacc]
        exact hc
      · rw [if_neg hacc]
        exact List.mem_cons_of_mem _ hc

theorem stageStep_n_lt_next (k : Nat) (st : Stage) (h : st.n < st.next) :
    (stageStep k st).n < (stageStep k st).next := by
  unfold stageStep
  cases decodeOProgram k with
  | none => dsimp only; omega
  | some P =>
      dsimp only
      have hz := stageNext_ge st P
      by_cases hacc : (stageRun st P (chooseN P st.next)).state.isAccept = true
      · rw [if_pos hacc]
        show chooseN P st.next < stageNext st P
        omega
      · rw [if_neg hacc]
        show chooseN P st.next < stageNext st P
        omega

/-- What a stage adds: nothing, or one certificate of the stage's length,
at least the previous floor long, and shorter than the new floor. -/
theorem stageStep_added (k : Nat) (st : Stage) :
    ((stageStep k st).added = none ∧ (stageStep k st).accepted = st.accepted) ∨
    (∃ w, (stageStep k st).added = some w ∧ (stageStep k st).accepted = queryCode w :: st.accepted ∧
      w.length = (stageStep k st).n ∧ st.next ≤ w.length ∧ w.length + 2 < (stageStep k st).next) := by
  unfold stageStep
  cases decodeOProgram k with
  | none => exact Or.inl ⟨rfl, rfl⟩
  | some P =>
      dsimp only
      have hn := (chooseN_spec P st.next).1
      have hz := stageNext_ge st P
      have hw := (chooseW_spec (chooseN P st.next) (stageQueries st P (chooseN P st.next))
        (stageQueries_lt st P)).1
      by_cases hacc : (stageRun st P (chooseN P st.next)).state.isAccept = true
      · rw [if_pos hacc]
        exact Or.inl ⟨rfl, rfl⟩
      · rw [if_neg hacc]
        refine Or.inr ⟨_, rfl, rfl, hw, ?_, ?_⟩
        · rw [hw]; exact hn
        · show _ + 2 < stageNext st P
          rw [hw]
          omega

/-- The stage parameter of a valid stage. -/
noncomputable def stageN (k : Nat) (P : OProgram) : Nat := chooseN P (stages k).next

theorem stageN_spec (k : Nat) (P : OProgram) :
    (stages k).next ≤ stageN k P ∧ 1 ≤ stageN k P ∧
      Polynomial.eval P.2 (sepInstance (stageN k P)).length < 2 ^ stageN k P :=
  chooseN_spec P (stages k).next

/-- The complete record of a valid stage. -/
theorem stages_succ_valid (k : Nat) (P : OProgram) (hk : decodeOProgram k = some P) :
    (stages (k + 1)).n = stageN k P ∧
    (stages (k + 1)).next = (sepInstance (stageN k P)).length +
      Polynomial.eval P.2 (sepInstance (stageN k P)).length + 1 ∧
    ((stages (k + 1)).added = none ↔ (stageRun (stages k) P (stageN k P)).state.isAccept = true) ∧
    (∀ w, (stages (k + 1)).added = some w → w.length = stageN k P ∧
      queryCode w ∉ stageQueries (stages k) P (stageN k P) ∧
      (stages (k + 1)).accepted = queryCode w :: (stages k).accepted) ∧
    ((stages (k + 1)).added = none → (stages (k + 1)).accepted = (stages k).accepted) := by
  have hst : stages (k + 1) = stageStep k (stages k) := rfl
  rw [hst]
  unfold stageStep stageN stageNext
  rw [hk]
  dsimp only
  by_cases hacc : (stageRun (stages k) P (chooseN P (stages k).next)).state.isAccept = true
  · rw [if_pos hacc]
    refine ⟨rfl, rfl, ⟨fun _ => hacc, fun _ => rfl⟩, ?_, fun _ => rfl⟩
    intro w hw
    simp at hw
  · rw [if_neg hacc]
    refine ⟨rfl, rfl, ⟨(fun h => by simp at h), fun h => absurd h hacc⟩, ?_, (fun h => by simp at h)⟩
    intro w hw
    obtain rfl := Option.some.inj hw
    exact ⟨(chooseW_spec _ _ _).1, (chooseW_spec _ _ _).2, rfl⟩

theorem stages_next_mono : ∀ j k, j ≤ k → (stages j).next ≤ (stages k).next := by
  intro j k hjk
  induction k with
  | zero =>
      have : j = 0 := by omega
      subst this
      exact Nat.le_refl _
  | succ k ih =>
      rcases Nat.lt_or_eq_of_le hjk with h | h
      · exact Nat.le_trans (ih (by omega)) (stageStep_next k (stages k))
      · subst h; exact Nat.le_refl _

theorem stages_accepted_mono : ∀ j k, j ≤ k → ∀ c, c ∈ (stages j).accepted → c ∈ (stages k).accepted := by
  intro j k hjk
  induction k with
  | zero =>
      have : j = 0 := by omega
      subst this
      exact fun _ h => h
  | succ k ih =>
      rcases Nat.lt_or_eq_of_le hjk with h | h
      · exact fun c hc => stageStep_accepted k (stages k) c (ih (by omega) c hc)
      · subst h; exact fun _ h => h

theorem stages_n_lt_next : ∀ k, (stages k).n < (stages k).next
  | 0 => Nat.zero_lt_one
  | k + 1 => stageStep_n_lt_next k (stages k) (stages_n_lt_next k)

/-- Every accepted code was added by some stage. -/
theorem stages_accepted_source : ∀ k, ∀ c ∈ (stages k).accepted,
    ∃ i, i < k ∧ ∃ w, c = queryCode w ∧ (stages (i + 1)).added = some w ∧
      c ∈ (stages (i + 1)).accepted ∧
      w.length = (stages (i + 1)).n ∧ (stages i).next ≤ w.length ∧ w.length + 2 < (stages (i + 1)).next
  | 0, _, h => absurd h List.not_mem_nil
  | k + 1, c, hc => by
      have hk1 : stages (k + 1) = stageStep k (stages k) := rfl
      rcases stageStep_added k (stages k) with ⟨_, heq⟩ | ⟨w, hw, heq, hlen, hlo, hhi⟩
      · rw [hk1, heq] at hc
        obtain ⟨i, hi, w, hcw, hadd, hmem, hlen, hlo, hhi⟩ := stages_accepted_source k c hc
        exact ⟨i, by omega, w, hcw, hadd, hmem, hlen, hlo, hhi⟩
      · rw [hk1, heq, List.mem_cons] at hc
        rcases hc with rfl | hc
        · exact ⟨k, Nat.lt_succ_self k, w, rfl, hw, by rw [hk1, heq]; exact List.mem_cons_self, hlen, hlo, hhi⟩
        · obtain ⟨i, hi, w', hcw, hadd, hmem, hlen', hlo', hhi'⟩ := stages_accepted_source k c hc
          exact ⟨i, by omega, w', hcw, hadd, hmem, hlen', hlo', hhi'⟩

theorem stage_added_length (i : Nat) (w : BitString) (h : (stages (i + 1)).added = some w) :
    w.length = (stages (i + 1)).n ∧ (stages i).next ≤ w.length ∧ w.length + 2 < (stages (i + 1)).next := by
  have hi1 : stages (i + 1) = stageStep i (stages i) := rfl
  rcases stageStep_added i (stages i) with ⟨hnone, _⟩ | ⟨w', hw', _, hlen, hlo, hhi⟩
  · rw [hi1, hnone] at h
    cases h
  · rw [hi1, hw'] at h
    obtain rfl := Option.some.inj h
    rw [hi1]
    exact ⟨hlen, hlo, hhi⟩

theorem stage_added_mem (i : Nat) (w : BitString) (h : (stages (i + 1)).added = some w) :
    queryCode w ∈ (stages (i + 1)).accepted := by
  have hi1 : stages (i + 1) = stageStep i (stages i) := rfl
  rcases stageStep_added i (stages i) with ⟨hnone, _⟩ | ⟨w', hw', heq, _, _, _⟩
  · rw [hi1, hnone] at h
    cases h
  · rw [hi1, hw'] at h
    obtain rfl := Option.some.inj h
    rw [hi1, heq]
    exact List.mem_cons_self

/-- Below the floor of stage `k`, the final oracle is the stage oracle. -/
theorem sepOracle_below (k : Nat) (t : Tape) (ht : tapeLength t < (stages k).next) :
    sepOracle (tapeCode t) = stageOracle (stages k) (tapeCode t) := by
  unfold sepOracle stageOracle
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨j, hj⟩
    obtain ⟨i, _, w, hcw, _, hmem, _, hlo, _⟩ := stages_accepted_source j _ hj
    by_cases hik : i + 1 ≤ k
    · exact stages_accepted_mono (i + 1) k hik _ hmem
    · exfalso
      have hlen : tapeLength t = w.length + 2 := by
        rw [queryCode] at hcw
        rw [tapeCode_inj hcw, tapeLength_queryTape]
      have := stages_next_mono k i (by omega)
      omega
  · intro h
    exact ⟨k, h⟩

theorem sepOracle_queryCode_iff (w : BitString) :
    sepOracle (queryCode w) = true ↔ ∃ i, (stages (i + 1)).added = some w := by
  unfold sepOracle
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨j, hj⟩
    obtain ⟨i, _, w', hcw, hadd, _, _, _, _⟩ := stages_accepted_source j _ hj
    rw [queryCode_inj hcw]
    exact ⟨i, hadd⟩
  · rintro ⟨i, hi⟩
    exact ⟨i + 1, stage_added_mem i w hi⟩

/-- A certificate of a valid stage's length was added by that stage. -/
theorem added_unique (k i : Nat) (w : BitString) (hi : (stages (i + 1)).added = some w)
    (hw : w.length = (stages (k + 1)).n) (hk : (stages k).next ≤ (stages (k + 1)).n) : i = k := by
  obtain ⟨_, hlo, hhi⟩ := stage_added_length i w hi
  rcases Nat.lt_trichotomy i k with h | h | h
  · have := stages_next_mono (i + 1) k (by omega)
    omega
  · exact h
  · have := stages_next_mono (k + 1) i (by omega)
    have := stages_n_lt_next (k + 1)
    omega

/-! ### The diagonal argument -/

/-- Locality: the stage run is the run with the final oracle. -/
theorem stage_run_final (k : Nat) (P : OProgram) (hk : decodeOProgram k = some P) :
    stepsO sepOracle P.1.2 (initConfig P.1.2.tm (sepInstance (stageN k P)))
      (Polynomial.eval P.2 (sepInstance (stageN k P)).length) = stageRun (stages k) P (stageN k P) := by
  obtain ⟨_, hnext, _, hadded, hnone⟩ := stages_succ_valid k P hk
  unfold stageRun
  symm
  apply stepsO_congr
  intro x hx
  obtain ⟨t, rfl, ht⟩ := queriesO_short _ _ _ _ x hx
  have hinit : tapeLength (initConfig P.1.2.tm (sepInstance (stageN k P))).tape ≤
      (sepInstance (stageN k P)).length + 1 := tapeLength_initTape _
  have hlt : tapeLength t < (stages (k + 1)).next := by
    rw [hnext]
    omega
  rw [sepOracle_below (k + 1) t hlt]
  unfold stageOracle
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  cases hadd : (stages (k + 1)).added with
  | none => rw [hnone hadd]
  | some w =>
      obtain ⟨_, hnq, heq⟩ := hadded w hadd
      rw [heq, List.mem_cons]
      constructor
      · exact Or.inr
      · rintro (h | h)
        · exact absurd (h ▸ hx) hnq
        · exact h

/-- ⭐ No clocked oracle program decides the universal language relative to
`sepOracle`: the relativized reading of "P ≠ NP" for this oracle. -/
theorem sepOracle_no_decider : ¬ HasOracleDecider sepOracle (decideU sepOracle) := by
  rintro ⟨k, hk⟩
  cases hP : decodeOProgram k with
  | none =>
      have := hk []
      simp [agreesCodeO, hP] at this
  | some P =>
      obtain ⟨hn, _, hnone_iff, hadded, _⟩ := stages_succ_valid k P hP
      have hspec := stageN_spec k P
      have h := hk (sepInstance (stageN k P))
      simp only [agreesCodeO, hP, agreesAtO, runStateO] at h
      rw [stage_run_final k P hP] at h
      have hdec := decideU_sepInstance sepOracle (stageN k P) hspec.2.1
      cases hs : (stageRun (stages k) P (stageN k P)).state with
      | running q =>
          rw [hs] at h
          simp [MachineState.isHalted] at h
      | halted halt =>
          rw [hs] at h
          cases halt with
          | accept =>
              have hnone' : (stages (k + 1)).added = none := hnone_iff.mpr (by rw [hs]; rfl)
              have hfalse : decideU sepOracle (sepInstance (stageN k P)) = false := by
                cases hd : decideU sepOracle (sepInstance (stageN k P)) with
                | false => rfl
                | true =>
                    obtain ⟨w, hw, hO⟩ := hdec.mp hd
                    obtain ⟨i, hi⟩ := (sepOracle_queryCode_iff w).mp hO
                    have hik := added_unique k i w hi (by rw [hn]; exact hw) (by rw [hn]; exact hspec.1)
                    subst hik
                    rw [hi] at hnone'
                    cases hnone'
              rw [hfalse] at h
              simp [MachineState.isHalted, MachineState.isAccept] at h
          | reject =>
              have hne : (stages (k + 1)).added ≠ none := fun h0 => by
                have := hnone_iff.mp h0
                rw [hs] at this
                simp [MachineState.isAccept] at this
              obtain ⟨w, hw⟩ : ∃ w, (stages (k + 1)).added = some w := by
                cases hadd : (stages (k + 1)).added with
                | none => exact absurd hadd hne
                | some w => exact ⟨w, rfl⟩
              have htrue : decideU sepOracle (sepInstance (stageN k P)) = true :=
                hdec.mpr ⟨w, by rw [(hadded w hw).1], (sepOracle_queryCode_iff w).mpr ⟨k, hw⟩⟩
              rw [htrue] at h
              simp [MachineState.isHalted, MachineState.isAccept] at h

end PNP.Complexity.Oracle
