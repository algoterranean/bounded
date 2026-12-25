import Std

/-!
Paper III: concrete standard arithmetic, raw scan, and residue compilers.
Finite functions on Fin are actual fixed-size tables. No model construction or
old-language V0 internal proof is silently assumed.
-/
namespace ATGPaperIIITrace

def bitNat (b : Bool) : Nat := if b then 1 else 0

theorem bitNat_le (b : Bool) : bitNat b ≤ 1 := by cases b <;> decide

/-- Actual complete prefix residue table, exactly r+1 entries. -/
structure Prefix (m r : Nat) (xs : Fin r → Bool) where
  row : Fin (r+1) → Fin m
  init : (row ⟨0, by omega⟩).val = 0
  update : ∀ i : Fin r,
    (row i.succ).val = ((row i.castSucc).val + bitNat (xs i)) % m

def carry {m r : Nat} {xs : Fin r → Bool} (low : Prefix m r xs) (i : Fin r) : Bool :=
  decide (m ≤ (low.row i.castSucc).val + bitNat (xs i))

theorem carry_decompose {m l : Nat} (_hm : 0 < m) (hl : l < m) (b : Bool) :
    l + bitNat b = m * bitNat (decide (m ≤ l + bitNat b)) + (l + bitNat b) % m := by
  have hb := bitNat_le b
  by_cases h : m ≤ l + bitNat b
  · have he : l + bitNat b = m := by omega
    rw [show decide (m ≤ l + bitNat b) = true from decide_eq_true h, he]
    simp [bitNat]
  · have ht : l + bitNat b < m := by omega
    rw [show decide (m ≤ l + bitNat b) = false from decide_eq_false h, Nat.mod_eq_of_lt ht]
    simp [bitNat]

theorem combined_bound {m p l h : Nat} (hl : l < m) (hh : h < p) :
    l + m*h < m*p := by
  have h1 : h+1 ≤ p := by omega
  have h2 : m*(h+1) ≤ m*p := Nat.mul_le_mul_left m h1
  rw [Nat.mul_succ] at h2
  omega

theorem radix_mod {m p a h : Nat} (hp : 0 < p) (ha : a < m) :
    (a + m*h) % (m*p) = a + m*(h%p) := by
  have hprod : 0 < m*p := Nat.mul_pos (by omega) hp
  have hmp : m ≤ m*p := by
    simpa using Nat.mul_le_mul_left m hp
  have hab : a < m*p := by omega
  have hbound := combined_bound (m:=m) (p:=p) ha (Nat.mod_lt h hp)
  rw [Nat.add_mod, Nat.mod_eq_of_lt hab, Nat.mul_mod_mul_left,
    Nat.mod_eq_of_lt hbound]

theorem combine_step {m p l h : Nat} (hm : 0 < m) (hp : 0 < p)
    (hl : l < m) (b : Bool) :
    (((l + m*h) + bitNat b) % (m*p)) =
      (l + bitNat b)%m +
      m*((h + bitNat (decide (m ≤ l + bitNat b)))%p) := by
  have hc := carry_decompose hm hl b
  have hl' : (l + bitNat b)%m < m := Nat.mod_lt _ hm
  have he : l + m*h + bitNat b =
      (l + bitNat b)%m + m*(h + bitNat (decide (m ≤ l + bitNat b))) := by
    rw [Nat.mul_add]
    omega
  rw [he, radix_mod hp hl']

/-- Combine a genuine low-radix table and a genuine carry table, no new scan. -/
def combine {m p r : Nat} {xs : Fin r → Bool} (hm : 0 < m) (hp : 0 < p)
    (low : Prefix m r xs) (high : Prefix p r (carry low)) : Prefix (m*p) r xs where
  row := fun j => ⟨(low.row j).val + m*(high.row j).val,
    combined_bound (low.row j).isLt (high.row j).isLt⟩
  init := by
    change (low.row ⟨0, by omega⟩).val + m*(high.row ⟨0, by omega⟩).val = 0
    rw [low.init,high.init]
    simp
  update := by
    intro i
    change (low.row i.succ).val + m*(high.row i.succ).val =
      ((low.row i.castSucc).val + m*(high.row i.castSucc).val + bitNat (xs i)) % (m*p)
    rw [low.update,high.update,carry]
    exact (combine_step hm hp (low.row i.castSucc).isLt (xs i)).symm

/-- Repeated actual radix scans of carry bits, all at the original request length.
    The available prime scan function is an explicit parameter. -/
def primePower (p r : Nat) (hp : 0 < p)
    (primeScan : (ys : Fin r → Bool) → Prefix p r ys) :
    (e : Nat) → (xs : Fin r → Bool) → Prefix (p^e) r xs
  | 0, xs =>
    { row := fun _ => ⟨0, by simp⟩
      init := rfl
      update := by intro i; change 0 = (0 + bitNat (xs i)) % p^0; rw [Nat.pow_zero, Nat.mod_one] }
  | e+1, xs =>
    let lower := primePower p r hp primeScan e xs
    let higher := primeScan (carry lower)
    Nat.pow_succ p e ▸ combine (Nat.pow_pos hp) hp lower higher

/-- Divisibility projection is a direct table operation. -/
def project {m n r : Nat} {xs : Fin r → Bool} (hn : 0 < n) (hdiv : n ∣ m)
    (src : Prefix m r xs) : Prefix n r xs where
  row := fun j => ⟨(src.row j).val % n, Nat.mod_lt _ hn⟩
  init := by
    change (src.row ⟨0, by omega⟩).val % n = 0
    rw [src.init]
    simp
  update := by
    intro i
    change (src.row i.succ).val % n =
      (((src.row i.castSucc).val % n) + bitNat (xs i)) % n
    rw [src.update, Nat.mod_mod_of_dvd _ hdiv, Nat.mod_add_mod]


/-- Existence form uses the assumed actual prefix grant once per radix level;
    no invocation of an independently computed higher-radix scan. -/
theorem primePower_exists (p r : Nat) (hp : 0 < p)
    (available : ∀ ys : Fin r → Bool, Nonempty (Prefix p r ys)) :
    ∀ e (xs : Fin r → Bool), Nonempty (Prefix (p^e) r xs) := by
  intro e xs
  induction e with
  | zero =>
    exact ⟨{row := fun _ => ⟨0, by simp⟩,
            init := rfl,
            update := by intro i; change 0 = (0+bitNat (xs i)) % p^0; rw [Nat.pow_zero,Nat.mod_one]}⟩
  | succ e ih =>
    obtain ⟨lower⟩ := ih
    obtain ⟨higher⟩ := available (carry lower)
    exact ⟨Nat.pow_succ p e ▸ combine (Nat.pow_pos hp) hp lower higher⟩

/- Standard-number counterpart of the actual old-language bit-length graph. -/
def bitlen (z : Nat) : Nat := if z = 0 then 0 else z.log2+1

def BLGraph (z h : Nat) : Prop :=
  (z=0 ∧ h=0) ∨ (0<z ∧ 1≤h ∧ h≤2*z ∧
    ∃ v, v≤2*z ∧ v=2^h ∧ z<v)

theorem bitlen_positive {z : Nat} (hz : 0<z) : 1 ≤ bitlen z := by
  simp [bitlen, Nat.ne_of_gt hz]

theorem bitlen_bracket {z : Nat} (hz : 0<z) :
    z < 2^(bitlen z) ∧ 2^(bitlen z) ≤ 2*z := by
  rw [bitlen, if_neg (Nat.ne_of_gt hz)]
  constructor
  · exact Nat.lt_log2_self
  · rw [Nat.pow_succ,Nat.mul_comm]
    exact Nat.mul_le_mul_left 2 (Nat.log2_self_le (Nat.ne_of_gt hz))

theorem BLGraph_total (z : Nat) : BLGraph z (bitlen z) := by
  by_cases hz : z=0
  · exact Or.inl ⟨hz,by simp [bitlen,hz]⟩
  · have hp : 0<z := Nat.pos_of_ne_zero hz
    have hbr := bitlen_bracket hp
    have hle : bitlen z ≤ 2*z := by
      rw [bitlen,if_neg hz]
      have := Nat.log2_le_self z
      omega
    exact Or.inr ⟨hp,bitlen_positive hp,hle,2^(bitlen z),hbr.2,rfl,hbr.1⟩

theorem BLGraph_unique {z h : Nat} (H : BLGraph z h) : h=bitlen z := by
  rcases H with ⟨hz,hh⟩ | ⟨hz,hpos,hle,v,hv,e,hlt⟩
  · simp [hz,hh,bitlen]
  · subst v
    have he : h = (h-1)+1 := by omega
    have hb : 2^(h-1) ≤ z := by
      have hh : 2^h = 2^(h-1)*2 := by
        conv => lhs; rw [he]
        rw [Nat.pow_succ]
      rw [hh] at hv
      omega
    have ht : z<2^((h-1)+1) := by simpa only [← he] using hlt
    have hl := (Nat.log2_eq_iff (Nat.ne_of_gt hz)).2 ⟨hb,ht⟩
    rw [bitlen,if_neg (Nat.ne_of_gt hz),hl]
    omega

theorem bitlen_le_of_lt_pow {z h : Nat} (H : z < 2^h) : bitlen z ≤ h := by
  by_cases hz : z=0
  · simp [hz,bitlen]
  · have hh := (Nat.log2_lt hz).2 H
    rw [bitlen,if_neg hz]
    omega

theorem bitlen_ge_of_pow_le {z h : Nat} (H : 2^h ≤ z) : h+1 ≤ bitlen z := by
  have hp : 0<z := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide : 0<2)) H
  have hh := (Nat.le_log2 (Nat.ne_of_gt hp)).2 H
  rw [bitlen,if_neg (Nat.ne_of_gt hp)]
  omega

def Guard (i j r x : Nat) : Prop :=
  r≤x ∧ bitlen r ^ j ≤ bitlen x ^ i

/-- Genuine standard arithmetic padding inequality in the manuscript. -/
theorem polynomial_host_padding {i j r x D K r' : Nat}
    (hr : 0<r) (hD : 0<D) (hKD : D≤K)
    (hscale : (3*D)^j ≤ K^i)
    (hg : Guard i j r x) (hreq : r'≤(2*r+2)^D) :
    Guard i j r' ((2*x+2)^K) := by
  have hx : 0<x := Nat.lt_of_lt_of_le hr hg.1
  have hk : 0<K := Nat.lt_of_lt_of_le hD hKD
  have hlenR := bitlen_bracket hr
  have hlenX := bitlen_bracket hx
  have hpos := bitlen_positive hr
  have hbase : 2*r+2 < 2^(bitlen r+2) := by
    rw [Nat.pow_add]
    simp only [show 2^2=4 by decide]
    omega
  have hpow := Nat.pow_lt_pow_left hbase (Nat.ne_of_gt hD)
  rw [← Nat.pow_mul] at hpow
  have hR : bitlen r' ≤ (bitlen r+2)*D :=
    bitlen_le_of_lt_pow (Nat.lt_of_le_of_lt hreq hpow)
  have hRh : bitlen r' ≤ (3*D)*bitlen r := by
    have he : bitlen r+2 ≤ 3*bitlen r := by omega
    exact Nat.le_trans hR (by
      have hh := Nat.mul_le_mul_right D he
      simpa [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hh)
  have hxbase : 2^(bitlen x) ≤ 2*x+2 := Nat.le_trans hlenX.2 (by omega)
  have hxpow := Nat.pow_le_pow_left hxbase K
  rw [← Nat.pow_mul] at hxpow
  have hX := bitlen_ge_of_pow_le hxpow
  have hX' : K*bitlen x ≤ bitlen ((2*x+2)^K) := by
    rw [Nat.mul_comm]
    omega
  constructor
  · have hsub : 2*r+2 ≤ 2*x+2 := by have hh := hg.1; omega
    have hp1 := Nat.pow_le_pow_left hsub D
    have hp2 := Nat.pow_le_pow_right (show 0<2*x+2 by omega) hKD
    exact Nat.le_trans hreq (Nat.le_trans hp1 hp2)
  · calc
      bitlen r' ^ j ≤ ((3*D)*bitlen r)^j := Nat.pow_le_pow_left hRh j
      _ = (3*D)^j * bitlen r ^ j := Nat.mul_pow _ _ _
      _ ≤ K^i * bitlen x ^ i := Nat.mul_le_mul hscale hg.2
      _ = (K*bitlen x)^i := (Nat.mul_pow _ _ _).symm
      _ ≤ bitlen ((2*x+2)^K)^i := Nat.pow_le_pow_left hX' i

theorem exists_padding_constant {i j D : Nat} (hi : 0<i) :
    ∃ K, D≤K ∧ (3*D)^j ≤ K^i := by
  let K := (3*D)^j + D + 1
  refine ⟨K,by dsimp [K]; omega,?_⟩
  have hk : 0<K := by dsimp [K]; omega
  have hl : (3*D)^j ≤ K := by dsimp [K]; omega
  have hp : K^1 ≤ K^i := Nat.pow_le_pow_right hk hi
  simp at hp
  exact Nat.le_trans hl hp

theorem guard_monotone {i j i' j' r x : Nat}
    (hx : 0<x) (hj : 0<j) (hfrac : i*j' ≤ i'*j)
    (H : Guard i j r x) : Guard i' j' r x := by
  have hb : 0<bitlen x := Nat.lt_of_lt_of_le (by decide) (bitlen_positive hx)
  have H0 := Nat.pow_le_pow_left H.2 j'
  rw [← Nat.pow_mul, ← Nat.pow_mul] at H0
  have H1 := Nat.le_trans H0 (Nat.pow_le_pow_right hb hfrac)
  rw [Nat.mul_comm j j', Nat.pow_mul, Nat.pow_mul] at H1
  exact ⟨H.1, (Nat.pow_le_pow_iff_left (Nat.ne_of_gt hj)).1 H1⟩

theorem full_guard {r x : Nat} (h : r≤x) : Guard 1 1 r x := by
  refine ⟨h,?_⟩
  simp only [Nat.pow_one]
  by_cases hr : r=0
  · simp [hr,bitlen]
  · have hx : 0<x := Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero hr) h
    apply bitlen_le_of_lt_pow
    exact Nat.lt_of_le_of_lt h (bitlen_bracket hx).1

/- Concrete actual 24-bit tautology blocks from the manuscript. -/
def clause0 : List Bool :=
  [false,false,false,false,true,false,true,false,false,true,false,true,
   false,true,true,true,false,false,true,false,true,false,false,true]
def clause1 : List Bool :=
  [false,false,false,false,true,true,true,false,false,true,false,true,
   false,true,false,true,false,false,true,false,true,false,false,true]

theorem clause0_length : clause0.length = 24 := by decide
theorem clause1_length : clause1.length = 24 := by decide

def blockBit (b : Bool) (j : Nat) : Bool :=
  (if b then clause1 else clause0).getD j false

theorem blockBit_sixth (b : Bool) : blockBit b 5 = b := by cases b <;> decide

/-- Data index for a raw position within the requested r blocks. -/
def dataIndex {r : Nat} (t : Fin (24*r)) : Fin r := ⟨t.val/24, by
  have h := t.isLt
  omega⟩

def rawBit {r : Nat} (xs : Fin r → Bool) (t : Fin (24*r)) : Bool :=
  blockBit (xs (dataIndex t)) (t.val%24)

def sensorBit {r : Nat} (xs : Fin r → Bool) (t : Fin (24*r)) : Bool :=
  if t.val%24=5 then rawBit xs t else false

theorem sensorBit_eq {r : Nat} (xs : Fin r → Bool) (t : Fin (24*r)) :
    sensorBit xs t = if t.val%24=5 then xs (dataIndex t) else false := by
  unfold sensorBit rawBit
  split
  · rw [‹t.val%24=5›,blockBit_sixth]
  · rfl

/-- Position of the original prefix residue in each raw step, after the
    initial sentinel move. This includes the exact terminal checkpoint 24*r. -/
def completed {r : Nat} (t : Fin (24*r+1)) : Fin (r+1) :=
  ⟨t.val/24 + (if 6≤t.val%24 then 1 else 0), by
    have hh := t.isLt
    split <;> omega⟩

theorem completed_start {r : Nat} :
    completed (⟨0,by omega⟩ : Fin (24*r+1)) = ⟨0,by omega⟩ := by
  apply Fin.ext
  simp [completed]

theorem completed_checkpoint {r : Nat} (j : Fin (r+1)) :
    completed (⟨24*j.val,by have := j.isLt; omega⟩ : Fin (24*r+1)) = j := by
  apply Fin.ext
  unfold completed
  simp

theorem completed_sixth {r : Nat} (t : Fin (24*r)) (h : t.val%24=5) :
    completed t.castSucc = (dataIndex t).castSucc ∧
      completed t.succ = (dataIndex t).succ := by
  constructor <;> apply Fin.ext
  · change t.val/24 + (if 6≤t.val%24 then 1 else 0) = t.val/24
    simp [h]
  · change (t.val+1)/24 + (if 6≤(t.val+1)%24 then 1 else 0) = t.val/24+1
    have h1 : (t.val+1)/24=t.val/24 := by omega
    have h2 : (t.val+1)%24=6 := by omega
    simp [h1,h2]

theorem completed_other {r : Nat} (t : Fin (24*r)) (h : t.val%24≠5) :
    completed t.succ = completed t.castSucc := by
  apply Fin.ext
  change (t.val+1)/24 + (if 6≤(t.val+1)%24 then 1 else 0) =
    t.val/24 + (if 6≤t.val%24 then 1 else 0)
  split <;> split <;> omega

/-- Actual raw residue table after the one-step left-wall move. All raw
    updates except the sixth bit are identity modulo m. -/
abbrev RawPrefix (m r : Nat) (xs : Fin r → Bool) := Prefix m (24*r) (sensorBit xs)

/-- Construct all actual raw residues from one supplied block checkpoint table. -/
def rawFromPrefix {m r : Nat} {xs : Fin r → Bool} (P : Prefix m r xs) :
    RawPrefix m r xs where
  row := fun t => P.row (completed t)
  init := by
    change (P.row (completed ⟨0,by omega⟩)).val=0
    rw [completed_start]
    exact P.init
  update := by
    intro t
    change (P.row (completed t.succ)).val =
      ((P.row (completed t.castSucc)).val + bitNat (sensorBit xs t)) % m
    rw [sensorBit_eq]
    by_cases h : t.val%24=5
    · rw [if_pos h,(completed_sixth t h).1,(completed_sixth t h).2]
      exact P.update _
    · rw [if_neg h,completed_other t h]
      simp [bitNat,Nat.mod_eq_of_lt (P.row (completed t.castSucc)).isLt]

def rawAt {m r : Nat} {xs : Fin r → Bool}
    (P : RawPrefix m r xs) (t : Nat) : Nat :=
  if h : t < 24*r+1 then (P.row ⟨t,h⟩).val else 0

theorem rawAt_eq {m r : Nat} {xs : Fin r → Bool} (P : RawPrefix m r xs)
    (t : Nat) (ht : t < 24*r+1) : rawAt P t = (P.row ⟨t,ht⟩).val := by
  simp [rawAt,ht]

theorem rawAt_step {m r : Nat} {xs : Fin r → Bool} (P : RawPrefix m r xs)
    (t : Nat) (ht : t < 24*r) :
    rawAt P (t+1) = (rawAt P t + bitNat (sensorBit xs ⟨t,ht⟩)) % m := by
  rw [rawAt_eq P (t+1) (by omega), rawAt_eq P t (by omega)]
  exact P.update ⟨t,ht⟩

theorem rawAt_bound {m r : Nat} {xs : Fin r → Bool} (P : RawPrefix m r xs)
    (t : Nat) (ht : t < 24*r+1) : rawAt P t < m := by
  rw [rawAt_eq P t ht]
  exact (P.row ⟨t,ht⟩).isLt

theorem sensor_at_block {r : Nat} (xs : Fin r → Bool) (i : Fin r) (j : Nat)
    (hj : j<24) (ht : 24*i.val+j<24*r) :
    sensorBit xs ⟨24*i.val+j,ht⟩ = if j=5 then xs i else false := by
  rw [sensorBit_eq]
  have hphase : (24*i.val+j)%24 = j := by omega
  have hidx : dataIndex (⟨24*i.val+j,ht⟩ : Fin (24*r)) = i := by
    apply Fin.ext
    change (24*i.val+j)/24=i.val
    omega
  change (if (24*i.val+j)%24=5 then xs (dataIndex ⟨24*i.val+j,ht⟩) else false) =
    if j=5 then xs i else false
  rw [hphase,hidx]

/-- Local 24-step proof over a supplied raw trace, not over an invented trace. -/
theorem block_effect {m r : Nat} {xs : Fin r → Bool} (P : RawPrefix m r xs)
    (i : Fin r) (j : Nat) (hj : j≤24) :
    rawAt P (24*i.val+j) =
      if j≤5 then rawAt P (24*i.val)
      else (rawAt P (24*i.val) + bitNat (xs i))%m := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hjlt : j<24 := by omega
    have hi := i.isLt
    have htt : 24*i.val+j<24*r := by omega
    have hsmall : j≤24 := by omega
    have hstep := rawAt_step P (24*i.val+j) htt
    rw [sensor_at_block xs i j hjlt htt] at hstep
    have heq : 24*i.val+(j+1)=(24*i.val+j)+1 := by omega
    rw [show 24*i.val+j.succ=(24*i.val+j)+1 by omega,hstep]
    have hbound := rawAt_bound P (24*i.val+j) (by omega)
    by_cases h5 : j=5
    · subst j
      simp [ih hsmall,bitNat] 
    · have hstay : (rawAt P (24*i.val+j) + bitNat (if j=5 then xs i else false)) % m =
          rawAt P (24*i.val+j) := by
        simp [h5,bitNat,Nat.mod_eq_of_lt hbound]
      rw [hstay,ih hsmall]
      by_cases hle : j≤5
      · simp [hle,show j.succ≤5 by omega]
      · simp [hle,show ¬j.succ≤5 by omega]

/-- Read block checkpoints from an actual raw table and verify every block
    recurrence by the supplied-run block-effect proof. -/
def prefixFromRaw {m r : Nat} {xs : Fin r → Bool} (P : RawPrefix m r xs) :
    Prefix m r xs where
  row := fun i => P.row ⟨24*i.val, by have := i.isLt; omega⟩
  init := by
    change (P.row ⟨24*0,by omega⟩).val=0
    exact P.init
  update := by
    intro i
    have hi := i.isLt
    have E := block_effect P i 24 (by decide)
    simp at E
    change (P.row ⟨24*(i.val+1),by omega⟩).val =
      ((P.row ⟨24*i.val,by omega⟩).val+bitNat (xs i)) % m
    have he : 24*(i.val+1)=24*i.val+24 := by omega
    rw [← rawAt_eq P (24*(i.val+1)) (by omega), ← rawAt_eq P (24*i.val) (by omega), he]
    exact E

/-- Guarded raw-prefix existence specification: original host parameter retained,
    exactly r data blocks requested; first left-wall action is separate. -/
def Grant (m i j : Nat) : Prop :=
  ∀ x r, 0<x → Guard i j r x → ∀ xs : Fin r → Bool, Nonempty (RawPrefix m r xs)

theorem grant_divisor {m n i j : Nat} (hn : 0<n) (hd : n∣m) :
    Grant m i j → Grant n i j := by
  intro H x r hx hg xs
  obtain ⟨P⟩ := H x r hx hg xs
  exact ⟨rawFromPrefix (project hn hd (prefixFromRaw P))⟩

/-- Each actual auxiliary carry scan has original length r and original host x.
    This is a proof of the concrete finite-table implication, with no
    polynomial host padding or different guarded scale required. -/
theorem grant_primePower {p i j : Nat} (hp : 0<p) (H : Grant p i j) (e : Nat) :
    Grant (p^e) i j := by
  intro x r hx hg xs
  have avail : ∀ ys : Fin r → Bool, Nonempty (Prefix p r ys) := by
    intro ys
    obtain ⟨P⟩ := H x r hx hg ys
    exact ⟨prefixFromRaw P⟩
  obtain ⟨Q⟩ := primePower_exists p r hp avail e xs
  exact ⟨rawFromPrefix Q⟩

theorem grant_primePower_iff {p i j e : Nat} (hp : 0<p) (he : 0<e) :
    Grant p i j ↔ Grant (p^e) i j := by
  constructor
  · intro H
    exact grant_primePower hp H e
  · have hd : p∣p^e := by
      have hh : e=(e-1)+1 := by omega
      rw [hh,Nat.pow_succ]
      exact Nat.dvd_mul_left _ _
    exact grant_divisor hp hd

/- The manuscript's ten ordinary macro commands, with logical tape roles.
   A raw 96-bit physical native-table decoder is a separate obligation. -/
inductive Command where
  | load (b : Bool)
  | backS
  | beginGate (andMode : Bool)
  | read (selected : Bool)
  | put
  | backD
  | swap
  deriving DecidableEq

structure WorkState where
  source : Nat → Bool
  dest : Nat → Bool
  sh : Nat
  dh : Nat
  andMode : Bool
  acc : Bool

def writeBit (tape : Nat → Bool) (pos : Nat) (b : Bool) : Nat → Bool :=
  fun i => if i=pos then b else tape i

def foldBit (andMode acc b : Bool) : Bool :=
  if andMode then acc && b else acc || b

def action (s : WorkState) : Command → WorkState
  | .load b => {s with source := writeBit s.source s.sh b, sh := s.sh+1}
  | .backS => {s with sh := s.sh-1}
  | .beginGate b => {s with andMode := b, acc := b}
  | .read b => {s with sh := s.sh+1, acc := if b then foldBit s.andMode s.acc (s.source s.sh) else s.acc}
  | .put => {s with dest := writeBit s.dest s.dh s.acc, dh := s.dh+1}
  | .backD => {s with dh := s.dh-1}
  | .swap => {s with source := s.dest, dest := s.source, sh := s.dh, dh := s.sh}

def execute (s : WorkState) : List Command → WorkState
  | [] => s
  | c::cs => execute (action s c) cs

theorem execute_append (s : WorkState) (L K : List Command) :
    execute s (L++K) = execute (execute s L) K := by
  induction L generalizing s with
  | nil => rfl
  | cons c L ih => simp [execute,ih]

def readFold (tape : Nat → Bool) (mode acc : Bool) (head : Nat) : List Bool → Bool
  | [] => acc
  | b::bs => readFold tape mode (if b then foldBit mode acc (tape head) else acc) (head+1) bs

theorem execute_reads (s : WorkState) (bs : List Bool) :
    execute s (bs.map Command.read) =
      {s with sh := s.sh+bs.length, acc := readFold s.source s.andMode s.acc s.sh bs} := by
  induction bs generalizing s with
  | nil => simp [execute,readFold]
  | cons b bs ih =>
    simp [execute,action,ih,readFold,Nat.add_comm,Nat.add_left_comm]

theorem execute_backS (s : WorkState) (k : Nat) :
    execute s (List.replicate k Command.backS) = {s with sh := s.sh-k} := by
  induction k generalizing s with
  | zero => simp [execute]
  | succ k ih =>
    rw [List.replicate_succ]
    simp [execute,action,ih,Nat.sub_sub,Nat.add_comm]

theorem execute_backD (s : WorkState) (k : Nat) :
    execute s (List.replicate k Command.backD) = {s with dh := s.dh-k} := by
  induction k generalizing s with
  | zero => simp [execute]
  | succ k ih =>
    rw [List.replicate_succ]
    simp [execute,action,ih,Nat.sub_sub,Nat.add_comm]

structure Gate where
  andMode : Bool
  select : List Bool

def gateStream (g : Gate) : List Command :=
  [.beginGate g.andMode] ++ g.select.map Command.read ++
    List.replicate g.select.length .backS ++ [.put]

def gateVal (source : Nat→Bool) (g : Gate) : Bool :=
  readFold source g.andMode g.andMode 0 g.select

theorem gateStream_length (g : Gate) :
    (gateStream g).length = 2*g.select.length+2 := by
  simp [gateStream]
  omega

theorem gate_macro_correct (s : WorkState) (g : Gate) (h0 : s.sh=0) :
    execute s (gateStream g) =
      {s with dest := writeBit s.dest s.dh (gateVal s.source g), dh := s.dh+1, andMode := g.andMode, acc := gateVal s.source g} := by
  unfold gateStream
  rw [execute_append,execute_append,execute_append]
  simp [execute,action,execute_reads,execute_backS,h0,gateVal]

def layerStream (gates : List Gate) (width : Nat) : List Command :=
  gates.flatMap gateStream ++ List.replicate width .backD ++ [.swap]

theorem gateList_length (gates : List Gate) (g : Nat)
    (H : ∀ k, k∈gates → k.select.length=g) :
    (gates.flatMap gateStream).length = gates.length*(2*g+2) := by
  induction gates with
  | nil => simp
  | cons k ks ih =>
    have hk := H k (List.mem_cons_self)
    have ht : ∀ a, a∈ks → a.select.length=g := fun a ha =>
      H a (List.mem_cons_of_mem k ha)
    simp [List.flatMap_cons,gateStream_length,ih ht,hk,Nat.add_mul,Nat.add_comm]

theorem layerStream_length (gates : List Gate) (g : Nat)
    (hlen : gates.length=g) (H : ∀ k, k∈gates → k.select.length=g) :
    (layerStream gates g).length = 2*g^2+3*g+1 := by
  unfold layerStream
  simp only [List.length_append,List.length_replicate,List.length_cons,List.length_nil]
  rw [gateList_length gates g H,hlen]
  simp [Nat.mul_add,Nat.mul_assoc,Nat.mul_comm,Nat.pow_succ]
  omega

/-- Execute each gate in order, all reads from the unchanged source row,
    with exact destination writes and no other destination changes. -/
structure GatePost (s : WorkState) (gates : List Gate) (t : WorkState) : Prop where
  source_eq : t.source = s.source
  sh_zero : t.sh = 0
  dh_eq : t.dh = s.dh + gates.length
  writes : ∀ i, i<gates.length →
    t.dest (s.dh+i) = gateVal s.source (gates.getD i ⟨false,[]⟩)
  unchanged : ∀ k, k<s.dh ∨ s.dh+gates.length≤k →
    t.dest k = s.dest k

theorem gates_correct (s : WorkState) (gates : List Gate) (hs : s.sh=0) :
    GatePost s gates (execute s (gates.flatMap gateStream)) := by
  induction gates generalizing s with
  | nil =>
    refine ⟨rfl,hs,by simp [execute], ?_, ?_⟩
    · intro i hi
      simp at hi
    · intro k hk
      rfl
  | cons g gs ih =>
    have hgate := gate_macro_correct s g hs
    let s' := execute s (gateStream g)
    have he : s' = {s with dest := writeBit s.dest s.dh (gateVal s.source g), dh := s.dh+1, andMode := g.andMode, acc := gateVal s.source g} := hgate
    have hsh : s'.sh=0 := by rw [he]; exact hs
    have hpost := ih s' hsh
    have hsrc : s'.source=s.source := by rw [he]
    have hdh : s'.dh=s.dh+1 := by rw [he]
    have hd : s'.dest=writeBit s.dest s.dh (gateVal s.source g) := by rw [he]
    simp only [List.flatMap_cons,execute_append]
    change GatePost s (g::gs) (execute s' (gs.flatMap gateStream))
    refine ⟨hpost.source_eq.trans hsrc,hpost.sh_zero,?_,?_,?_⟩
    · rw [hpost.dh_eq,hdh,List.length_cons]
      omega
    · intro i hi
      cases i with
      | zero =>
        have hh := hpost.unchanged s.dh (Or.inl (by rw [hdh]; omega))
        rw [Nat.add_zero,hh,hd]
        simp [writeBit]
      | succ i =>
        have hi' : i<gs.length := by simp only [List.length_cons] at hi; omega
        have hh := hpost.writes i hi'
        rw [hdh,hsrc] at hh
        simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hh
    · intro k hk
      have hh : k<s'.dh ∨ s'.dh+gs.length≤k := by
        rw [hdh]
        simp only [List.length_cons] at hk
        omega
      rw [hpost.unchanged k hh,hd]
      have hn : k≠s.dh := by
        simp only [List.length_cons] at hk
        omega
      simp [writeBit,hn]

/-- Exact full layer checkpoint of logical source row, with both heads reset. -/
theorem layer_macro_correct (s : WorkState) (gates : List Gate) (g : Nat)
    (hsh : s.sh=0) (hdh : s.dh=0) (hlen : gates.length=g) :
    let t := execute s (layerStream gates g)
    t.sh=0 ∧ t.dh=0 ∧
      (∀ i, i<g → t.source i = gateVal s.source (gates.getD i ⟨false,[]⟩)) := by
  have hpost := gates_correct s gates hsh
  unfold layerStream
  rw [execute_append,execute_append,execute_backD]
  simp only [execute,action]
  refine ⟨?_,hpost.sh_zero,?_⟩
  · rw [hpost.dh_eq,hdh,hlen]; simp
  · intro i hi
    have hh : i<gates.length := by simpa [hlen] using hi
    have h := hpost.writes i hh
    simpa [hdh] using h

/-- The actual initial load-and-rewind macro stream. -/
def initialStream (bits : List Bool) : List Command :=
  bits.map Command.load ++ List.replicate bits.length .backS

theorem initialStream_length (bits : List Bool) :
    (initialStream bits).length = 2*bits.length := by
  simp [initialStream]
  omega

structure LoadPost (s : WorkState) (bits : List Bool) (t : WorkState) : Prop where
  sh_eq : t.sh = s.sh + bits.length
  dh_eq : t.dh = s.dh
  dest_eq : t.dest = s.dest
  writes : ∀ i, i<bits.length → t.source (s.sh+i)=bits.getD i false
  unchanged : ∀ k, k<s.sh ∨ s.sh+bits.length≤k → t.source k=s.source k

theorem loads_correct (s : WorkState) (bits : List Bool) :
    LoadPost s bits (execute s (bits.map Command.load)) := by
  induction bits generalizing s with
  | nil =>
    refine ⟨by simp [execute],rfl,rfl,?_,?_⟩
    · intro i hi
      simp at hi
    · intro k hk
      rfl
  | cons b bs ih =>
    let t : WorkState := action s (.load b)
    have ht : t = {s with source:=writeBit s.source s.sh b,sh:=s.sh+1} := rfl
    have hsh' : t.sh=s.sh+1 := by rw [ht]
    have H := ih t
    simp only [List.map_cons,execute]
    change LoadPost s (b::bs) (execute t (bs.map Command.load))
    refine ⟨?_,H.dh_eq.trans (by rw [ht]),H.dest_eq.trans (by rw [ht]),?_,?_⟩
    · rw [H.sh_eq,hsh',List.length_cons]
      omega
    · intro i hi
      cases i with
      | zero =>
        have hh := H.unchanged s.sh (Or.inl (by rw [hsh']; omega))
        rw [Nat.add_zero,hh,ht]
        simp [writeBit]
      | succ i =>
        have hi' : i<bs.length := by simp only [List.length_cons] at hi; omega
        have hh := H.writes i hi'
        rw [ht] at hh
        simpa [Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using hh
    · intro k hk
      have hh : k<t.sh ∨ t.sh+bs.length≤k := by
        rw [hsh']; simp only [List.length_cons] at hk; omega
      rw [H.unchanged k hh,ht]
      have hn : k≠s.sh := by simp only [List.length_cons] at hk; omega
      simp [writeBit,hn]

theorem initial_macro_correct (s : WorkState) (bits : List Bool) (hs : s.sh=0) :
    let t := execute s (initialStream bits)
    t.sh=0 ∧ t.dh=s.dh ∧
      (∀ i, i<bits.length → t.source i=bits.getD i false) := by
  have H := loads_correct s bits
  unfold initialStream
  rw [execute_append,execute_backS]
  refine ⟨?_,H.dh_eq,?_⟩
  · rw [H.sh_eq,hs]; simp
  · intro i hi
    have hh := H.writes i hi
    simpa [hs] using hh

/-- Full dense-layer stream length, as given in manuscript Section 2. -/
def circuitStream (bits : List Bool) (layers : List (List Gate)) :
    List Command :=
  initialStream bits ++ layers.flatMap (fun gates => layerStream gates bits.length)

theorem allLayers_length (layers : List (List Gate)) (g : Nat)
    (H : ∀ gs, gs∈layers → gs.length=g ∧ ∀ k, k∈gs → k.select.length=g) :
    (layers.flatMap (fun gs => layerStream gs g)).length =
      layers.length*(2*g^2+3*g+1) := by
  induction layers with
  | nil => simp
  | cons gs ls ih =>
    have hg := H gs List.mem_cons_self
    have ht : ∀ L, L∈ls → L.length=g ∧ ∀ k, k∈L → k.select.length=g :=
      fun L hL => H L (List.mem_cons_of_mem gs hL)
    simp [List.flatMap_cons,layerStream_length gs g hg.1 hg.2,ih ht,Nat.add_mul,Nat.add_comm]

theorem circuitStream_length (bits : List Bool) (layers : List (List Gate))
    (H : ∀ gs, gs∈layers → gs.length=bits.length ∧
      ∀ k, k∈gs → k.select.length=bits.length) :
    (circuitStream bits layers).length =
      2*bits.length+layers.length*(2*bits.length^2+3*bits.length+1) := by
  unfold circuitStream
  rw [List.length_append,initialStream_length,allLayers_length _ _ H]

/-- Four 24-bit blocks per opcode give the specified 96 raw-bit budget. -/
theorem opcode_budget (N : Nat) : 1+24*(4*N)=1+96*N := by omega

end ATGPaperIIITrace

/- Kernel dependency audit for concrete arithmetic and macro trace proof. -/
#print axioms ATGPaperIIITrace.bitNat_le
#print axioms ATGPaperIIITrace.carry_decompose
#print axioms ATGPaperIIITrace.combined_bound
#print axioms ATGPaperIIITrace.radix_mod
#print axioms ATGPaperIIITrace.combine_step
#print axioms ATGPaperIIITrace.primePower_exists
#print axioms ATGPaperIIITrace.bitlen_positive
#print axioms ATGPaperIIITrace.bitlen_bracket
#print axioms ATGPaperIIITrace.BLGraph_total
#print axioms ATGPaperIIITrace.BLGraph_unique
#print axioms ATGPaperIIITrace.bitlen_le_of_lt_pow
#print axioms ATGPaperIIITrace.bitlen_ge_of_pow_le
#print axioms ATGPaperIIITrace.polynomial_host_padding
#print axioms ATGPaperIIITrace.exists_padding_constant
#print axioms ATGPaperIIITrace.guard_monotone
#print axioms ATGPaperIIITrace.full_guard
#print axioms ATGPaperIIITrace.clause0_length
#print axioms ATGPaperIIITrace.clause1_length
#print axioms ATGPaperIIITrace.blockBit_sixth
#print axioms ATGPaperIIITrace.sensorBit_eq
#print axioms ATGPaperIIITrace.completed_start
#print axioms ATGPaperIIITrace.completed_checkpoint
#print axioms ATGPaperIIITrace.completed_sixth
#print axioms ATGPaperIIITrace.completed_other
#print axioms ATGPaperIIITrace.rawAt_eq
#print axioms ATGPaperIIITrace.rawAt_step
#print axioms ATGPaperIIITrace.rawAt_bound
#print axioms ATGPaperIIITrace.sensor_at_block
#print axioms ATGPaperIIITrace.block_effect
#print axioms ATGPaperIIITrace.grant_divisor
#print axioms ATGPaperIIITrace.grant_primePower
#print axioms ATGPaperIIITrace.grant_primePower_iff
#print axioms ATGPaperIIITrace.execute_append
#print axioms ATGPaperIIITrace.execute_reads
#print axioms ATGPaperIIITrace.execute_backS
#print axioms ATGPaperIIITrace.execute_backD
#print axioms ATGPaperIIITrace.gateStream_length
#print axioms ATGPaperIIITrace.gate_macro_correct
#print axioms ATGPaperIIITrace.gateList_length
#print axioms ATGPaperIIITrace.layerStream_length
#print axioms ATGPaperIIITrace.gates_correct
#print axioms ATGPaperIIITrace.layer_macro_correct
#print axioms ATGPaperIIITrace.initialStream_length
#print axioms ATGPaperIIITrace.loads_correct
#print axioms ATGPaperIIITrace.initial_macro_correct
#print axioms ATGPaperIIITrace.allLayers_length
#print axioms ATGPaperIIITrace.circuitStream_length
#print axioms ATGPaperIIITrace.opcode_budget
#print axioms ATGPaperIIITrace.combine
#print axioms ATGPaperIIITrace.primePower
#print axioms ATGPaperIIITrace.project
#print axioms ATGPaperIIITrace.dataIndex
#print axioms ATGPaperIIITrace.completed
#print axioms ATGPaperIIITrace.rawFromPrefix
#print axioms ATGPaperIIITrace.prefixFromRaw
