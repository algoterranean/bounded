import Std
namespace Root3335

/-- Payload binary words stored little-endian, as in the physical carry
    scanner. The native left/right markers are not payload bits. -/
def value : List Bool → Nat
  | [] => 0
  | b::bs => (if b then 1 else 0) + 2 * value bs

def inc : List Bool → Option (List Bool)
  | [] => none
  | false::bs => some (true::bs)
  | true::bs => (inc bs).map (false::·)

theorem value_lt (w : List Bool) : value w < 2^w.length := by
  induction w with
  | nil => decide
  | cons b bs ih =>
    cases b <;> simp [value, Nat.pow_succ] <;> omega

theorem inc_some {w v : List Bool} (h:inc w=some v) :
    v.length=w.length ∧ value v=value w+1 := by
  induction w generalizing v with
  | nil => simp [inc] at h
  | cons b bs ih =>
    cases b with
    | false =>
      simp [inc] at h
      subst v
      simp [value]
      omega
    | true =>
      cases hi:inc bs with
      | none => simp [inc,hi] at h
      | some vs =>
        simp [inc,hi] at h
        subst v
        obtain ⟨hl,hv⟩ := ih hi
        simp [value,hl,hv]
        omega

theorem inc_none {w:List Bool} (h:inc w=none) : value w+1=2^w.length := by
  induction w with
  | nil => decide
  | cons b bs ih =>
    cases b with
    | false => simp [inc] at h
    | true =>
      cases hi:inc bs with
      | some v => simp [inc,hi] at h
      | none =>
        have hb:=ih hi
        simp [value,Nat.pow_succ]
        omega

/-- Strict rank across length levels: empty word rank zero, width-k
    words have rank 2^k-1 plus their little-endian numeric value. -/
def index (w:List Bool) : Nat := 2^w.length-1+value w
def count (n:Nat) : Nat := 2^(n+1)-1

def next (n:Nat) (w:List Bool) : Option (List Bool) :=
  match inc w with
  | some v => some v
  | none => if w.length<n then some (List.replicate (w.length+1) false) else none

theorem zero_value (n:Nat) : value (List.replicate n false)=0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,value,ih]

theorem next_some {n:Nat} {w v:List Bool} (hw:w.length≤n) (h:next n w=some v) :
    v.length≤n ∧ index v=index w+1 := by
  cases hi:inc w with
  | some r =>
    simp [next,hi] at h
    subst v
    obtain ⟨hl,hv⟩:=inc_some hi
    simp [index,hl,hv,hw]
    omega
  | none =>
    have hv:=inc_none hi
    by_cases hlt:w.length<n
    · simp [next,hi,hlt] at h
      subst v
      have hp:0<2^w.length := Nat.pow_pos (by decide)
      simp [index,zero_value,List.length_replicate,Nat.pow_succ]
      omega
    · simp [next,hi,hlt] at h

theorem next_none {n:Nat} {w:List Bool} (hw:w.length≤n) (h:next n w=none) :
    w.length=n ∧ index w+1=count n := by
  cases hi:inc w with
  | some v => simp [next,hi] at h
  | none =>
    have hv:=inc_none hi
    have hn:¬w.length<n := by simpa [next,hi] using h
    have he:w.length=n := by omega
    have hp:0<2^w.length := Nat.pow_pos (by decide)
    constructor
    · exact he
    · unfold index count
      rw [← he,Nat.pow_succ]
      omega

theorem index_lt_count {n:Nat} {w:List Bool} (h:w.length≤n) :
    index w<count n := by
  have ha:=value_lt w
  have hb:0<2^w.length := Nat.pow_pos (by decide)
  have hc:2^(w.length+1)≤2^(n+1) :=
    Nat.pow_le_pow_right (by decide : 0<2) (by omega)
  rw [Nat.pow_succ] at hc
  unfold index count
  omega

theorem value_injective_width {w v:List Bool} (hl:w.length=v.length)
    (h:value w=value v) : w=v := by
  induction w generalizing v with
  | nil => cases v <;> simp_all
  | cons b bs ih =>
    cases v with
    | nil => simp at hl
    | cons c cs =>
      have hl':bs.length=cs.length := by simp at hl; exact hl
      cases b <;> cases c <;> simp [value] at h
      · simp [ih hl' (by omega)]
      · omega
      · omega
      · simp [ih hl' (by omega)]

theorem index_injective {w v:List Bool} (h:index w=index v) : w=v := by
  have hw:=value_lt w
  have hv:=value_lt v
  have pw:0<2^w.length:=Nat.pow_pos (by decide)
  have pv:0<2^v.length:=Nat.pow_pos (by decide)
  have hl:w.length=v.length := by
    by_cases hlt:w.length<v.length
    · have hpow:2^(w.length+1)≤2^v.length := Nat.pow_le_pow_right (by decide : 0<2) (by omega)
      rw [Nat.pow_succ] at hpow
      unfold index at h
      omega
    · by_cases hgt:v.length<w.length
      · have hpow:2^(v.length+1)≤2^w.length := Nat.pow_le_pow_right (by decide : 0<2) (by omega)
        rw [Nat.pow_succ] at hpow
        unfold index at h
        omega
      · omega
  apply value_injective_width hl
  unfold index at h
  rw [hl] at h
  omega

def atRank (n:Nat) : Nat→Option (List Bool)
  | 0 => some []
  | i+1 => (atRank n i).bind (next n)

theorem atRank_index {n i:Nat} (hi:i<count n) :
    ∃ w, atRank n i=some w ∧ w.length≤n ∧ index w=i := by
  induction i with
  | zero => exact ⟨[],rfl,by simp,by decide⟩
  | succ i ih =>
    have hi':i<count n := by omega
    obtain ⟨w,hw,hl,hidx⟩:=ih hi'
    cases hn:next n w with
    | none =>
      have hc: index w+1=count n := (next_none hl hn).2
      omega
    | some v =>
      obtain ⟨hvl,hv⟩:=next_some hl hn
      refine ⟨v,?_,hvl,by omega⟩
      simp [atRank,hw,hn]

theorem includes_every_word {n:Nat} {w:List Bool} (h:w.length≤n) :
    atRank n (index w)=some w := by
  obtain ⟨v,hv,_,hidx⟩:=atRank_index (index_lt_count h)
  have he:=index_injective hidx
  simpa [he] using hv

theorem exhausted_no_witness (n:Nat) (Valid:List Bool→Prop)
    (covered:∀ w,Valid w→w.length≤n)
    (checked:∀ i w,i<count n→atRank n i=some w→¬Valid w) :
    ¬∃ w, Valid w := by
  rintro ⟨w,hw⟩
  exact checked _ w (index_lt_count (covered w hw))
    (includes_every_word (covered w hw)) hw

#print axioms value_lt
#print axioms inc_some
#print axioms inc_none
#print axioms next_some
#print axioms next_none
#print axioms index_injective
#print axioms atRank_index
#print axioms includes_every_word
#print axioms exhausted_no_witness
end Root3335
