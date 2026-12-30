import Std
namespace ATG.PA2564
abbrev Word := List Bool
abbrev Labels := List (Option Bool)

/-- Epsilon emissions are erased. A prefix-monitor product can constrain
output without retaining the entire guessed witness. -/
def emitted (ls : Labels) : Word := ls.filterMap id

def prefixMonitor : Word→Labels→Bool
  | [],_ => true
  | _::_,[] => false
  | c::p,none::ls => prefixMonitor (c::p) ls
  | c::p,some b::ls => (c==b) && prefixMonitor p ls

theorem monitor_exact (p : Word) (ls : Labels) :
    prefixMonitor p ls=true ↔ p <+: emitted ls := by
  induction ls generalizing p with
  | nil =>
    cases p with
    | nil => simp [prefixMonitor,emitted]
    | cons c p =>
      simp [prefixMonitor,emitted]
  | cons l ls ih =>
    cases p with
    | nil => simp [prefixMonitor]
    | cons c p =>
      cases l with
      | none => simpa [prefixMonitor,emitted] using ih (c::p)
      | some b =>
        simp [prefixMonitor,emitted,List.cons_prefix_cons,ih]

/-- Preorder listing of accepted distinct words at a prefix, bounded
remaining length. This is a reference list, not the paid algorithm. -/
def rootWord (accept : Word→Bool) (p : Word) : List Word :=
  if accept p then [p] else []

def full (accept : Word→Bool) : Nat→Word→List Word
  | 0,p => rootWord accept p
  | n+1,p => rootWord accept p ++ full accept n (p++[false]) ++ full accept n (p++[true])

def ExtExact (accept : Word→Bool) (ext : Nat→Word→Bool) : Prop :=
  ∀ n p, ext n p=true ↔ full accept n p≠[]

/-- Paid depth-first enumeration: skip empty subtrees with a reachability
oracle and stop as soon as k distinct outputs have been obtained.
Second field counts visited reachability/acceptance nodes. -/
def limited (accept : Word→Bool) (ext : Nat→Word→Bool) :
    Nat→Word→Nat→List Word × Nat
  | 0,p,k =>
    if k=0 then ([],0)
    else if ext 0 p then (rootWord accept p,1) else ([],1)
  | n+1,p,k =>
    if k=0 then ([],0)
    else if ext (n+1) p then
      let roots := rootWord accept p
      let l := limited accept ext n (p++[false]) (k-roots.length)
      let r := limited accept ext n (p++[true]) (k-roots.length-l.1.length)
      (roots++l.1++r.1,1+l.2+r.2)
    else ([],1)

theorem root_len (acc : Word→Bool) (p : Word) : (rootWord acc p).length≤1 := by
  unfold rootWord
  split <;> simp

theorem sub_min (a b : Nat) : a-min a b=a-b := by omega

theorem limited_exact (acc : Word→Bool) (ext : Nat→Word→Bool)
    (hex : ExtExact acc ext) (n : Nat) (p : Word) (k : Nat) :
    (limited acc ext n p k).1=(full acc n p).take k := by
  induction n generalizing p k with
  | zero =>
    by_cases hk : k=0
    · simp [limited,hk]
    · by_cases he : ext 0 p=true
      · simp [limited,hk,he,full,List.take_of_length_le (show (rootWord acc p).length≤k from
          Nat.le_trans (root_len acc p) (by omega))]
      · have hf : full acc 0 p=[] := by
          by_cases hn : full acc 0 p=[]
          · exact hn
          · exact False.elim (he ((hex 0 p).mpr hn))
        simp [limited,hk,he,hf]
  | succ n ih =>
    by_cases hk : k=0
    · simp [limited,hk]
    · by_cases he : ext (n+1) p=true
      · simp only [limited,hk,if_false,he,if_true,full]
        rw [ih (p++[true]),ih (p++[false])]
        simp only [List.length_take]
        rw [List.take_append,List.take_append]
        have hr : (rootWord acc p).length≤k :=
          Nat.le_trans (root_len acc p) (by omega)
        rw [List.take_of_length_le hr]
        have hh : k-(rootWord acc p).length-min (k-(rootWord acc p).length)
              (full acc n (p++[false])).length =
            k-((rootWord acc p).length+(full acc n (p++[false])).length) := by omega
        simp [hh,List.length_append]
      · have hf : full acc (n+1) p=[] := by
          by_cases hn : full acc (n+1) p=[]
          · exact hn
          · exact False.elim (he ((hex _ _).mpr hn))
        simp [limited,hk,he,hf]

theorem limited_nonempty (acc : Word→Bool) (ext : Nat→Word→Bool)
    (hex : ExtExact acc ext) {n : Nat} {p : Word} {k : Nat}
    (hk : k≠0) (he : ext n p=true) :
    0<(limited acc ext n p k).1.length := by
  rw [List.length_pos_iff,limited_exact acc ext hex]
  intro h
  rcases List.take_eq_nil_iff.mp h with h0|hf
  · exact hk h0
  · exact (hex n p).mp he hf

theorem limited_calls (acc : Word→Bool) (ext : Nat→Word→Bool)
    (hex : ExtExact acc ext) (n : Nat) (p : Word) (k : Nat) :
    (limited acc ext n p k).2≤1+2*(n+1)*(limited acc ext n p k).1.length := by
  induction n generalizing p k with
  | zero =>
    unfold limited
    split
    · simp
    · split <;> simp
  | succ n ih =>
    by_cases hk : k=0
    · simp [limited,hk]
    · by_cases he : ext (n+1) p=true
      · have hpos := limited_nonempty acc ext hex hk he
        let roots := rootWord acc p
        let l := limited acc ext n (p++[false]) (k-roots.length)
        let r := limited acc ext n (p++[true]) (k-roots.length-l.1.length)
        have hl := ih (p++[false]) (k-roots.length)
        have hr := ih (p++[true]) (k-roots.length-l.1.length)
        change l.2≤1+2*(n+1)*l.1.length at hl
        change r.2≤1+2*(n+1)*r.1.length at hr
        simp only [limited,hk,if_false,he,if_true] at hpos ⊢
        change 0<(roots++l.1++r.1).length at hpos
        change 1+l.2+r.2≤1+2*(n+1+1)*(roots++l.1++r.1).length
        simp only [List.length_append] at hpos ⊢
        have hmono := Nat.mul_le_mul_left (2*(n+1))
          (show l.1.length+r.1.length≤roots.length+l.1.length+r.1.length by omega)
        rw [Nat.mul_add] at hmono
        rw [Nat.mul_add 2 (n+1) 1, Nat.mul_one, Nat.add_mul]
        omega
      · simp [limited,hk,he]

theorem limited_calls_cap (acc : Word→Bool) (ext : Nat→Word→Bool)
    (hex : ExtExact acc ext) (n : Nat) (p : Word) (k : Nat) :
    (limited acc ext n p k).2≤1+2*(n+1)*k := by
  have h := limited_calls acc ext hex n p k
  rw [limited_exact acc ext hex,List.length_take] at h
  have hm := Nat.mul_le_mul_left (2*(n+1))
      (Nat.min_le_left k (full acc n p).length)
  omega
theorem root_mem (acc : Word→Bool) (p w : Word) :
    w∈rootWord acc p ↔ w=p ∧ acc w=true := by
  unfold rootWord
  by_cases hp : acc p=true
  · simp [hp]
    intro he
    simp [he,hp]
  · simp [hp]
    intro he
    simp [he,hp]

theorem full_mem (acc : Word→Bool) (n : Nat) (p w : Word) :
    w∈full acc n p ↔ ∃ suffix : Word,
      suffix.length≤n ∧ w=p++suffix ∧ acc w=true := by
  induction n generalizing p with
  | zero =>
    rw [full,root_mem]
    constructor
    · rintro ⟨h,ha⟩
      exact ⟨[],by simp,by simpa using h,ha⟩
    · rintro ⟨suffix,hs,hw,ha⟩
      have hn : suffix=[] := List.length_eq_zero_iff.mp (by omega)
      simp [hn] at hw
      exact ⟨hw,ha⟩
  | succ n ih =>
    simp only [full,List.mem_append]
    constructor
    · rintro ((hr|hl)|hr)
      · obtain ⟨hw,ha⟩ := (root_mem acc p w).mp hr
        exact ⟨[],by simp,by simpa using hw,ha⟩
      · obtain ⟨suffix,hs,hw,ha⟩ := (ih (p++[false])).mp hl
        exact ⟨false::suffix,by simp;omega,by simpa [List.append_assoc] using hw,ha⟩
      · obtain ⟨suffix,hs,hw,ha⟩ := (ih (p++[true])).mp hr
        exact ⟨true::suffix,by simp;omega,by simpa [List.append_assoc] using hw,ha⟩
    · rintro ⟨suffix,hs,hw,ha⟩
      cases suffix with
      | nil =>
        left
        left
        exact (root_mem acc p w).mpr ⟨by simpa using hw,ha⟩
      | cons b suffix =>
        have hn : suffix.length≤n := by simpa using hs
        cases b with
        | false =>
          left
          right
          exact (ih (p++[false])).mpr ⟨suffix,hn,by simpa [List.append_assoc] using hw,ha⟩
        | true =>
          right
          exact (ih (p++[true])).mpr ⟨suffix,hn,by simpa [List.append_assoc] using hw,ha⟩

theorem root_nodup (acc : Word→Bool) (p : Word) :
    (rootWord acc p).Nodup := by unfold rootWord;split <;> simp

theorem root_child_disjoint (acc : Word→Bool) (n : Nat) (p w : Word) (b : Bool)
    (hr : w∈rootWord acc p) (hc : w∈full acc n (p++[b])) : False := by
  obtain ⟨hw,_⟩ := (root_mem acc p w).mp hr
  obtain ⟨s,_,hw',_⟩ := (full_mem acc n (p++[b]) w).mp hc
  rw [hw] at hw'
  have hh := congrArg List.length hw'
  simp at hh

theorem child_disjoint (acc : Word→Bool) (n : Nat) (p w : Word)
    (hl : w∈full acc n (p++[false])) (hr : w∈full acc n (p++[true])) : False := by
  obtain ⟨l,_,hl',_⟩ := (full_mem acc n (p++[false]) w).mp hl
  obtain ⟨r,_,hr',_⟩ := (full_mem acc n (p++[true]) w).mp hr
  have he : p++(false::l)=p++(true::r) := by
    simpa [List.append_assoc] using hl'.symm.trans hr'
  have h := List.append_cancel_left he
  simp at h

theorem full_nodup (acc : Word→Bool) (n : Nat) (p : Word) :
    (full acc n p).Nodup := by
  induction n generalizing p with
  | zero => exact root_nodup acc p
  | succ n ih =>
    rw [full,List.nodup_append,List.nodup_append]
    refine ⟨⟨root_nodup acc p,ih _,?_⟩,ih _,?_⟩
    · intro a ha b hb he
      subst b
      exact root_child_disjoint acc n p a false ha hb
    · intro a ha b hb he
      subst b
      rcases List.mem_append.mp ha with hl|hl
      · exact root_child_disjoint acc n p a true hl hb
      · exact child_disjoint acc n p a hl hb

#print axioms root_mem
#print axioms full_mem
#print axioms full_nodup
#print axioms limited_nonempty
#print axioms limited_calls
#print axioms limited_calls_cap
#print axioms monitor_exact
#print axioms limited_exact
end ATG.PA2564
