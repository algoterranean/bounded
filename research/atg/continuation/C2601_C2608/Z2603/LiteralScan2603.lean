import NativeERSound2537
import EFNative2545

namespace LiteralScan2603

/-- Numeric marked words are little-endian physical binary records. -/
def bitLength (x : Nat) : Nat := if x=0 then 0 else x.log2+1
def bits (x : Nat) : List Bool := (List.range (bitLength x)).map (fun i => x.testBit i)
def bytes (x : Nat) : ByteArray :=
  ⟨(bits x |>.map (fun b => if b then (1:UInt8) else 0)).toArray⟩

def first (f : Nat → Bool) : List Nat → Option Nat
  | [] => none
  | x::xs => if f x then some x else first f xs

theorem first_none (f : Nat → Bool) (xs : List Nat) :
    first f xs = none ↔ ∀ x ∈ xs, f x = false := by
  induction xs with
  | nil => simp [first]
  | cons x xs ih =>
    cases h : f x <;> simp [first,h,ih]

theorem first_some (f : Nat → Bool) (xs : List Nat) (x : Nat) :
    first f xs = some x → x ∈ xs ∧ f x = true := by
  induction xs with
  | nil => simp [first]
  | cons a xs ih =>
    cases h : f a
    · intro hh
      have h' := ih (by simpa [first,h] using hh)
      exact ⟨by simp [h'.1],h'.2⟩
    · intro hh
      have he : a = x := by simpa [first,h] using hh
      subst x
      exact ⟨by simp,h⟩

def markedAssign (width y : Nat) : List Bool :=
  (List.range width).map (fun i => y.testBit i) ++ [true]

def literalVal (raw width y : Nat) : Bool :=
  NativeERSound2537.rawVal (bits raw) (markedAssign width y)

def literalEF (raw p : Nat) : Bool :=
  (EFNative2545.checkEF (bytes raw) (bytes p)).isSome

def satScan (raw width : Nat) : Option Nat :=
  first (literalVal raw width) (List.range ((2:Nat)^width))

def proofScan (raw cap : Nat) : Option Nat :=
  first (literalEF raw) (List.range ((2:Nat)^cap))

theorem sat_scan_none (raw width : Nat) :
    satScan raw width = none ↔ ∀ y < (2:Nat)^width, literalVal raw width y = false := by
  unfold satScan
  simp only [first_none,List.mem_range]

theorem proof_scan_none (raw cap : Nat) :
    proofScan raw cap = none ↔ ∀ p < (2:Nat)^cap, literalEF raw p = false := by
  unfold proofScan
  simp only [first_none,List.mem_range]

theorem accepted_witness (raw width y : Nat) (db : List NativeERSound2537.Clause)
    (parse : NativeERSound2537.parseRaw (bits raw) = some db)
    (h : satScan raw width = some y) :
    ∃ v, NativeERSound2537.Satisfies v db :=
  NativeERSound2537.rawVal_witness parse (first_some _ _ _ h).2

def hard (raw cap : Nat) : Bool :=
  match NativeERSound2537.parseRaw (bits raw) with
  | none => false
  | some db => (satScan raw (NativeERSound2537.maxVar db)).isNone &&
      (proofScan raw cap).isNone

theorem hard_exact (raw cap : Nat) (db : List NativeERSound2537.Clause)
    (parse : NativeERSound2537.parseRaw (bits raw) = some db) :
    hard raw cap = true ↔
      (∀ y < (2:Nat)^(NativeERSound2537.maxVar db),
        literalVal raw (NativeERSound2537.maxVar db) y = false) ∧
      (∀ p < (2:Nat)^cap, literalEF raw p = false) := by
  unfold hard
  rw [parse]
  simp only [Bool.and_eq_true,Option.isNone_iff_eq_none,sat_scan_none,proof_scan_none]

def Q (n : Nat) : Nat := (2:Nat)^(bitLength n*bitLength n)
def windowSearch (minLen maxLen : Nat) : Option Nat :=
  first (fun raw => (minLen ≤ (bits raw).length) && hard raw (Q ((bits raw).length)))
    (List.range ((2:Nat)^maxLen))

theorem window_search_none (minLen maxLen : Nat) :
    windowSearch minLen maxLen = none ↔
    ∀ raw < (2:Nat)^maxLen, minLen ≤ (bits raw).length →
      hard raw (Q ((bits raw).length)) = false := by
  unfold windowSearch
  rw [first_none]
  simp only [List.mem_range,Bool.and_eq_false_iff,decide_eq_false_iff_not]
  constructor
  · intro h raw hr hl
    exact (h raw hr).resolve_left (fun hn=>hn hl)
  · intro h raw hr
    by_cases hl : minLen ≤ (bits raw).length
    · exact Or.inr (h raw hr hl)
    · exact Or.inl hl

#print axioms first_none
#print axioms first_some
#print axioms sat_scan_none
#print axioms proof_scan_none
#print axioms accepted_witness
#print axioms hard_exact
#print axioms window_search_none
end LiteralScan2603
