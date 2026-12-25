import PNP.Strings

/-!
# Compositional, self-delimiting binary encodings

Every parser returns the unused suffix and proves a round trip with an arbitrary
suffix. Conversely, every successful parse reconstructs the consumed input.
Unterminated unary numbers and truncated strings/lists are rejected.
Numbers use unary here deliberately: the bounded-acceptance time budget must be
unary. Efficient binary encodings for other applications are a separate choice.
-/

namespace PNP.Strings

structure PrefixCode (α : Type) where
  encode : α → BitString
  parse : BitString → Option (α × BitString)
  roundtrip : ∀ value suffix, parse (encode value ++ suffix) = some (value, suffix)
  reconstruct : ∀ input value suffix, parse input = some (value, suffix) →
    encode value ++ suffix = input

namespace PrefixCode

def encodeNat (n : Nat) : BitString := List.replicate n true ++ [false]

def parseNat : BitString → Option (Nat × BitString)
  | [] => none
  | false :: rest => some (0, rest)
  | true :: rest => (parseNat rest).map fun (n, tail) => (n + 1, tail)

theorem parseNat_encodeNat (n : Nat) (suffix : BitString) :
    parseNat (encodeNat n ++ suffix) = some (n, suffix) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change (parseNat (encodeNat n ++ suffix)).map
        (fun (p : Nat × BitString) => (p.1 + 1, p.2)) = _
      rw [ih]
      rfl

theorem parseNat_reconstruct (input : BitString) (value : Nat) (suffix : BitString)
    (h : parseNat input = some (value, suffix)) : encodeNat value ++ suffix = input := by
  induction input generalizing value with
  | nil => simp [parseNat] at h
  | cons bit rest ih =>
      cases bit with
      | false =>
          simp only [parseNat, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          rfl
      | true =>
          obtain ⟨⟨n, tail⟩, hn, heq⟩ := Option.map_eq_some_iff.mp h
          cases heq
          simpa [encodeNat, List.replicate_succ, List.append_assoc] using
            congrArg (true :: ·) (ih n hn)

def nat : PrefixCode Nat :=
  ⟨encodeNat, parseNat, parseNat_encodeNat, parseNat_reconstruct⟩

/-- A binary unary header fails exactly when the whole input consists of
    ones: there is no terminating zero. -/
theorem parseNat_none_iff (input : BitString) :
    parseNat input = none ↔ input = List.replicate input.length true := by
  induction input with
  | nil => simp [parseNat]
  | cons bit rest ih =>
      cases bit <;> simp [parseNat, List.replicate_succ, ih]

def prod (a : PrefixCode α) (b : PrefixCode β) : PrefixCode (α × β) where
  encode p := a.encode p.1 ++ b.encode p.2
  parse bits := do
    let (x, rest) ← a.parse bits
    let (y, tail) ← b.parse rest
    pure ((x, y), tail)
  roundtrip p suffix := by
    simp [List.append_assoc, a.roundtrip, b.roundtrip]
  reconstruct input value suffix h := by
    obtain ⟨⟨x, rest⟩, hx, hrest⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨y, tail⟩, hy, heq⟩ := Option.bind_eq_some_iff.mp hrest
    cases Option.some.inj heq
    rw [List.append_assoc, b.reconstruct rest y suffix hy, a.reconstruct input x rest hx]

def encodeItems (c : PrefixCode α) : List α → BitString
  | [] => []
  | x :: xs => c.encode x ++ encodeItems c xs

def parseItems (c : PrefixCode α) : Nat → BitString → Option (List α × BitString)
  | 0, bits => some ([], bits)
  | n + 1, bits => do
      let (x, rest) ← c.parse bits
      let (xs, tail) ← parseItems c n rest
      pure (x :: xs, tail)

theorem parseItems_encodeItems (c : PrefixCode α) (xs : List α) (suffix : BitString) :
    parseItems c xs.length (encodeItems c xs ++ suffix) = some (xs, suffix) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [encodeItems, parseItems, List.append_assoc, c.roundtrip, ih]

theorem parseItems_spec (c : PrefixCode α) (n : Nat) (input : BitString)
    (xs : List α) (suffix : BitString) (h : parseItems c n input = some (xs, suffix)) :
    xs.length = n ∧ encodeItems c xs ++ suffix = input := by
  induction n generalizing input xs with
  | zero =>
      cases Option.some.inj h
      exact ⟨rfl, rfl⟩
  | succ n ih =>
      obtain ⟨⟨x, rest⟩, hx, hrest⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨tail, rem⟩, ht, heq⟩ := Option.bind_eq_some_iff.mp hrest
      cases Option.some.inj heq
      obtain ⟨hlen, hrest⟩ := ih rest tail ht
      constructor
      · simp [hlen]
      · rw [encodeItems, List.append_assoc, hrest, c.reconstruct input x rest hx]

def list (c : PrefixCode α) : PrefixCode (List α) where
  encode xs := encodeNat xs.length ++ encodeItems c xs
  parse bits := do
    let (n, rest) ← parseNat bits
    parseItems c n rest
  roundtrip xs suffix := by
    simp [List.append_assoc, parseNat_encodeNat, parseItems_encodeItems]
  reconstruct input xs suffix h := by
    obtain ⟨⟨n, rest⟩, hn, hx⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hlen, hrest⟩ := parseItems_spec c n rest xs suffix hx
    rw [List.append_assoc, hrest, hlen, parseNat_reconstruct input n rest hn]

/-- A successful counted-list parse exposes the actual header, with its count
    equal to the number of decoded items. The unused suffix is unchanged. -/
theorem list_parse_header (c : PrefixCode α) {input suffix : BitString} {xs : List α}
    (h : c.list.parse input = some (xs, suffix)) :
    ∃ payload, parseNat input = some (xs.length, payload) ∧
      parseItems c xs.length payload = some (xs, suffix) ∧
      encodeItems c xs ++ suffix = payload := by
  obtain ⟨⟨count, payload⟩, hn, hx⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨hlen, hrest⟩ := parseItems_spec c count payload xs suffix hx
  exact ⟨payload, hlen ▸ hn, hlen ▸ hx, hrest⟩

def bits : PrefixCode BitString where
  encode xs := encodeNat xs.length ++ xs
  parse input := do
    let (n, rest) ← parseNat input
    if n ≤ rest.length then some (rest.take n, rest.drop n) else none
  roundtrip xs suffix := by
    simp [List.append_assoc, parseNat_encodeNat]
  reconstruct input xs suffix h := by
    obtain ⟨⟨n, rest⟩, hn, hx⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at hx
    split at hx
    next hlen =>
      cases Option.some.inj hx
      rw [List.length_take, Nat.min_eq_left hlen, List.append_assoc,
        List.take_append_drop, parseNat_reconstruct input n rest hn]
    next => contradiction

theorem parse_encode_iff (c : PrefixCode α) (input : BitString) (value : α)
    (suffix : BitString) : c.parse input = some (value, suffix) ↔
      c.encode value ++ suffix = input :=
  ⟨c.reconstruct input value suffix, fun h => h ▸ c.roundtrip value suffix⟩

theorem parsed_length (c : PrefixCode α) {input suffix : BitString} {value : α}
    (h : c.parse input = some (value, suffix)) :
    (c.encode value).length + suffix.length = input.length := by
  simpa using congrArg List.length (c.reconstruct input value suffix h)

@[simp] theorem encodeNat_length (n : Nat) : (encodeNat n).length = n + 1 := by
  simp [encodeNat]

@[simp] theorem bits_encode_length (xs : BitString) :
    (bits.encode xs).length = 2 * xs.length + 1 := by
  simp [bits, encodeNat]; omega

theorem encode_injective (c : PrefixCode α) {a b : α} (h : c.encode a = c.encode b) :
    a = b := by
  have ha := c.roundtrip a []
  rw [h, c.roundtrip b []] at ha
  exact (Prod.mk.inj (Option.some.inj ha)).1.symm

theorem list_length_le_encode (c : PrefixCode α) (xs : List α) :
    xs.length ≤ (c.list.encode xs).length := by
  simp [list, encodeNat]

theorem item_length_le_encodeItems (c : PrefixCode α) {a : α} {xs : List α}
    (h : a ∈ xs) : (c.encode a).length ≤ (encodeItems c xs).length := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
      simp only [encodeItems, List.length_append]
      rcases List.mem_cons.mp h with rfl | ht
      · omega
      · have hh := ih ht; omega

theorem item_length_le_list_encode (c : PrefixCode α) {a : α} {xs : List α}
    (h : a ∈ xs) : (c.encode a).length ≤ (c.list.encode xs).length := by
  have hh := item_length_le_encodeItems c h
  simp only [list, List.length_append]
  omega

end PrefixCode
end PNP.Strings
