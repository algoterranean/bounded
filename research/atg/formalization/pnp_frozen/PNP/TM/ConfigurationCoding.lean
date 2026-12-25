import PNP.TM.EncodingSoundness
import PNP.TM.Execution

/-! Faithful numerical codes for the exact finite tape and configuration
structures used by `TM.step`. Explicit blanks are preserved. Unlike the
permissive `listDecode`, the symbol-list decoder rejects noncanonical codes. -/
namespace PNP.TM.Encoding

theorem le_tri (n : Nat) : n ≤ tri n := by
  cases n with
  | zero => exact Nat.zero_le _
  | succ n => simp only [tri]; omega

theorem left_le_pairCode (a b : Nat) : a ≤ pairCode a b := by
  unfold pairCode; omega

theorem right_le_pairCode (a b : Nat) : b ≤ pairCode a b := by
  have := le_tri (a + b)
  unfold pairCode; omega

theorem pairCode_unpairCode (code : Nat) :
    pairCode (unpairCode code).1 (unpairCode code).2 = code := by
  have hs := triRoot_spec code
  have ha : code - tri (triRoot code) ≤ triRoot code := by
    simp only [tri] at hs; omega
  have hab : code - tri (triRoot code) +
      (triRoot code - (code - tri (triRoot code))) = triRoot code := by omega
  simp only [unpairCode, pairCode, hab]
  omega

def symbolListCode (symbols : List Symbol) : Nat :=
  listCode (symbols.map encodeSymbol)

@[simp] theorem symbolListCode_nil : symbolListCode [] = 0 := rfl

@[simp] theorem symbolListCode_cons (s : Symbol) (ss : List Symbol) :
    symbolListCode (s :: ss) = pairCode (encodeSymbol s + 1) (symbolListCode ss) := rfl

def decodeSymbols : List Nat → Option (List Symbol)
  | [] => some []
  | a :: rest => do
      let s ← decodeSymbol a
      let ss ← decodeSymbols rest
      pure (s :: ss)

theorem decodeSymbols_map (ss : List Symbol) :
    decodeSymbols (ss.map encodeSymbol) = some ss := by
  induction ss with
  | nil => rfl
  | cons s ss ih => simp [List.map, decodeSymbols, encodeSymbol_decode, ih]

theorem decodeSymbols_encode {xs : List Nat} {ss : List Symbol}
    (h : decodeSymbols xs = some ss) : ss.map encodeSymbol = xs := by
  induction xs generalizing ss with
  | nil => simp [decodeSymbols] at h; subst ss; rfl
  | cons a xs ih =>
      cases hs : decodeSymbol a with
      | none => simp [decodeSymbols, hs] at h
      | some s =>
          cases ht : decodeSymbols xs with
          | none => simp [decodeSymbols, hs, ht] at h
          | some tail =>
              simp [decodeSymbols, hs, ht] at h
              subst ss
              simp only [List.map, decodeSymbol_encode hs, ih ht]

/-- Check canonical list syntax before interpreting its entries as symbols. -/
def decodeSymbolList (code : Nat) : Option (List Symbol) :=
  let xs := listDecode code
  if listCode xs = code then decodeSymbols xs else none

theorem decodeSymbolList_code (ss : List Symbol) :
    decodeSymbolList (symbolListCode ss) = some ss := by
  simp [decodeSymbolList, symbolListCode, listDecode_listCode, decodeSymbols_map]

theorem decodeSymbolList_encode {code : Nat} {ss : List Symbol}
    (h : decodeSymbolList code = some ss) : symbolListCode ss = code := by
  unfold decodeSymbolList at h
  dsimp only at h
  split at h
  next hc => exact (congrArg listCode (decodeSymbols_encode h)).trans hc
  next => contradiction

theorem decodeSymbolList_iff (code : Nat) (ss : List Symbol) :
    decodeSymbolList code = some ss ↔ symbolListCode ss = code :=
  ⟨decodeSymbolList_encode, fun h => h ▸ decodeSymbolList_code ss⟩

theorem symbolListCode_inj {xs ys : List Symbol}
    (h : symbolListCode xs = symbolListCode ys) : xs = ys := by
  have := congrArg decodeSymbolList h
  simpa only [decodeSymbolList_code, Option.some.injEq] using this

def tapeCode (t : Tape) : Nat :=
  pairCode (symbolListCode t.left) (pairCode (encodeSymbol t.head) (symbolListCode t.right))

def decodeTape (code : Nat) : Option Tape := do
  let parts := unpairCode code
  let headRight := unpairCode parts.2
  let left ← decodeSymbolList parts.1
  let head ← decodeSymbol headRight.1
  let right ← decodeSymbolList headRight.2
  pure ⟨left, head, right⟩

theorem decodeTape_code (t : Tape) : decodeTape (tapeCode t) = some t := by
  cases t
  simp [decodeTape, tapeCode, unpairCode_pairCode, decodeSymbolList_code, encodeSymbol_decode]

theorem decodeTape_encode {code : Nat} {t : Tape}
    (h : decodeTape code = some t) : tapeCode t = code := by
  cases hl : decodeSymbolList (unpairCode code).1 with
  | none => simp [decodeTape, hl] at h
  | some left =>
      cases hh : decodeSymbol (unpairCode (unpairCode code).2).1 with
      | none => simp [decodeTape, hl, hh] at h
      | some head =>
          cases hr : decodeSymbolList (unpairCode (unpairCode code).2).2 with
          | none => simp [decodeTape, hl, hh, hr] at h
          | some right =>
              simp [decodeTape, hl, hh, hr] at h
              subst t
              simp only [tapeCode, decodeSymbolList_encode hl, decodeSymbol_encode hh,
                decodeSymbolList_encode hr, pairCode_unpairCode]

theorem decodeTape_iff (code : Nat) (t : Tape) :
    decodeTape code = some t ↔ tapeCode t = code :=
  ⟨decodeTape_encode, fun h => h ▸ decodeTape_code t⟩

theorem tapeCode_inj {s t : Tape} (h : tapeCode s = tapeCode t) : s = t := by
  have := congrArg decodeTape h
  simpa only [decodeTape_code, Option.some.injEq] using this

def configCode (c : Config n) : Nat := pairCode (encodeMachineState c.state) (tapeCode c.tape)

def decodeConfig (n code : Nat) : Option (Config n) := do
  let parts := unpairCode code
  let state ← decodeMachineState n parts.1
  let tape ← decodeTape parts.2
  pure ⟨state, tape⟩

theorem decodeConfig_code (c : Config n) : decodeConfig n (configCode c) = some c := by
  cases c
  simp [decodeConfig, configCode, unpairCode_pairCode, encodeMachineState_decode, decodeTape_code]

theorem decodeConfig_encode {code : Nat} {c : Config n}
    (h : decodeConfig n code = some c) : configCode c = code := by
  cases hs : decodeMachineState n (unpairCode code).1 with
  | none => simp [decodeConfig, hs] at h
  | some state =>
      cases ht : decodeTape (unpairCode code).2 with
      | none => simp [decodeConfig, hs, ht] at h
      | some tape =>
          simp [decodeConfig, hs, ht] at h
          subst c
          simp only [configCode, decodeMachineState_encode hs, decodeTape_encode ht, pairCode_unpairCode]

theorem decodeConfig_iff (n code : Nat) (c : Config n) :
    decodeConfig n code = some c ↔ configCode c = code :=
  ⟨decodeConfig_encode, fun h => h ▸ decodeConfig_code c⟩

theorem configCode_inj {c d : Config n} (h : configCode c = configCode d) : c = d := by
  have := congrArg (decodeConfig n) h
  simpa only [decodeConfig_code, Option.some.injEq] using this

end PNP.TM.Encoding
