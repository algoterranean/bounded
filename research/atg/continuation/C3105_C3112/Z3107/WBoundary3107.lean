import Std
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000
namespace ATG.C3107
-- Integer code of three 2-bit vectors and their eight CP-product coordinates,
-- row-major i,j,h (least-significant bit is coordinate 000).
abbrev bit (a:Nat) (i:Nat):Nat := if a.testBit i then 1 else 0
abbrev rankOne (a b c:Nat) : Nat :=
  bit a 0 * bit b 0 * bit c 0 +
  2 * bit a 0 * bit b 0 * bit c 1 +
  4 * bit a 0 * bit b 1 * bit c 0 +
  8 * bit a 0 * bit b 1 * bit c 1 +
  16 * bit a 1 * bit b 0 * bit c 0 +
  32 * bit a 1 * bit b 0 * bit c 1 +
  64 * bit a 1 * bit b 1 * bit c 0 +
  128 * bit a 1 * bit b 1 * bit c 1
abbrev V : List Nat :=
  (List.range 4).flatMap fun a => (List.range 4).flatMap fun b =>
    (List.range 4).map fun c => rankOne a b c
abbrev V2 : List Nat := V.flatMap fun a => V.map fun b => a ^^^ b
-- W = 100 + 010 + 001 in coordinate multi-index notation.
abbrev W : Nat := 2^4 + 2^2 + 2^1
theorem W_not_two : W ∉ V2 := by decide +kernel
theorem W_three : W =
    rankOne 2 1 1 ^^^ rankOne 1 2 1 ^^^ rankOne 1 1 2 := by decide +kernel
#print axioms W_not_two
#print axioms W_three
end ATG.C3107
