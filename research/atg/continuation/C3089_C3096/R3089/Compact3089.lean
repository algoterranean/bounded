import Std
namespace Compact3089
inductive Block where
  | lit (a b c : Bool)
  | run (k : Nat)
  | tail (xs : List Bool)
deriving DecidableEq

def ticks : List Bool := [true,false,false]
def runBits (n : Nat) : List Bool := (List.replicate n ticks).flatten
def Block.raw : Block → List Bool
  | .lit a b c => [a,b,c]
  | .run n => runBits n
  | .tail xs => xs

def expand : List Block → List Bool
  | [] => []
  | b::bs => b.raw ++ expand bs

def compress : Nat → List Bool → List Block
  | n, true::false::false::xs => compress (n+1) xs
  | n, a::b::c::xs => .run n :: .lit a b c :: compress 0 xs
  | n, xs => [.run n,.tail xs]

theorem expand_compress (n : Nat) (xs : List Bool) :
    expand (compress n xs) = runBits n ++ xs := by
  fun_induction compress n xs with
  | case1 n xs ih =>
    rw [ih]
    unfold runBits
    rw [List.replicate_succ',List.flatten_append]
    simp [ticks,List.append_assoc]
  | case2 n a b c xs hn ih =>
    simp [expand,Block.raw,ih,runBits]
  | case3 n xs hn =>
    simp [expand,Block.raw]

theorem abstract_injective {a b : List Bool}
    (h : compress 0 a = compress 0 b) : a=b := by
  have h' := congrArg expand h
  simpa [expand_compress,runBits] using h'

def unaryScan : List Bool → Nat × List Bool
  | true::xs => let (n,ys) := unaryScan xs; (n+1,ys)
  | false::xs => (0,xs)
  | [] => (0,[])

theorem unary_delimiter (n : Nat) (xs : List Bool) :
    unaryScan (List.replicate n true ++ false::xs) = (n,xs) := by
  induction n with
  | zero => simp [unaryScan]
  | succ n ih => simp [List.replicate_succ,unaryScan,ih]

def encodeRunDigits (bits : List Bool) :=
  [false,true] ++ List.replicate bits.length true ++ [false] ++ bits
def parseRunDigits (xs : List Bool) : Option (List Bool) :=
  match xs with
  | false::true::rest =>
    let (n,bs) := unaryScan rest
    if n=bs.length then some bs else none
  | _ => none

theorem run_digits_exact (b : List Bool) :
    parseRunDigits (encodeRunDigits b) = some b := by
  unfold parseRunDigits encodeRunDigits
  simp [List.append_assoc,unary_delimiter]

#print axioms expand_compress
#print axioms abstract_injective
#print axioms unary_delimiter
#print axioms run_digits_exact
end Compact3089
