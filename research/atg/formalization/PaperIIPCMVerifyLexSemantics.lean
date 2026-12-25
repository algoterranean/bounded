import PaperIIPCMVerifyPreparedPositive
set_option maxHeartbeats 1000000
set_option maxRecDepth 8000
namespace ATG.PaperII.PCMVerifyLexSemantics
open PaperI.Native RawParser

def clausesBody (cs : CNF) : Word := (cs.reverse.map encodeClause).flatten
def literalsBody (ls : List Literal) : Word := (ls.reverse.map encodeLiteral).flatten
def statePrefix : RawParser.State→Word
  | .outside cs=>clausesBody cs
  | .inside cs ls=>clausesBody cs++tokenOpen++literalsBody ls
  | .name cs ls p n=>clausesBody cs++tokenOpen++literalsBody ls++
    (if p then tokenPos else tokenNeg)++(List.replicate n tokenStroke).flatten

/-- The raw token parser does not accept a non-roundtripping string.
This strengthens the existing soundness of the defensive parse wrapper
to the actual recursive lexical scanner itself. -/
theorem scan_prefix (w : Word) (s : RawParser.State) (f : CNF)
    (h:RawParser.scan w s=some f) : encodeCNF f=statePrefix s++w := by
  fun_induction RawParser.scan w s generalizing f <;>
    simp_all [RawParser.scan,statePrefix,clausesBody,literalsBody,encodeCNF,encodeClause,encodeLiteral,
      tokenOpen,tokenClose,tokenPos,tokenNeg,tokenStroke,tokenEnd,List.reverse_cons,List.map_append,
      List.flatten_append,List.append_assoc,List.replicate_succ',Bool.not_eq_true]
  split <;> simp_all

theorem scan_initial_sound (w : Word) (f : CNF) (h:RawParser.scan w (.outside [])=some f) :
    encodeCNF f=w := by simpa [statePrefix,clausesBody] using scan_prefix w (.outside []) f h

def mode : RawParser.State→Nat
  | .outside _=>0
  | .inside _ _=>1
  | .name _ _ _ n=>if n=0 then 2 else 3

def next (m tok : Nat) : Option Nat :=
  if m=0 ∧ tok=0 then some 1
  else if m=1 ∧ tok=1 then some 0
  else if m=1 ∧ (tok=2∨tok=3) then some 2
  else if (m=2∨m=3) ∧ tok=4 then some 3
  else if m=3 ∧ tok=5 then some 1
  else none

def scanMode : Word→Nat→Bool
  | [],m=>m==0
  | b::c::d::r,m=>match next m (4*bitNat b+2*bitNat c+bitNat d) with
    | none=>false
    | some m'=>scanMode r m'
  | _,_=>false

theorem threeInduction (P : Word→Prop) (nil : P [])
    (singleton : ∀ b,P [b]) (pair : ∀ b c,P [b,c])
    (step : ∀ b c d w,P w→P (b::c::d::w)) : ∀ w,P w
  | []=>nil
  | [b]=>singleton b
  | [b,c]=>pair b c
  | b::c::d::w=>step b c d w (threeInduction P nil singleton pair step w)

/-- The finite grammar forgets actual accumulated clauses/literals and
unary count except for its zero/nonzero bit. -/
theorem scanMode_exact (w : Word) (s : RawParser.State) :
    scanMode w (mode s)=((RawParser.scan (mark w) s).isSome) := by
  induction w using threeInduction generalizing s with
  | nil=>cases s <;> simp [mode,scanMode,mark,RawParser.scan] <;> split <;> decide
  | singleton b=>cases b <;> cases s <;> simp [mode,scanMode,mark,RawParser.scan]
  | pair b c=>
    cases b <;> cases c <;> cases s <;> simp [mode,scanMode,mark,RawParser.scan]
    rename_i cs ls p n
    cases n <;> rfl
  | step b c d w ih=>
    cases b <;> cases c <;> cases d <;> cases s with
    | outside cs=>simp [mode,scanMode,next,bitNat,mark,RawParser.scan] <;>
        simpa [mode,mark] using ih (.inside cs [])
    | inside cs ls=>simp [mode,scanMode,next,bitNat,mark,RawParser.scan] <;>
        first
        | simpa [mode,mark] using ih (.outside (ls.reverse::cs))
        | simpa [mode,mark] using ih (.name cs ls true 0)
        | simpa [mode,mark] using ih (.name cs ls false 0)
    | name cs ls p n=>
      cases n with
      | zero=>simp [mode,scanMode,next,bitNat,mark,RawParser.scan] <;>
          simpa [mode,mark] using ih (.name cs ls p 1)
      | succ n=>simp [mode,scanMode,next,bitNat,mark,RawParser.scan] <;>
          first
          | simpa [mode,mark] using ih (.name cs ls p (n+1+1))
          | simpa [mode,mark] using ih (.inside cs (⟨n,p⟩::ls))

theorem scanMode_initial (w : Word) :
    scanMode w 0=true ↔ ∃ f : CNF,encodeCNF f=mark w := by
  have he:=scanMode_exact w (.outside [])
  change scanMode w 0=_ at he
  rw [he]
  cases hs:RawParser.scan (mark w) (.outside []) with
  | none=>
    constructor
    · simp
    · rintro ⟨f,hf⟩
      rw [←hf,RawParser.scan_encoding] at hs
      contradiction
  | some f=>
    exact ⟨fun _=>⟨f,scan_initial_sound _ _ hs⟩,fun _=>rfl⟩

#print axioms scan_prefix
#print axioms scanMode_exact
#print axioms scanMode_initial
end ATG.PaperII.PCMVerifyLexSemantics
