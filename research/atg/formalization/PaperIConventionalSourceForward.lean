import PaperIConventionalSAT

/-! Streaming source translation with no output rewind. Invalid inputs append a
single poison bit at a token boundary, hence cannot be a native CNF after
marking. The valid output uses the original clause/literal order. -/
namespace PaperI.ConventionalDecode
open PNP.Strings PNP.Problems PNP.Intuitionistic.SATArithmetic
open ATG.PaperII PaperI.Native
set_option maxHeartbeats 800000

def literalChunk (opening p : Bool) (j : Nat) : Word :=
  (if opening then tokenOpen else []) ++ encodeLiteral ⟨j,p⟩

def closeChunk (opening : Bool) : Word :=
  (if opening then tokenOpen else []) ++ tokenClose

def forwardFuel : Nat → Nat → Bool → BitString → Word × Bool
  | 0,_,_,_ => ([false],false)
  | k+1,s,o,false::false::rest =>
    let (v,b):=forwardFuel k s false rest
    (closeChunk (!o) ++ v,b)
  | _+1,_,false,[true,true] => ([],true)
  | k+1,s,o,false::true::rest =>
    match PrefixCode.parseNat rest with
    | none => ([false],false)
    | some (j,w) =>
      if j≤s then
        let (v,b):=forwardFuel k (nextSeen j s) true w
        (literalChunk (!o) true j ++ v,b)
      else ([false],false)
  | k+1,s,o,true::false::rest =>
    match PrefixCode.parseNat rest with
    | none => ([false],false)
    | some (j,w) =>
      if j≤s then
        let (v,b):=forwardFuel k (nextSeen j s) true w
        (literalChunk (!o) false j ++ v,b)
      else ([false],false)
  | _,_,_,_ => ([false],false)

def forwardTranslate (w:BitString) : Word := (forwardFuel w.length 0 false w).1

def orderedFormula (g:F) : F := g.reverse.map List.reverse
def orderedCore (g:F) : Word := ((convertFormula (orderedFormula g)).map encodeClause).flatten
def literalCore (c:C) : Word := ((convertClause c.reverse).map encodeLiteral).flatten
def forwardPrefix (c:C) (f:F) : Word :=
  orderedCore f ++ (if c.isEmpty then [] else tokenOpen ++ literalCore c)

theorem ordered_sat (g:F) : PNP.Problems.CNF.Satisfiable (orderedFormula g) ↔ PNP.Problems.CNF.Satisfiable g := by
  have ha (c d:C) (σ:PNP.Problems.CNF.Assignment) : (c++d).eval σ=(c.eval σ||d.eval σ) := by
    induction c with
    | nil=>rfl
    | cons l c ih=>simp [PNP.Problems.CNF.Clause.eval,ih,Bool.or_assoc]
  have hcl (c:C) (σ:PNP.Problems.CNF.Assignment) : PNP.Problems.CNF.Clause.eval σ c.reverse=c.eval σ := by
    induction c with
    | nil=>rfl
    | cons l c ih=>
      rw [List.reverse_cons,ha,ih]
      simp [PNP.Problems.CNF.Clause.eval,Bool.or_comm]
  have hf (g:F) (σ:PNP.Problems.CNF.Assignment) : (orderedFormula g).eval σ=g.eval σ := by
    unfold orderedFormula
    induction g with
    | nil=>rfl
    | cons c g ih =>
      rw [List.reverse_cons,List.map_append,PNP.Problems.CNF.eval_append,ih]
      simp [PNP.Problems.CNF.Formula.eval,hcl,Bool.and_comm]
  constructor <;> rintro ⟨σ,h⟩ <;> exact ⟨σ,by simpa only [hf] using h⟩

theorem orderedCore_cons (c:C) (f:F) :
    orderedCore (c::f)=orderedCore f++encodeClause (convertClause c.reverse) := by
  simp [orderedCore,orderedFormula,convertFormula,List.reverse_cons,List.flatten_append]

theorem literalCore_cons (l:PNP.Problems.CNF.Literal) (c:C) :
    literalCore (l::c)=literalCore c++encodeLiteral (convertLiteral l) := by
  simp [literalCore,convertClause,List.reverse_cons,List.flatten_append]

theorem close_prefix (c:C) (f:F) :
    forwardPrefix c f++closeChunk c.isEmpty=forwardPrefix [] (c::f) := by
  unfold forwardPrefix closeChunk
  rw [orderedCore_cons]
  cases c <;> simp [encodeClause,literalCore,convertClause,List.append_assoc]

theorem literal_prefix (c:C) (f:F) (j:Nat) (p:Bool) :
    forwardPrefix c f++literalChunk c.isEmpty p j=forwardPrefix (⟨j,p⟩::c) f := by
  unfold forwardPrefix literalChunk
  rw [literalCore_cons]
  cases c <;> simp [literalCore,convertClause,convertLiteral,List.append_assoc]

theorem stream_decoded {s:Nat} {c:C} {f g:F} {w:BitString}
    (h:Decoded s c f w g) : ∀ k,w.length≤k →
      (forwardFuel k s (!c.isEmpty) w).2=true ∧
      forwardPrefix c f++(forwardFuel k s (!c.isEmpty) w).1=orderedCore g := by
  induction h with
  | finish s f =>
    intro k hk
    cases k with
    | zero=>simp at hk
    | succ k=>simp [forwardFuel,forwardPrefix]
  | @close s c f g w h ih =>
    intro k hk
    cases k with
    | zero=>simp at hk
    | succ k=>
      obtain ⟨hb,he⟩:=ih k (by simp at hk;omega)
      simp only [forwardFuel,List.isEmpty_nil,Bool.not_true] at hb he ⊢
      constructor
      · exact hb
      · rw [Bool.not_not,←List.append_assoc,close_prefix]
        exact he
  | @lit s j p c f g w hj h ih =>
    intro k hk
    cases k with
    | zero=>cases p <;> simp [VerifierToken.tag] at hk
    | succ k =>
      have hw:w.length≤k:=by cases p <;> simp [VerifierToken.tag] at hk <;> omega
      obtain ⟨hb,he⟩:=ih k hw
      cases p <;> simp only [VerifierToken.tag,Bool.false_eq_true,if_false,if_true,List.cons_append,List.nil_append,forwardFuel,PrefixCode.parseNat_encodeNat,hj,if_true,Bool.not_not,List.isEmpty_cons,Bool.not_false] at hb he ⊢ <;>
        constructor <;> first | exact hb | rw [←List.append_assoc,literal_prefix];exact he

#print axioms ordered_sat
#print axioms orderedCore_cons
#print axioms literalCore_cons
#print axioms close_prefix
#print axioms literal_prefix
#print axioms stream_decoded
end PaperI.ConventionalDecode
