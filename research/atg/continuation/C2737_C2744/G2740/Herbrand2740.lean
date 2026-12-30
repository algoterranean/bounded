import BinaryPVProof
namespace ATG.G2740.Herbrand
open ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVFOL ATG.BinaryPVProof
noncomputable section

-- Two literal leading query atoms: first zero challenge, second the
-- code-dependent challenge from first reply, then original certificate.
def atom {n:Nat}(gen:Code 2)(clock c y:Term n):Form n:=.not (.eq (.app gen ![clock,c]) y)
def prefixed {n:Nat}(gen move:Code 2)(clock c0 c1:Term n)(p:Form n):Form n:=
  .or (atom gen clock c0 z) (.or (atom gen clock c1 (.app move ![clock,c0])) p)

theorem prepend_literal {n:Nat}(Γ:List (Form n))(gen move:Code 2)(clock c0 c1:Term n)(p:Form n)
    (h:Derives Γ p):Derives Γ (prefixed gen move clock c0 c1 p):=by
  unfold prefixed;exact Derives.orR (Derives.orR h)

-- Abstract finite game counterpart: winning strategy can start with two
-- arbitrary challenges and ignore both legal answers before original play.
variable {A B:Type}
def Wins (g:A→B) (cs:List A):List (List A→B)→Prop
  | []=>False
  | f::fs=>∀ c:A,g c=f cs→Wins g (cs++[c]) fs

def suffix (k:Nat)(fs:List (List A→B)):List (List A→B):=fs.map (fun f cs=>f (cs.drop k))

theorem ignored (g:A→B)(ps:List A)(cs:List A)(fs:List (List A→B))(h:Wins g cs fs):
    Wins g (ps++cs) (suffix ps.length fs):=by
  induction fs generalizing cs with
  | nil=>exact h
  | cons f fs ih=>
    intro c hc
    change g c=f ((ps++cs).drop ps.length) at hc
    rw [List.drop_append_of_le_length (by omega)] at hc
    simp at hc
    have hh:=ih (cs++[c]) (h c hc)
    simpa [List.append_assoc] using hh

theorem prefix_winning (g:A→B)(z:B)(move:A→B)(fs:List (List A→B))(h:Wins g [] fs):
    Wins g [] ((fun _=>z)::(fun cs=> (cs.head?.map move).getD z)::suffix 2 fs):=by
  intro c0 h0 c1 h1
  have hh:=ignored g [c0,c1] [] fs h
  simpa using hh

#print axioms prepend_literal
#print axioms ignored
#print axioms prefix_winning
end
end ATG.G2740.Herbrand
