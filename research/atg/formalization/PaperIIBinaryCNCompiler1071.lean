import PaperIIBinaryCNComposition1071
import PaperIIBinaryCNSuccLenMsp1071
import PaperIIBinaryCNPrimitives1071
import PaperIIBinaryCarrier1071
import PaperIIBinaryStructure1071
/-! Full mutual binary formed Code/Term compilation into the actual CN
string language, with multiplication/notation constructor lemmas exposed.
The composition is a represented bounded bit comprehension with
computed polynomial guard, not an opaque closure assumption. -/
namespace ATG.PaperII.BinaryCNCompiler1071
open ATG.PaperII ATG.PaperII.SourceModel ATG.PaperII.LiteralVPVSourceHull
open ATG.PaperII.BinaryCarrier1071 ATG.PaperII.BinaryStructure1071
open ATG.PaperII.BinaryCNBase1071 ATG.PaperII.BinaryCNComposition1071
open ATG.PaperII.BinaryCNPrimitives1071 ATG.PaperII.BinaryCNSuccLenMsp1071
open ATG.GrammarVPVSorted
open ATG.BinaryPVFormation
noncomputable section
set_option maxHeartbeats 1500000
abbrev CNCode (n:Nat):=ATG.GrammarVPVFormation.Code n (BitsArg n) .str
abbrev CNTerm (n:Nat):=ATG.GrammarVPVFormation.CTerm n (BitsArg n) .str
open ATG.GrammarVPVFormation (realizeCode realizeTerm)

def TermRep {n:Nat}(t:Term n)(u:CNTerm n):Prop:=
  ∀ x,(eval (args x) (realizeTerm u)).val=(evalTerm t x).bits

def MulCompiler : Prop := ∃ d:CNCode 2,Rep .mul d
def NotationCompiler : Prop :=
  ∀ {n:Nat}(g:Code n)(h0 h1:Code (n+2))(b:Code (n+1))
    (G:CNCode n)(H0 H1:CNCode (n+2))(B:CNCode (n+1)),
    Rep g G→Rep h0 H0→Rep h1 H1→Rep b B→
    ∃ d:CNCode (n+1),Rep (.notation g h0 h1 b) d

mutual
theorem code_compile (hm:MulCompiler)(hn:NotationCompiler):
    {n:Nat}→(c:Code n)→∃ d:CNCode n,Rep c d
  | _,.zero=>⟨zeroCode,zero_rep⟩
  | _,.succ=>⟨succCode,succ_rep⟩
  | _,.add=>⟨addCode,add_rep⟩
  | _,.mul=>hm
  | _,.len=>⟨lenCode,len_rep⟩
  | _,.msp=>⟨mspCode,msp_rep⟩
  | _,.smash=>⟨smashCode,smash_rep⟩
  | _,.compose t=>by
    obtain ⟨u,hu⟩:=term_compile hm hn t
    refine ⟨strTermCode u,?_⟩
    intro x
    rw [strTermCode_exact]
    exact hu x
  | _,.notation g h0 h1 b=>by
    obtain ⟨G,hG⟩:=code_compile hm hn g
    obtain ⟨H0,hH0⟩:=code_compile hm hn h0
    obtain ⟨H1,hH1⟩:=code_compile hm hn h1
    obtain ⟨B,hB⟩:=code_compile hm hn b
    exact hn g h0 h1 b G H0 H1 B hG hH0 hH1 hB
theorem term_compile (hm:MulCompiler)(hn:NotationCompiler):
    {n:Nat}→(t:Term n)→∃ u:CNTerm n,TermRep t u
  | _,.var i=>⟨.var i,fun _=>rfl⟩
  | _,.app c ts=>by
    obtain ⟨d,hd⟩:=code_compile hm hn c
    let us:=fun j=>Classical.choose (term_compile hm hn (ts j))
    have hus:∀ j,TermRep (ts j) (us j):=fun j=>Classical.choose_spec (term_compile hm hn (ts j))
    refine ⟨.app d us,?_⟩
    intro x
    have he:(fun j=>eval (args x) (realizeTerm (us j)))=args (fun j=>evalTerm (ts j) x):=by
      funext j
      apply Subtype.ext
      exact hus j x
    change ((realizeCode d).run (fun j=>eval (args x) (realizeTerm (us j)))).val=_
    rw [he]
    exact hd _
end

theorem closure_from_compile (U:Large PaperI.Native.Bits)(g:Nat→Routine)
    (cl:CNClosed U g)(h:∀ n (c:Code n),∃ d:CNCode n,Rep c d):BClosed U g:=by
  intro n c r hr
  obtain ⟨d,hd⟩:=h n c
  have h1:=cl.formed d (fun j a=>canonBits (r j a)) hr
  apply typed_saturate U g h1
  apply U.mono _ U.whole
  intro a _
  apply Subtype.ext
  exact (hd (fun j=>r j a)).symm

#print axioms code_compile
#print axioms term_compile
#print axioms closure_from_compile
end
end ATG.PaperII.BinaryCNCompiler1071
