import PaperIISourceV0Comprehension1070
import BinaryPVGrammarBits

/-! Actual one-sorted binary carrier of the PCM source model: canonical
string quotient, represented natural coordinates, and both numerical
length and canonical-word projections. -/
namespace ATG.PaperII.BinaryCarrier1071
open ATG.PaperII ATG.PaperII.SourceModel ATG.PaperII.SaturatedSourceHull
open ATG.PaperII.LiteralVPVSourceHull ATG.PaperII.SourceOldBinding1069
open ATG.GrammarVPVSorted ATG.GrammarVPVFormation ATG.GrammarVPVBase
open ATG.GrammarVPVSchemes ATG.NonstandardStrings ATG.CanonicalStrings
open ATG.BinaryPVCut
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 10000
abbrev Bits:=PaperI.Native.Bits
abbrev BCar (U:Large Bits)(g:Nat→Routine):=TCar U g .str
def canonBits (a:Nat):Car .str:=⟨a.bits,bits_canon a⟩
def BRep (U:Large Bits)(g:Nat→Routine)(f:Bits→Nat):Prop:=
  TypedRep U g .str (fun x=>canonBits (f x))
def bqrep {U:Large Bits}{g:Nat→Routine}(f:Bits→Nat)(hf:BRep U g f):BCar U g:=
  qrep (fun x=>canonBits (f x)) hf

theorem bqrep_eq {U:Large Bits}{g:Nat→Routine}(f h:Bits→Nat)(hf:BRep U g f)(hh:BRep U g h):
    bqrep f hf=bqrep h hh↔EqU U f h:=by
  rw [bqrep,bqrep,qrep_eq]
  constructor
  · intro he
    exact U.mono (fun x hx=>by
      have hh:=congrArg (fun s:Car Ty.str=>decodeBits s.val) hx
      change decodeBits (f x).bits=decodeBits (h x).bits at hh
      rwa [decode_bits,decode_bits] at hh) he
  · intro he;exact U.mono (fun x hx=>congrArg canonBits hx) he

def bchoose {U:Large Bits}{g:Nat→Routine}(x:BCar U g):Bits→Nat:=
  fun a=>decodeBits ((chooseRep x).1 a).val

theorem bchoose_rep {U:Large Bits}{g:Nat→Routine}(x:BCar U g):BRep U g (bchoose x):=by
  unfold BRep
  apply typed_saturate U g (chooseRep x).2
  apply U.mono _ U.whole
  intro a _
  apply Subtype.ext
  exact decode_canon_bits _ ((chooseRep x).1 a).property

theorem bchoose_eq {U:Large Bits}{g:Nat→Routine}(x:BCar U g):
    bqrep (bchoose x) (bchoose_rep x)=x:=by
  calc
    _=qrep (chooseRep x).1 (chooseRep x).2:=by
      unfold bqrep
      apply (qrep_eq _ _ _ _).mpr
      apply U.mono _ U.whole
      intro a _
      apply Subtype.ext
      exact decode_canon_bits _ ((chooseRep x).1 a).property
    _=x:=chooseRep_eq x

def numProj (U:Large Bits)(g:Nat→Routine)(cl:CNClosed U g)(x:BCar U g):
    (oldModel U g cl).Num:=(oldModel U g cl).length x

def strProj (U:Large Bits)(g:Nat→Routine)(cl:CNClosed U g)(x:BCar U g):
    (oldModel U g cl).Str:=x

theorem str_onto (U:Large Bits)(g:Nat→Routine)(cl:CNClosed U g):
    Function.Surjective (strProj U g cl):=fun x=>⟨x,rfl⟩
theorem str_inj (U:Large Bits)(g:Nat→Routine)(cl:CNClosed U g):
    Function.Injective (strProj U g cl):=fun {_ _} h=>h

theorem length_rep (U:Large Bits)(g:Nat→Routine)(cl:CNClosed U g)(A:TRep U g .str):
    TypedRep U g .num (fun a=>(A.1 a).val.length):=cl.formed Code.len _ (fun _=>A.2)

theorem length_qrep (U:Large Bits)(g:Nat→Routine)(cl:CNClosed U g)(A:TRep U g .str):
    numProj U g cl (qrep A.1 A.2)=qrep (fun a=>(A.1 a).val.length) (length_rep U g cl A):=by
  change qapply U g cl lengthOp (fun _=>qrep A.1 A.2)=_
  exact qapply_closed U g cl lengthOp (cl.formed Code.len) (fun _=>A.1) (fun _=>A.2)

def ones (n:Nat):Car .str:=⟨List.replicate n true,by
  cases n with
  | zero=>exact Or.inl rfl
  | succ n=>
    right
    change (List.replicate (n+1) true).getLast?=some true
    induction n with
    | zero=>rfl
    | succ n ih=>simpa [List.replicate_succ] using ih⟩

def onesRep {U:Large Bits}{g:Nat→Routine}(A:TRep U g .num):TRep U g .str:=
  ⟨fun a=>ones (A.1 a),A.2⟩

theorem num_onto (U:Large Bits)(g:Nat→Routine)(cl:CNClosed U g):
    Function.Surjective (numProj U g cl):=by
  intro x
  let A:=chooseRep x
  let W:=onesRep A
  refine ⟨qrep W.1 W.2,?_⟩
  rw [length_qrep,←chooseRep_eq x]
  apply (qrep_eq _ _ _ _).mpr
  exact U.mono (fun a _=>List.length_replicate) U.whole

#print axioms bqrep_eq
#print axioms bchoose_rep
#print axioms bchoose_eq
#print axioms str_onto
#print axioms str_inj
#print axioms length_rep
#print axioms length_qrep
#print axioms num_onto
end
end ATG.PaperII.BinaryCarrier1071
