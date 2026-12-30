import BranchPC2819
import PaperIIConePack
namespace Z2819
open ATG.PaperII

def wireBranch (x:Bool×Word):Word:=x.1::x.2
def wireFour (z:Four):Word:=ConePack.encode
  [wireBranch (z false false),wireBranch (z false true),wireBranch (z true false),wireBranch (z true true)]
def tupleFour (a b c d:Bool×Word):Four
  | false,false=>a
  | false,true=>b
  | true,false=>c
  | true,true=>d
def readFour (w:Word):Option Four:=
  match ConePack.decode w with
  | some [a::u,b::v,c::s,d::t]=>some (tupleFour (a,u) (b,v) (c,s) (d,t))
  | _=>none

theorem tupleFour_eta (z:Four):
    tupleFour (z false false) (z false true) (z true false) (z true true)=z:=by
  funext x y;cases x <;> cases y <;> rfl

theorem wire_roundtrip (z:Four):readFour (wireFour z)=some z:=by
  simp [wireFour,readFour,wireBranch,ConePack.decode_complete,tupleFour_eta]

theorem wire_length (z:Four):
    (wireFour z).length=2*((z false false).2.length+(z false true).2.length+
      (z true false).2.length+(z true true).2.length)+17:=by
  rw [wireFour,ConePack.encode_exact]
  simp [wireBranch]
  omega

def mixedChecker (P Q:Checker)(F z:Word):Bool:=
  match z with
  | []=>false
  | false::w=>P F w
  | true::w=>match RawParser.parse F,readFour w with
    | some f,some z=>mixedAccept P Q f z
    | _,_=>false

theorem mixedChecker_accept (P Q:Checker)(f:CNF)(z:Four):
    mixedChecker P Q (encodeCNF f) (true::wireFour z)=mixedAccept P Q f z:=by
  simp [mixedChecker,RawParser.parse_complete,wire_roundtrip]

theorem mixedChecker_sound (P Q:Checker)(hP:Sound P)(hQ:Sound Q):Sound (mixedChecker P Q):=by
  intro F z hz a
  cases z with
  | nil=>simp [mixedChecker] at hz
  | cons b w=>
    cases b
    · exact hP F w hz a
    · simp only [mixedChecker] at hz
      cases hF:RawParser.parse F with
      | none=>simp [hF] at hz
      | some f=>
        cases hr:readFour w with
        | none=>simp [hF,hr] at hz
        | some q=>
          simp only [hF,hr] at hz
          rw [←RawParser.parse_sound hF]
          exact mixed_sound P Q hP hQ f q hz a

def Complete (P:Checker):Prop:=∀ F,(∃f,RawParser.parse F=some f)→
  (∀a,RawParser.verify F a=false)→∃p,P F p=true
theorem mixedChecker_complete (P Q:Checker)(hP:Complete P):Complete (mixedChecker P Q):=by
  intro F hF hu
  obtain ⟨z,hz⟩:=hP F hF hu
  exact ⟨false::z,hz⟩

#print axioms wire_roundtrip
#print axioms wire_length
#print axioms mixedChecker_accept
#print axioms mixedChecker_sound
#print axioms mixedChecker_complete
end Z2819
