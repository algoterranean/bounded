import MixedWire2819
namespace Z2819
open ATG.PaperII

def firstOne (s:Bool)(i:Nat):Option Bool:=if i=0 then some s else none
def restrictOne (f:CNF)(s:Bool):CNF:=restrictCNF (firstOne s) f

theorem restrict_one_raw (f:CNF)(a:Word)(h:semanticVerify f a=true):
    ∃s b,RawParser.verify (encodeCNF (restrictOne f s)) b=true:=by
  let s:=a[0]?.getD false
  let r:=restrictOne f s
  let b:=a.take (formulaWidth r)
  have agree:∀c∈f,∀l∈c,∀v,firstOne s l.zeroBasedName=some v→a[l.zeroBasedName]?=some v:=by
    intro c hc l hl v hv
    unfold firstOne at hv
    split at hv
    · rename_i hi
      apply two_agree f a h c hc l hl v
      simpa [hi,firstTwo,s] using hv
    · contradiction
  have hb:semanticVerify r b=true:=restrict_semantic _ _ _ h agree
  exact ⟨s,b++[true],(RawParser.verify_iff _ _).mpr ⟨b,rfl,r,rfl,hb⟩⟩

abbrev Two:=Bool→Bool×Word
def oneBranch (P Q:Checker)(f:CNF)(z:Two)(s:Bool):Bool:=
  let r:=encodeCNF (restrictOne f s)
  if (z s).1 then Q r (z s).2 else P r (z s).2
def oneAccept (P Q:Checker)(f:CNF)(z:Two):Bool:=oneBranch P Q f z false && oneBranch P Q f z true

theorem one_sound (P Q:Checker)(hP:Sound P)(hQ:Sound Q)
    (f:CNF)(z:Two)(hz:oneAccept P Q f z=true)(a:Word):
    RawParser.verify (encodeCNF f) a=false:=by
  by_contra hn
  have htrue:RawParser.verify (encodeCNF f) a=true:=by
    cases h:RawParser.verify (encodeCNF f) a <;> simp_all
  obtain ⟨b,hb,g,hg,hgtrue⟩:=(RawParser.verify_iff _ _).mp htrue
  have he:g=f:=RawParser.formula_encoding_injective hg
  subst g
  obtain ⟨s,w,hw⟩:=restrict_one_raw f b hgtrue
  have hbranch:oneBranch P Q f z s=true:=by
    unfold oneAccept at hz
    simp only [Bool.and_eq_true] at hz
    cases s with | false=>exact hz.1 | true=>exact hz.2
  unfold oneBranch at hbranch
  split at hbranch
  · rw [hQ _ _ hbranch w] at hw;contradiction
  · rw [hP _ _ hbranch w] at hw;contradiction

def wireTwo (z:Two):Word:=ConePack.encode [wireBranch (z false),wireBranch (z true)]
def tupleTwo (a b:Bool×Word):Two
  | false=>a
  | true=>b
def readTwo (w:Word):Option Two:=
  match ConePack.decode w with
  | some [a::u,b::v]=>some (tupleTwo (a,u) (b,v))
  | _=>none

theorem tupleTwo_eta (z:Two):tupleTwo (z false) (z true)=z:=by
  funext x;cases x <;> rfl
theorem wireTwo_roundtrip (z:Two):readTwo (wireTwo z)=some z:=by
  simp [wireTwo,readTwo,wireBranch,ConePack.decode_complete,tupleTwo_eta]
theorem wireTwo_length (z:Two):(wireTwo z).length=2*((z false).2.length+(z true).2.length)+9:=by
  rw [wireTwo,ConePack.encode_exact]
  simp [wireBranch];omega

def oneChecker (P Q:Checker)(F z:Word):Bool:=
  match z with
  | []=>false
  | false::w=>P F w
  | true::w=>match RawParser.parse F,readTwo w with
    | some f,some z=>oneAccept P Q f z
    | _,_=>false

theorem oneChecker_accept (P Q:Checker)(f:CNF)(z:Two):
    oneChecker P Q (encodeCNF f) (true::wireTwo z)=oneAccept P Q f z:=by
  simp [oneChecker,RawParser.parse_complete,wireTwo_roundtrip]

theorem oneChecker_sound (P Q:Checker)(hP:Sound P)(hQ:Sound Q):Sound (oneChecker P Q):=by
  intro F z hz a
  cases z with
  | nil=>simp [oneChecker] at hz
  | cons b w=>cases b with
    | false=>exact hP F w hz a
    | true=>
      simp only [oneChecker] at hz
      cases hF:RawParser.parse F with
      | none=>simp [hF] at hz
      | some f=>
        cases hr:readTwo w with
        | none=>simp [hF,hr] at hz
        | some q=>
          simp only [hF,hr] at hz
          rw [←RawParser.parse_sound hF]
          exact one_sound P Q hP hQ f q hz a

theorem oneChecker_complete (P Q:Checker)(hP:Complete P):Complete (oneChecker P Q):=by
  intro F hF hu
  obtain ⟨z,hz⟩:=hP F hF hu
  exact ⟨false::z,hz⟩
#print axioms restrict_one_raw
#print axioms one_sound
#print axioms wireTwo_roundtrip
#print axioms wireTwo_length
#print axioms oneChecker_accept
#print axioms oneChecker_sound
#print axioms oneChecker_complete
end Z2819
