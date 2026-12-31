import ValTransport3331
namespace PaperI.PrefixReverse.Z3331
open ATG.TwoSorted PaperI.NativeFormula PaperI.PrefixCNF PaperI.PrefixTokens
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open scoped Classical
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
variable {M : Model} (F : BasicFacts M) (H : FullFormula.Satisfies M V0.Axiom) (s : SEnv M)
include F H s

def RawHead3331(V:M.Str)(N:M.Num):Prop:=
 M.length V=suc M (M.mul (nv M 3) N)∧M.bit (M.mul (nv M 3) N) V

def WitnessAt3331(R:M.Num→M.Num→Prop)(a:M.Str)(cap:M.Num):Prop:=
  M.length a=suc M (suc M cap)∧M.bit (suc M cap) a∧MaxName3331 R cap∧AllHit3331 R (fun i=>M.bit i a)

omit F H s in
theorem verifier_split3331(V a:M.Str)(N:M.Num):
    GlobalRawVerifier M V a N↔
     RawHead3331 V N∧GlobalRawGrammar M (GlobalRawCode M V N) N∧
       ∃cap,WitnessAt3331 (GlobalRawCode M V N) a cap:=by
  unfold GlobalRawVerifier RawHead3331 WitnessAt3331 MaxName3331 AllHit3331 Name3331
  constructor
  · rintro ⟨hl,hm,hg,cap,ha,ham,hbound,hmax,hh⟩
    refine ⟨⟨hl,hm⟩,hg,cap,ha,ham,⟨?_,hmax⟩,hh⟩
    rintro m ⟨b,k,i,p,hc,hli⟩
    exact hbound b k hc i m p hli
  · rintro ⟨⟨hl,hm⟩,hg,cap,ha,ham,⟨hbound,hmax⟩,hh⟩
    exact ⟨hl,hm,hg,cap,ha,ham,fun b k hc i m p hli=>hbound m ⟨b,k,i,p,hc,hli⟩,hmax,hh⟩

theorem raw_append_val3331(V W a:M.Str)(N n pol cap:M.Num)
    (hV:RawHead3331 V N)
    (hg:GlobalRawGrammar M (GlobalRawCode M V N) N)
    (hcap:MaxName3331 (GlobalRawCode M V N) cap)
    (hp:pol=M.zero∨pol=M.one)(hn:M.le n cap)
    (hW:RawHead3331 W (M.add N (M.add n (nv M 5))))
    (he:∀j c,GlobalRawCode M W (M.add N (M.add n (nv M 5))) j c↔
      appendStream3331 (GlobalRawCode M V N) (SignedUnit3331 M n pol) N j c):
    GlobalRawVerifier M W a (M.add N (M.add n (nv M 5)))↔
      GlobalRawVerifier M V a N∧(M.bit n a↔pol=M.one):=by
  let R:=GlobalRawCode M V N
  let U:=SignedUnit3331 M n pol
  let L:=M.add n (nv M 5)
  let S:=appendStream3331 R U N
  have hu:=signedUnitGrammar3331 F H s n pol hp
  have hpos:strict M M.zero L:=by
    obtain ⟨_,_,ho,_,_⟩:=hu.2
    simpa [zero_add F H s] using (hu.1.1 _ _ ho).2
  have hS:=append_grammar3331 F H s R U N L hg hu hpos
  have hmax:=maxName_append3331 F H s R N n pol cap hg hp hcap hn
  have hEq:(GlobalRawCode M W (M.add N L))=S:=by
    funext j c
    exact propext (he j c)
  rw [verifier_split3331,verifier_split3331,hEq]
  rw [show GlobalRawGrammar M S (M.add N L)↔True from iff_true_intro hS,
      show GlobalRawGrammar M R N↔True from iff_true_intro hg]
  simp only [hV,hW,true_and]
  constructor
  · rintro ⟨d,ha,hm,hd,hh⟩
    have hdc:=maxName_unique3331 F H s S d cap hd hmax
    subst d
    obtain ⟨hOld,hBit⟩:=(hits_append3331 F H s R N n pol (fun i=>M.bit i a) hg hp).mp hh
    exact ⟨⟨cap,ha,hm,hcap,hOld⟩,hBit⟩
  · rintro ⟨⟨d,ha,hm,hd,hh⟩,hBit⟩
    have hdc:=maxName_unique3331 F H s R d cap hd hcap
    subst d
    exact ⟨cap,ha,hm,hmax,(hits_append3331 F H s R N n pol (fun i=>M.bit i a) hg hp).mpr ⟨hh,hBit⟩⟩

#print axioms verifier_split3331
#print axioms raw_append_val3331
end PaperI.PrefixReverse.Z3331
