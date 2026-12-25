import GuardedAdviceUniversal
import GuardedAdviceSeedModel
import PaperIIINativeCeiling
import PaperIPrefixStandard

/-! Exact literal separately fixed native grants in the same advice-program hull.
The cap condition is on requested actual native elapsed time, not on a trace
surrogate. It is intentionally an explicit premise here, rather than claiming
that the fixed stretched-exponential seed cap dominates all subpower functions. -/
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
namespace PaperI.AdviceGrant
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATG.NonstandardArithmetic ATG.NonstandardStrings ATG.CanonicalStrings Filter
open ATG.GuardedAdviceHull ATG.GuardedAdvicePrograms ATG.GuardedAdviceUniversal
open ATG.GuardedAdviceSeedModel ATG.GuardedGateCompiler
open ATG.StandardV0
open PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.TransitionProof PaperI.LiveProof
open ATGPaperIIIGenericScanGrant ATGPaperIIIGenericScanRows ATGPaperIIIGenericScanHost
open ATGPaperIIINativeCeiling ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open PaperI.PrefixStandard
noncomputable section

def nativeAnte (g : Formula) (E : Bits) : Formula :=
  .and g (.and (fixedWordMatrix E 1)
    ((PaperI.NativeFormula.and (eq (len 0) (succ (free 4))) (bit (free 4) 0)) 0))

def nativeGrant (g : Formula) (E : Bits) (C : Code) : FullFormula :=
  .implies (.bounded (nativeAnte g E)) (.someS (.bounded (literalCheck C)))

def RepNums (G : AdviceSeed) (n : NEnv (hull G)) : NR :=
  fun j i=>nr G (nName G (n j)) i
def RepStrs (G : AdviceSeed) (s : SEnv (hull G)) : SR :=
  fun j i=>sr G (sName G (s j)) i

theorem repNums_eq (G : AdviceSeed) (n : NEnv (hull G)) :
    Nrep (RepNums G n)=(emb G).nImage n := by
  funext j; exact nName_den G (n j)

theorem repStrs_eq (G : AdviceSeed) (s : SEnv (hull G)) :
    Srep (RepStrs G s)=(emb G).sImage s := by
  funext j; exact sName_den G (s j)

theorem local_los (G : AdviceSeed) (p : Formula) (n : NEnv (hull G)) (s : SEnv (hull G)) :
    Eval (hull G) n s p ↔
      ∀ᶠ i in (U : Filter Nat), Eval stdModel (natAt (RepNums G n) i) (strAt (RepStrs G s) i) p := by
  rw [actual_absolute G,←repNums_eq,←repStrs_eq,bounded_los]

def CapAdequate (G : AdviceSeed) (g : Formula) : Prop :=
  ∀ n : NEnv (hull G),∀ s : SEnv (hull G),∀ᶠ i in (U : Filter Nat),
    Eval stdModel (natAt (RepNums G n) i) (strAt (RepStrs G s) i) g→
      RepNums G n 0 i≤G.cap (G.host i)

theorem marked_canon (raw : Bits) : Canon (mark raw) :=
  Or.inr (by simp [mark])

theorem parsed_canon {E : Bits} {C : Code} (hp : parseMarked .search E=some C) : Canon E := by
  obtain ⟨body,hE,_⟩:=parseMarked_exact hp
  rw [hE];exact marked_canon _

theorem coordinate_native_ante (g : Formula) {E : Bits} {C : Code} (hp : parseMarked .search E=some C)
    (n : NEnv stdCanonical) (s : SEnv stdCanonical)
    (h : Eval stdModel (stdInclusion.nImage n) (stdInclusion.sImage s) (nativeAnte g E)) :
    (s 1).val=E ∧ ∃ raw : Bits,(s 0).val=mark raw ∧ raw.length=n 4 := by
  have he := (std_absoluteness _ n s).mpr h
  change Eval stdCanonical n s g ∧ Eval stdCanonical n s (fixedWordMatrix E 1) ∧
    Eval stdCanonical n s ((PaperI.NativeFormula.and (eq (len 0) (succ (free 4))) (bit (free 4) 0)) 0) at he
  have hE := (word_matrix_model stdCanonical std_satisfies_V0 n s E 1 he.2.1).2
  have hcode : (s 1).val=E := by
    apply canon_ext (s 1).property (parsed_canon hp)
    intro i
    have hbit := hE i
    change rawBit (nv stdCanonical i) (s 1).val ↔ bitAt E i at hbit
    have hi : (show Nat from nv stdCanonical i)=i := std_nvI i
    have heq : rawBit (nv stdCanonical i) (s 1).val = rawBit i (s 1).val := congrArg (fun z : Nat=>rawBit z (s 1).val) hi
    exact (Iff.of_eq heq).symm.trans hbit
  have hF := he.2.2
  change (s 0).val.length=(show Nat from n 4)+1 ∧ bitAt (s 0).val (n 4) at hF
  have hne : (s 0).val≠[] := by intro hh; rw [hh] at hF; simp at hF
  obtain ⟨raw,hr⟩ := canon_unmark_nonempty (s 0).property hne
  have hraw := unmark_exact hr
  refine ⟨hcode,raw,hraw,?_⟩
  rw [hraw] at hF
  simp [mark] at hF
  exact hF.1

theorem coordinate_native_check (E : Bits) (C : Code) (hp : parseMarked .search E=some C)
    (n : NEnv stdCanonical) (s : SEnv stdCanonical) (W : stdCanonical.Str)
    (hE : (s 1).val=E) {raw : Bits} (hF : (s 0).val=mark raw) (hN : raw.length=n 4)
    (hW : checkPackedTrace .search E (mark raw) (n 0) W.val=true) :
    Eval stdModel (stdInclusion.nImage n) (stdInclusion.sImage (push W s)) (literalCheck C) := by
  apply (std_absoluteness _ _ _).mp
  rw [general_grant_check_sem]
  apply (std_evalI _ _ _).mpr
  have hq : (show Nat from nv stdCanonical C.q)=C.q := std_nvI _
  have hb : (show Nat from nv stdCanonical (width C.q))=width C.q := std_nvI _
  have hn : (fun i=> (show Nat from (@env stdCanonical (nv stdCanonical C.q) (nv stdCanonical (width C.q)) (n 4) (n 0) i)))=
      dynamicEnv C.q (width C.q) raw.length (n 0) := by
    funext i; unfold env dynamicEnv
    by_cases h0:i=0 <;> by_cases h1:i=1 <;> by_cases h2:i=2 <;> simp [h0,h1,h2,hq,hb,hN]
  have hs : (fun i=>(strings (s 1) W (s 0) i).val)=traceStrings E W.val (mark raw) := by
    funext i; by_cases h0:i=0 <;> by_cases h1:i=1 <;> simp [strings,traceStrings,h0,h1,hE,hF]
  change Eval listModel (fun i=> (show Nat from (@env stdCanonical (nv stdCanonical C.q) (nv stdCanonical (width C.q)) (n 4) (n 0) i)))
    (fun i=>(strings (s 1) W (s 0) i).val) (validNativeTraceFormula .search)
  rw [hn,hs]
  exact valid_native_formula_exact hp |>.mpr hW

theorem actual_native_grant (G : AdviceSeed) (g : Formula) (hcap : CapAdequate G g)
    {E : Bits} {C : Code} (hp : parseMarked .search E=some C)
    (n : NEnv (hull G)) (s : SEnv (hull G)) :
    Holds (hull G) n s (nativeGrant g E C) := by
  intro h
  have ha := (local_los G _ n s).mp h
  let Wp := AProgram.nativePrefix E (nName G (n 0)) (sName G (s 0))
  let W := namedStr G Wp
  refine ⟨W,?_⟩
  apply (actual_absolute G _ _ _).mpr
  let nr' := RepNums G n
  let sr' := push (sr G Wp) (RepStrs G s)
  have hs' : Srep sr'=(emb G).sImage (push W s) := by
    funext j; cases j with
    | zero=>rfl
    | succ j=>exact sName_den G (s j)
  rw [←repNums_eq G n,←hs',bounded_los]
  apply (ha.and (hcap n s)).mono
  intro i hi
  let ni : NEnv stdCanonical := fun j=>nr' j i
  let si : SEnv stdCanonical := fun j=>⟨RepStrs G s j i,sr_canon G (sName G (s j)) i⟩
  let wi : stdCanonical.Str := ⟨sr G Wp i,sr_canon G Wp i⟩
  have hi' : Eval stdModel (stdInclusion.nImage ni) (stdInclusion.sImage si) (nativeAnte g E) := hi.1
  obtain ⟨hE,raw,hF,hN⟩ := coordinate_native_ante g hp ni si hi'
  have hguard : Eval stdModel (natAt (RepNums G n) i) (strAt (RepStrs G s) i) g := hi.1.1
  have hc := hi.2 hguard
  have hwrite : checkPackedTrace .search E (mark raw) (ni 0) wi.val=true := by
    change checkPackedTrace .search E (mark raw) (ni 0) (guardedWord E (G.cap (G.host i)) (ni 0) (si 0).val)=true
    rw [hF]
    exact guardedWord_correct hc hp (unmark_mark raw)
  have hchk := coordinate_native_check E C hp ni si wi hE hF hN hwrite
  have hns : stdInclusion.nImage ni=natAt (RepNums G n) i := rfl
  have hss : stdInclusion.sImage (push wi si)=strAt sr' i := by
    funext j
    cases j <;> rfl
  rwa [hns,hss] at hchk

#print axioms repNums_eq
#print axioms repStrs_eq
#print axioms local_los
#print axioms marked_canon
#print axioms parsed_canon
#print axioms coordinate_native_ante
#print axioms coordinate_native_check
#print axioms actual_native_grant
end
end PaperI.AdviceGrant
