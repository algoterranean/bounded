import PaperIHorizonCriterion1072
import PaperIHorizonMarked1072

/-! Exact old-language H/T sentences for a fixed bounded-matrix presentation
of the actual finite-record predicates. The only standard syntax interface
is pointwise correctness of the three supplied bounded checkers on literal
marked words, exactly the manuscript's native-model premise. -/
namespace ATG.PaperIHorizonLiteral1072
open ATG.NonstandardArithmetic ATG.NonstandardStrings ATG.PaperIHorizonCut1072
open ATG.PaperIHorizonRecords1072 ATG.PaperIHorizonCriterion1072
open ATG.PaperIHorizonCanonical1072 ATG.PaperIHorizonMarked1072
open ATG.TwoSorted Filter
noncomputable section
set_option maxHeartbeats 1800000

def markedF (j:Nat):Formula:=.not (.eq (.length j) .zero)

structure Literal (A:Spec) where
  validF : Formula
  traceF : Formula
  correctF : Formula
  valid_exact : ∀ (n:NEnv stdModel)(s:SEnv stdModel)(E:Bits),s 0=mark E→
    (Eval stdModel n s validF↔ A.valid (E,n 0))
  trace_exact : ∀ (n:NEnv stdModel)(s:SEnv stdModel)(E F C R:Bits),
    s 3=mark E→s 2=mark F→s 1=mark C→s 0=mark R→
    (Eval stdModel n s traceF↔A.trace (E,n 0) F C R)
  correct_exact : ∀ (n:NEnv stdModel)(s:SEnv stdModel)(E F C R:Bits),
    s 3=mark E→s 2=mark F→s 1=mark C→s 0=mark R→
    (Eval stdModel n s correctF↔A.correct (E,n 0) F C R)

def guard (j:Nat):FullFormula:=.bounded (markedF j)
def hSentence {A:Spec}(L:Literal A):FullFormula :=
  .allS <| .allN <| .implies (.and (guard 0) (.bounded L.validF)) <|
    .someS <| .and (guard 0) <| .someS <| .and (guard 0) <| .someS <| .and (guard 0) <|
      .and (.bounded L.traceF) (.not (.bounded L.correctF))

def tSentence {A:Spec}(L:Literal A):FullFormula :=
  .someS <| .someN <| .and (guard 0) <| .and (.bounded L.validF) <| .allS <|
    .implies (guard 0) <| .someS <| .and (guard 0) <| .someS <| .and (guard 0) <|
      .and (.bounded L.traceF) (.bounded L.correctF)

theorem cw_reps {b:Base}(s:SEnv (canonical b)):
    Srep (fun j=>cwRep (s j))=(embed b).sImage s :=
  funext fun j=>cwRep_exact (s j)

theorem mark_coords {b:Base}(E:Word b):∀ᶠ i in (U:Filter Nat),
    cwRep (markWord E) i=mark (wr E i) :=
  Quotient.exact (cwRep_exact (markWord E))

theorem valid_eval {b:Base}{A:Spec}(L:Literal A)(n:NEnv (canonical b))(s:SEnv (canonical b))
    (E:Word b)(c:Num b)(hn:n 0=c)(hs:s 0=markWord E):
    Eval (canonical b) n s L.validF↔valid A E c := by
  rw [eval_coordinates b L.validF n s _ (cw_reps s)]
  unfold valid
  have hcoord:=mark_coords E
  have h:∀ᶠ i in (U:Filter Nat),
      Eval stdModel (natAt (fun j=>nr (n j)) i) (strAt (fun j=>cwRep (s j)) i) L.validF ↔
      A.valid (wr E i,nr c i) := hcoord.mono fun i hi=>by
    have hp:(strAt (fun j=>cwRep (s j)) i) 0=mark (wr E i):=by change cwRep (s 0) i=_;rw [hs,hi]
    have he:=L.valid_exact (natAt (fun j=>nr (n j)) i) _ (wr E i) hp
    change _↔A.valid (wr E i,nr (n 0) i) at he
    rwa [hn] at he
  exact Filter.eventually_congr h

theorem relation_eval {b:Base}(P:Pair→Bits→Bits→Bits→Prop)(p:Formula)
    (pex:∀ (n:NEnv stdModel)(s:SEnv stdModel)(E F C R:Bits),
      s 3=mark E→s 2=mark F→s 1=mark C→s 0=mark R→
      (Eval stdModel n s p↔P (E,n 0) F C R))
    (n:NEnv (canonical b))(s:SEnv (canonical b))(E F C R:Word b)(c:Num b)
    (hn:n 0=c)(he:s 3=markWord E)(hf:s 2=markWord F)(hc:s 1=markWord C)(hr:s 0=markWord R):
    Eval (canonical b) n s p↔∀ᶠ i in (U:Filter Nat),P (wr E i,nr c i) (wr F i) (wr C i) (wr R i) := by
  rw [eval_coordinates b p n s _ (cw_reps s)]
  have h:=(mark_coords E).and ((mark_coords F).and ((mark_coords C).and (mark_coords R)))
  apply Filter.eventually_congr
  exact h.mono fun i hi=>by
    have h1:(strAt (fun j=>cwRep (s j)) i) 3=mark (wr E i):=by change cwRep (s 3) i=_;rw [he,hi.1]
    have h2:(strAt (fun j=>cwRep (s j)) i) 2=mark (wr F i):=by change cwRep (s 2) i=_;rw [hf,hi.2.1]
    have h3:(strAt (fun j=>cwRep (s j)) i) 1=mark (wr C i):=by change cwRep (s 1) i=_;rw [hc,hi.2.2.1]
    have h4:(strAt (fun j=>cwRep (s j)) i) 0=mark (wr R i):=by change cwRep (s 0) i=_;rw [hr,hi.2.2.2]
    have hp:=pex (natAt (fun j=>nr (n j)) i) _ (wr E i) (wr F i) (wr C i) (wr R i) h1 h2 h3 h4
    change _↔P (wr E i,nr (n 0) i) _ _ _ at hp
    rwa [hn] at hp

theorem trace_eval {b:Base}{A:Spec}(L:Literal A)(n:NEnv (canonical b))(s:SEnv (canonical b))
    (E F C R:Word b)(c:Num b)(hn:n 0=c)(he:s 3=markWord E)(hf:s 2=markWord F)(hc:s 1=markWord C)(hr:s 0=markWord R):
    Eval (canonical b) n s L.traceF↔trace A E c F C R:=
  relation_eval A.trace L.traceF L.trace_exact n s E F C R c hn he hf hc hr

theorem correct_eval {b:Base}{A:Spec}(L:Literal A)(n:NEnv (canonical b))(s:SEnv (canonical b))
    (E F C R:Word b)(c:Num b)(hn:n 0=c)(he:s 3=markWord E)(hf:s 2=markWord F)(hc:s 1=markWord C)(hr:s 0=markWord R):
    Eval (canonical b) n s L.correctF↔correct A E c F C R:=
  relation_eval A.correct L.correctF L.correct_exact n s E F C R c hn he hf hc hr

theorem guard_eval {b:Base}(j:Nat)(n:NEnv (canonical b))(s:SEnv (canonical b)):
    FullFormula.Holds (canonical b) n s (guard j)↔Marked (s j):=
  marked_eval (s j) j n s rfl

theorem h_literal {b:Base}{A:Spec}(L:Literal A)(n:NEnv (canonical b))(s:SEnv (canonical b)):
    FullFormula.Holds (canonical b) n s (hSentence L)↔H b A := by
  simp only [hSentence,FullFormula.Holds,guard_eval]
  constructor
  · intro hh E c hv
    obtain ⟨F,hF,C,hC,R,hR,ht,hn⟩:=hh (markWord E) c
      ⟨markWord_marked E,(valid_eval L _ _ E c rfl rfl).mpr hv⟩
    obtain ⟨f,rfl⟩:=mark_surjective F hF
    obtain ⟨cc,rfl⟩:=mark_surjective C hC
    obtain ⟨r,rfl⟩:=mark_surjective R hR
    exact ⟨f,cc,r,(trace_eval L _ _ E f cc r c rfl rfl rfl rfl rfl).mp ht,
      fun h=>hn ((correct_eval L _ _ E f cc r c rfl rfl rfl rfl rfl).mpr h)⟩
  · intro hh E c ⟨he,hv⟩
    obtain ⟨e,rfl⟩:=mark_surjective E he
    obtain ⟨F,C,R,ht,hn⟩:=hh e c ((valid_eval L _ _ e c rfl rfl).mp hv)
    exact ⟨markWord F,markWord_marked F,markWord C,markWord_marked C,markWord R,markWord_marked R,
      (trace_eval L _ _ e F C R c rfl rfl rfl rfl rfl).mpr ht,
      fun h=>hn ((correct_eval L _ _ e F C R c rfl rfl rfl rfl rfl).mp h)⟩

theorem t_literal {b:Base}{A:Spec}(L:Literal A)(n:NEnv (canonical b))(s:SEnv (canonical b)):
    FullFormula.Holds (canonical b) n s (tSentence L)↔T b A := by
  simp only [tSentence,FullFormula.Holds,guard_eval]
  constructor
  · rintro ⟨E,c,hE,hv,hh⟩
    obtain ⟨e,rfl⟩:=mark_surjective E hE
    refine ⟨e,c,(valid_eval L _ _ e c rfl rfl).mp hv,?_⟩
    intro F
    obtain ⟨C,hC,R,hR,ht,hc⟩:=hh (markWord F) (markWord_marked F)
    obtain ⟨cc,rfl⟩:=mark_surjective C hC
    obtain ⟨r,rfl⟩:=mark_surjective R hR
    exact ⟨cc,r,(trace_eval L _ _ e F cc r c rfl rfl rfl rfl rfl).mp ht,
      (correct_eval L _ _ e F cc r c rfl rfl rfl rfl rfl).mp hc⟩
  · rintro ⟨E,c,hv,hh⟩
    refine ⟨markWord E,c,markWord_marked E,(valid_eval L _ _ E c rfl rfl).mpr hv,?_⟩
    intro F hF
    obtain ⟨f,rfl⟩:=mark_surjective F hF
    obtain ⟨C,R,ht,hc⟩:=hh f
    exact ⟨markWord C,markWord_marked C,markWord R,markWord_marked R,
      (trace_eval L _ _ E f C R c rfl rfl rfl rfl rfl).mpr ht,
      (correct_eval L _ _ E f C R c rfl rfl rfl rfl rfl).mpr hc⟩

#print axioms valid_eval
#print axioms relation_eval
#print axioms h_literal
#print axioms t_literal
end
end ATG.PaperIHorizonLiteral1072
