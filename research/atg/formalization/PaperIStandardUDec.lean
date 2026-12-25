import PaperIActualDecisionSyntax
import PaperIAdviceGrant

/-! Exact standard-model bridge for the clock-free assertion. This is
a verification of the representation, NOT yet an implementation of a
universal finite exhaustive SAT decision machine. -/
set_option maxHeartbeats 1000000
namespace PaperI.StandardUDec
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATG.StandardV0 ATG.NonstandardStrings ATG.CanonicalStrings
open PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.TransitionProof
open PaperI.LiveProof PaperI.TerminalFormula PaperI.PrefixStandard
open PaperI.ActualDecisionSyntax PaperI.AdviceGrant
open ATG.GuardedPrefixTruthTable
noncomputable section

theorem std_legal_code {E : stdCanonical.Str} {C : Code} (hp : parseMarked .decision E.val=some C) :
    ValidDecCodeI stdCanonical E := by
  let W := actualWord .decision C [] 0
  let z : stdCanonical.Str := ⟨W,by unfold W actualWord packTrace;exact marked_canon _⟩
  have h := (valid_native_formula_exact (F:=[]) hp).mpr (actualWord_checks (F:=[]) 0 hp)
  have hstat := h.1
  rw [static_rebase] at hstat
  refine ⟨C.q,width C.q,z,?_⟩
  apply (std_evalI _ _ _).mpr
  have he : (fun i=>(if i=0 then E else z).val)=(fun i=>if i=0 then E.val else W) := by
    funext i;by_cases hi:i=0 <;> simp [hi,z]
  rwa [he]

theorem std_code_legal {E : stdCanonical.Str} (hp : ValidDecCodeI stdCanonical E) :
    ∃ C,parseMarked .decision E.val=some C := by
  obtain ⟨q,b,W,h⟩:=hp
  have hs := (std_evalI _ _ _).mp h
  have ht : Eval listModel (bodyEnv q b) (fun i=>if i=0 then E.val else W.val) (staticFormula .decision) := by
    have he : (fun i=>(if i=0 then E else W).val)=(fun i=>if i=0 then E.val else W.val) := by
      funext i;by_cases hi:i=0 <;> simp [hi]
    rw [he] at hs
    exact hs
  obtain ⟨C,R,hp,_,_,_⟩:=(staticFormula_exact .decision q b E.val W.val).mp ht
  exact ⟨C,hp⟩

def NativeFirst (C : Code) (raw : Bits) (v : Bool) : Prop :=
  ∃ t cs,firstTerminalRows .decision C raw t cs ∧
      (cs.getD t (initial .decision (some C) t)).state=(if v then C.q else C.q+1)

theorem std_terminal_exact {E V : stdCanonical.Str} {C : Code} {raw : Bits}
    (hp : parseMarked .decision E.val=some C) (hV : V.val=mark raw) (v : Bool) :
    TerminalI stdCanonical v E V ↔ NativeFirst C raw v := by
  constructor
  · rintro ⟨t,q,b,n,Z,h⟩
    have he := (std_evalI _ _ _).mp h
    have hs : (fun i=>(terminalStrings stdCanonical E V Z i).val)=traceStrings E.val Z.val (mark raw) := by
      funext i;by_cases h0:i=0 <;> by_cases h1:i=1 <;> simp [terminalStrings,traceStrings,h0,h1,hV]
    change Eval listModel (dynamicEnv q b n t) (fun i=>(terminalStrings stdCanonical E V Z i).val) _ at he
    rw [hs] at he
    obtain ⟨C',raw',R,X,cs,hp',_,_,hr,_,_,_,_,hf,hv⟩:=firstRecord_sound he
    have hC : C'=C := Option.some.inj (hp'.symm.trans hp)
    have hr' : raw'=raw := Option.some.inj ((unmark_mark raw').symm.trans (congrArg unmark hr.symm |>.trans (unmark_mark raw)))
    subst C';subst raw'
    exact ⟨t,cs,hf,hv⟩
  · rintro ⟨t,cs,hf,hv⟩
    obtain ⟨W,hW⟩:=firstRecord_complete hp hf hv
    obtain ⟨C',raw',R,X,cs',hp',_,_,hr,_,_,hpack,_,_,_⟩:=firstRecord_sound hW
    let Z : stdCanonical.Str := ⟨W,by rw [hpack];unfold packTrace;exact marked_canon _⟩
    refine ⟨t,C.q,width C.q,raw.length,Z,?_⟩
    apply (std_evalI _ _ _).mpr
    have hs : (fun i=>(terminalStrings stdCanonical E V Z i).val)=traceStrings E.val W (mark raw) := by
      funext i;by_cases h0:i=0 <;> by_cases h1:i=1 <;> simp [terminalStrings,traceStrings,h0,h1,hV,Z]
    change Eval listModel (dynamicEnv C.q (width C.q) raw.length t)
      (fun i=>(terminalStrings stdCanonical E V Z i).val) _
    rwa [hs]

def NativeClockFreeSAT : Prop :=
  ∃ E : stdCanonical.Str,∃ C : Code,parseMarked .decision E.val=some C ∧
    ∀ V : stdCanonical.Str,RawValidI stdCanonical V→
      ∃ raw : Bits,V.val=mark raw ∧
        ∃ v : Bool,NativeFirst C raw v ∧ (v=true↔RawSatI stdCanonical V)

theorem std_UDec_native (n : NEnv stdCanonical) (s : SEnv stdCanonical) :
    Holds stdCanonical n s UDecFormula ↔ NativeClockFreeSAT := by
  rw [UDecFormula_semI _ std_satisfies_V0]
  constructor
  · rintro ⟨E,hE,h⟩
    obtain ⟨C,hC⟩:=std_code_legal hE
    refine ⟨E,C,hC,?_⟩
    intro V hV
    have hm:=rawValid_markedI stdCanonical V hV
    obtain ⟨j,hL,hb⟩:=hm
    have hmark : V.val.length=(show Nat from j)+1 := hL
    obtain ⟨raw,hraw⟩:=ATG.GuardedGateCompiler.canon_unmark_nonempty V.property
      (by intro he;rw [he] at hmark;simp at hmark)
    have hr:=unmark_exact hraw
    refine ⟨raw,hr,?_⟩
    rcases h V hV with ⟨hY,hS⟩|⟨hN,hS⟩
    · exact ⟨true,(std_terminal_exact hC hr true).mp hY,by simp [hS]⟩
    · exact ⟨false,(std_terminal_exact hC hr false).mp hN,by simp [hS]⟩
  · rintro ⟨E,C,hC,h⟩
    refine ⟨E,std_legal_code hC,?_⟩
    intro V hV
    obtain ⟨raw,hr,v,hF,hS⟩:=h V hV
    cases v
    · exact Or.inr ⟨(std_terminal_exact hC hr false).mpr hF,fun hs=>Bool.false_ne_true (hS.mpr hs)⟩
    · exact Or.inl ⟨(std_terminal_exact hC hr true).mpr hF,hS.mp rfl⟩

#print axioms std_legal_code
#print axioms std_code_legal
#print axioms std_terminal_exact
#print axioms std_UDec_native
end
end PaperI.StandardUDec
