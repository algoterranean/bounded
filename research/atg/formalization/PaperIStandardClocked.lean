import PaperIOrdinaryAllWords
import PaperIClockedTerminal

/-! Exact standard interpretation of the actual ordinary polynomial
decision assertion: genuine first-terminal native rows at the inclusive
fixed exponent clock, on every marked raw input, malformed or valid. -/
namespace PaperI.StandardClocked
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.StandardV0
open ATG.NonstandardStrings ATG.CanonicalStrings ATG.PaperII
open PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.TransitionProof
open PaperI.LiveProof PaperI.TerminalFormula PaperI.PrefixStandard
open PaperI.ActualDecisionSyntax PaperI.AdviceGrant PaperI.StandardUDec
open PaperI.OrdinaryVerifier PaperI.OrdinaryAllWords
open ATGPaperIIIV0Arith
noncomputable section
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false

theorem std_marked_exact (V : stdCanonical.Str) :
    MarkedI stdCanonical V ↔ ∃ raw : Bits,V.val=mark raw := by
  constructor
  · rintro ⟨n,hL,hb⟩
    change Nat at n
    have hl : V.val.length=n+1 := hL
    have hb' : bitAt V.val n := by
      simpa [stdCanonical,rawBit,bitAt,List.getD_eq_getElem?_getD] using hb
    obtain ⟨raw,hr,_⟩:=marker_from_bits hl hb'
    exact ⟨raw,hr⟩
  · rintro ⟨raw,hr⟩
    refine ⟨raw.length,?_,?_⟩
    · change V.val.length=raw.length+1
      simp [hr,mark]
    · change rawBit raw.length V.val
      rw [hr]
      simp [rawBit,mark,List.getElem?_append_right]

theorem packedClock_marked {b t d : Nat} {W : Bits}
    (h:checkPackedClock b t d W=true) : Canon W := by
  unfold checkPackedClock at h
  cases hW:unpackClock t d W with
  | none=>simp [hW] at h
  | some rows=>
    unfold unpackClock at hW
    cases hM:unmark W with
    | none=>simp [hM] at hW
    | some raw=>rw [unmark_exact hM];exact marked_canon raw

theorem std_clock_eval (n t d : Nat) (W : stdCanonical.Str) :
    Eval stdCanonical (clockNums stdCanonical n t d) (fun _=>W) clockFormula ↔
      checkPackedClock (n+2) t d W.val=true := by
  rw [std_evalI]
  have hN : clockNums stdCanonical n t d=clockEnv (n+2) t d := by
    funext i
    unfold clockNums clockEnv
    by_cases h:i=0
    · simp [h,std_nvI]
      rfl
    · simp [h]
  rw [hN]
  exact clockFormula_checker _ _ _ _

theorem std_firstRecord_eval (E V Z : stdCanonical.Str) (q b n t : Nat) (v : Bool) :
    Eval stdCanonical (terminalNums stdCanonical q b n t) (terminalStrings stdCanonical E V Z) (firstRecord v) ↔
      Eval listModel (dynamicEnv q b n t) (traceStrings E.val Z.val V.val) (firstRecord v) := by
  rw [std_evalI]
  have hN:terminalNums stdCanonical q b n t=dynamicEnv q b n t:=by rfl
  have hS:(fun i=>(terminalStrings stdCanonical E V Z i).val)=traceStrings E.val Z.val V.val:=by
    funext i
    by_cases h0:i=0 <;> by_cases h1:i=1 <;> simp [terminalStrings,traceStrings,h0,h1]
  rw [hN,hS]

theorem std_clocked_terminal_exact {E V : stdCanonical.Str} {C : Code} {raw : Bits}
    (hp:parseMarked .decision E.val=some C) (hV:V.val=mark raw) (d : Nat) (v : Bool) :
    ClockedTerminalI stdCanonical v E V d ↔
      ∃ t cs,firstTerminalRows .decision C raw t cs ∧
        (cs.getD t (initial .decision (some C) t)).state=(if v then C.q else C.q+1) ∧
        t≤(raw.length+2)^d := by
  constructor
  · rintro ⟨t,q,b,n,Z,W,h,hclock⟩
    change Nat at t q b n
    have he:=(std_firstRecord_eval E V Z q b n t v).mp h
    rw [hV] at he
    obtain ⟨C',raw',R,X,cs,hp',_,_,hr,hn,_,_,_,hf,hv⟩:=firstRecord_sound he
    have hC:C'=C:=Option.some.inj (hp'.symm.trans hp)
    have hraw:raw'=raw:=Option.some.inj ((unmark_mark raw').symm.trans ((congrArg unmark hr.symm).trans (unmark_mark raw)))
    subst C';subst raw'
    have ht:1≤t:=hf.2.1
    have hclk:=(std_clock_eval n t d W).mp hclock
    rw [hn] at hclk
    exact ⟨t,cs,hf,hv,packedClock_sound (by omega) ht hclk⟩
  · rintro ⟨t,cs,hf,hv,ht⟩
    obtain ⟨Z,hZ⟩:=firstRecord_complete hp hf hv
    obtain ⟨C',raw',R,X,cs',_,_,_,_,_,_,hpack,_,_,_⟩:=firstRecord_sound hZ
    let Z' : stdCanonical.Str:=⟨Z,by rw [hpack];unfold packTrace;exact marked_canon _⟩
    obtain ⟨W,hW⟩:=packedClock_exists (b:=raw.length+2) (τ:=t) (d:=d) (by omega) hf.2.1 ht
    let W' : stdCanonical.Str:=⟨W,packedClock_marked hW⟩
    refine ⟨t,C.q,width C.q,raw.length,Z',W',?_,(std_clock_eval raw.length t d W').mpr hW⟩
    apply (std_firstRecord_eval E V Z' C.q (width C.q) raw.length t v).mpr
    rw [hV]
    exact hZ

def NativeClockSAT : Prop :=
  ∃ E : stdCanonical.Str,∃ C : Code,∃ d : Nat,
    parseMarked .decision E.val=some C ∧ 0<d ∧
      ∀ raw : Bits,∃ v : Bool,∃ t cs,firstTerminalRows .decision C raw t cs ∧
        (cs.getD t (initial .decision (some C) t)).state=(if v then C.q else C.q+1) ∧
        t≤(raw.length+2)^d ∧
        (v=true ↔ ∃ w : Bits,RawParser.verify (mark raw) (mark w)=true)

theorem standard_ordinary_TDec_native (n : NEnv stdCanonical) (s : SEnv stdCanonical) :
    Holds stdCanonical n s OrdinaryTDecFormula ↔ NativeClockSAT := by
  rw [OrdinaryTDecFormula_sem _ std_satisfies_V0]
  constructor
  · rintro ⟨E,d,hd,hE,h⟩
    obtain ⟨C,hC⟩:=std_code_legal hE
    refine ⟨E,C,d,hC,hd,?_⟩
    intro raw
    let V : stdCanonical.Str:=⟨mark raw,marked_canon raw⟩
    rcases h V ((std_marked_exact V).mpr ⟨raw,rfl⟩) with ⟨hY,hS⟩|⟨hN,hS⟩
    · obtain ⟨t,cs,hf,hv,ht⟩:=(std_clocked_terminal_exact hC (V:=V) rfl d true).mp hY
      exact ⟨true,t,cs,hf,hv,ht,by simp [(ordinary_sat_parser_all V).mp hS,V]⟩
    · obtain ⟨t,cs,hf,hv,ht⟩:=(std_clocked_terminal_exact hC (V:=V) rfl d false).mp hN
      exact ⟨false,t,cs,hf,hv,ht,by simp [show ¬∃ w : Bits,RawParser.verify (mark raw) (mark w)=true from
        fun h=>hS ((ordinary_sat_parser_all V).mpr h)]⟩
  · rintro ⟨E,C,d,hC,hd,h⟩
    refine ⟨E,d,hd,std_legal_code hC,?_⟩
    intro V hV
    obtain ⟨raw,hr⟩:=(std_marked_exact V).mp hV
    obtain ⟨v,t,cs,hf,hv,ht,hS⟩:=h raw
    have ht' := (std_clocked_terminal_exact hC hr d v).mpr ⟨t,cs,hf,hv,ht⟩
    cases v
    · exact Or.inr ⟨ht',fun hs=>Bool.false_ne_true (hS.mpr (by simpa [hr] using (ordinary_sat_parser_all V).mp hs))⟩
    · exact Or.inl ⟨ht',(ordinary_sat_parser_all V).mpr (by simpa [hr] using hS.mp rfl)⟩

#print axioms std_marked_exact
#print axioms packedClock_marked
#print axioms std_clock_eval
#print axioms std_firstRecord_eval
#print axioms std_clocked_terminal_exact
#print axioms standard_ordinary_TDec_native
end
end PaperI.StandardClocked
