import PaperIInvalidSearchHeader
import PaperIHardSimpleRows

/-! Native default trace checker: the usable positive header determines
the rank, and the invalid table is genuinely frozen at rejecting state
q+1 with true origin heads, blank work, and empty output. -/
namespace PaperI.InvalidSearchTrace
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open PaperI.TransitionProof PaperI.DynamicProof PaperI.LiveProof PaperI.HardNative
set_option maxHeartbeats 1800000
set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

def invalidStatic : Formula :=
  .and defaultHeader (.and (renameSformula (fun _=>1) rankFormula)
    (.not (fullCodeFormula .search)))

def invalidBody : Formula :=
  let k:=Kind.search
  let area:=add dynRankSize (mul (succ dynT) (dynRowSize k))
  (NativeFormula.and (eq (len 2) (succ dynN))
    (NativeFormula.and (bit dynN 2)
    (NativeFormula.and (eq (len 1) (succ area))
    (NativeFormula.and (bit area 1)
      (all dynT fun i=>all (dynRowSize k) fun j=>imp (lt j (dynRowSize k))
        (iff (bit (add (dynBase k i) j) 1)
          (NativeFormula.or (eq j (succ dynQ))
          (NativeFormula.or (eq j (add dynQ (numeral 2)))
          (NativeFormula.or (eq j dynHeadBase)
          (NativeFormula.or (eq j (add dynHeadBase (succ dynT)))
            (eq j (dynOutBase k)))))))))))) 0

def invalidNativeTraceFormula : Formula := .and invalidStatic invalidBody

theorem parsed_traceQ {E : Bits} {C : Code} (hp:parseMarked .search E=some C) : traceQ E=C.q := by
  obtain ⟨body,he,hq,_,_,_⟩:=parseMarked_exact hp
  rw [he]
  exact traceQ_usable (unmark_mark _) (header_write _ _) hq

theorem invalidStatic_sem (q b n T : Nat) (E W F : Bits) :
    Eval listModel (dynamicEnv q b n T) (traceStrings E W F) invalidStatic ↔
      q=traceQ E ∧ parseMarked .search E=none ∧
      ∃ R,rankPrefix q b W=some R ∧ RankOK q b R := by
  unfold invalidStatic
  simp only [Eval,defaultHeader_sem]
  have hR : Eval listModel (dynamicEnv q b n T) (traceStrings E W F)
      (renameSformula (fun _=>1) rankFormula) ↔
      ∃ R,rankPrefix q b W=some R ∧ RankOK q b R := by
    rw [renameSformula_eval]
    change Eval listModel (dynamicEnv q b n T) (fun _=>W) rankFormula ↔ _
    rw [show Eval listModel (dynamicEnv q b n T) (fun _=>W) rankFormula ↔
        Eval listModel (bodyEnv q b) (fun _=>W) rankFormula by
      apply formula_local _ rankFormula_scoped
      · intro j hj
        have he:j=0∨j=1:=by omega
        rcases he with rfl|rfl <;> rfl
      · intro j hj; rfl]
    exact rankFormula_exact _ _ _
  have hC : Eval listModel (dynamicEnv q b n T) (traceStrings E W F) (fullCodeFormula .search) ↔
      Eval listModel (bodyEnv q b) (fun i=>if i=0 then E else W) (fullCodeFormula .search) := by
    apply formula_local _ (fullCodeFormula_scoped _)
    · intro j hj
      have he:j=0∨j=1:=by omega
      rcases he with rfl|rfl <;> rfl
    · intro j hj
      have he:j=0∨j=1:=by omega
      rcases he with rfl|rfl <;> rfl
  rw [hR,hC]
  constructor
  · rintro ⟨hq,⟨R,hp,hR⟩,hn⟩
    refine ⟨hq,?_,R,hp,hR⟩
    cases hc:parseMarked .search E with
    | none=>rfl
    | some C=>
      exact False.elim (hn ((fullCodeFormula_parser hp hR).mpr ⟨C,hc,(parsed_traceQ hc).symm.trans hq.symm⟩))
  · rintro ⟨hq,hp,R,hr,hR⟩
    refine ⟨hq,⟨R,hr,hR⟩,?_⟩
    intro h
    obtain ⟨C,hC,_⟩:=(fullCodeFormula_parser hr hR).mp h
    rw [hp] at hC
    contradiction

theorem invalidBody_sem (q n T : Nat) (E W F : Bits) :
    Eval listModel (dynamicEnv q (width q) n T) (traceStrings E W F) invalidBody ↔
      F.length=n+1 ∧ bitAt F n ∧
      W.length=(q+2)*width q+(T+1)*(wireCodec .search q n T).size+1 ∧
      bitAt W ((q+2)*width q+(T+1)*(wireCodec .search q n T).size) ∧
      ∀ i≤T,∀ j<(wireCodec .search q n T).size,
        bitAt W (rowBase .search q n T i+j) ↔
        bitAt (simpleWire q n T (q+1) 0) j := by
  have hs:(wireCodec .search q n T).size=q+2+(n+2)+8*(T+1):=by simp [wireCodec_size,tapes,outWidth];omega
  have he : ∀ j<(wireCodec .search q n T).size,
      bitAt (simpleWire q n T (q+1) 0) j ↔
      j=q+1∨j=q+2∨j=q+2+(n+2)∨j=q+2+(n+2)+(T+1)∨j=q+2+(n+2)+6*(T+1) := by
    intro j hj
    exact simpleWire_bit q n T (q+1) 0 j le_rfl (by omega) hj
  simp only [invalidBody]
  simp [NativeFormula.and,NativeFormula.or,iff,imp,lt,eq,bit,len,all,free,add,succ,mul,
    numeral,one,Eval,evalTerm,listModel,dynamicEnv,traceStrings,push,
    dynRankSize,dynQ,dynB,dynT,dynN,dynRowSize,dynBase,dynOutBase,dynCellBase,dynHeadBase,
    dynK,eval_natTerm_expanded,tapes,rowBase,hs,bitAt,Nat.lt_iff_le_and_ne,Nat.add_assoc]
  have h8:2*(T+1)+(4*(T+1)+2*(T+1))=8*(T+1):=by omega
  have h6:2*(T+1)+4*(T+1)=6*(T+1):=by omega
  simp only [h8,h6]
  intro _ _
  constructor
  · rintro ⟨hl,hb,ha⟩
    refine ⟨hl,hb,?_⟩
    intro i hi j hj hne
    have hj':j<(wireCodec .search q n T).size:=by omega
    have hh:=he j hj'
    unfold bitAt at hh
    have h':=ha i hi j hj hne
    apply Bool.eq_iff_iff.mpr
    exact (Iff.intro h'.1 h'.2).trans (by simpa [Nat.add_assoc,List.getD_eq_getElem?_getD] using hh.symm)
  · rintro ⟨hl,hb,ha⟩
    refine ⟨hl,hb,?_⟩
    intro i hi j hj hne
    have hj':j<(wireCodec .search q n T).size:=by omega
    have hh:=he j hj'
    unfold bitAt at hh
    have h':=Bool.eq_iff_iff.mp (ha i hi j hj hne)
    have hh' := h'.trans (by simpa [Nat.add_assoc,List.getD_eq_getElem?_getD] using hh)
    exact ⟨hh'.1,hh'.2⟩

#print axioms parsed_traceQ
#print axioms invalidStatic_sem
#print axioms invalidBody_sem
end PaperI.InvalidSearchTrace
