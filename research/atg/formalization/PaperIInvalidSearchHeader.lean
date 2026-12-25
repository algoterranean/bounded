import PaperILiveProof

/-! Literal default-header semantics for malformed native search tables. -/
namespace PaperI.InvalidSearchTrace
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.TransitionProof
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

def usableHeader (q : E) : P :=
  NativeFormula.and (le one q)
    (existsN (len 0) fun m=>NativeFormula.and (eq (succ m) (len 0))
      (NativeFormula.and (bit m 0) (NativeFormula.and (lt q m)
        (NativeFormula.and (NativeFormula.not (bit q 0))
          (all q fun j=>imp (lt j q) (bit j 0))))))

def defaultHeader : Formula :=
  (NativeFormula.or (usableHeader dynQ)
    (NativeFormula.and (eq dynQ one)
      (NativeFormula.not (existsN (len 0) fun q=>usableHeader q)))) 0

def Usable (E : Bits) (q : Nat) : Prop :=
  0<q ∧ ∃ m, E.length=m+1 ∧ bitAt E m ∧ q<m ∧ ¬bitAt E q ∧ ∀ j<q, bitAt E j

theorem usable_header_exact (E : Bits) (q : Nat) :
    Usable E q ↔ 0<q ∧ ∃ body,E=mark (List.replicate q true++false::body) := by
  constructor
  · rintro ⟨hq,m,hl,hm,hlt,hzero,hpre⟩
    let A:=m-(q+1)
    have he:E.length=q+1+A+1:=by dsimp [A];omega
    have hidx:m=q+1+A:=by dsimp [A];omega
    obtain ⟨body,hb,_⟩:=recover_header he (hidx ▸ hm) hpre hzero
    exact ⟨hq,body,hb⟩
  · rintro ⟨hq,body,rfl⟩
    refine ⟨hq,q+1+body.length,?_,?_,by omega,(headered_first q body).2,(headered_first q body).1⟩
    · simp [mark];omega
    · have hlen:(List.replicate q true++false::body : Bits).length=q+1+body.length:=by simp;omega
      rw [←hlen]
      unfold bitAt
      simp [mark,List.getD_eq_getElem?_getD,List.getElem?_append_right]

theorem usable_traceQ {E : Bits} {q : Nat} (h:Usable E q) : traceQ E=q := by
  obtain ⟨hq,body,rfl⟩:=(usable_header_exact E q).mp h
  exact traceQ_usable (unmark_mark _) (header_write _ _) hq

theorem traceQ_cases (E : Bits) :
    (Usable E (traceQ E)) ∨ (traceQ E=1 ∧ ¬∃ q,Usable E q) := by
  by_cases h:∃ q,Usable E q
  · obtain ⟨q,hq⟩:=h
    left
    rw [usable_traceQ hq]
    exact hq
  · right
    refine ⟨?_,h⟩
    unfold traceQ
    cases hm:unmark E with
    | none => rfl
    | some raw =>
      cases hh:header raw with
      | none => simp [hh]
      | some p =>
        obtain ⟨q,body⟩:=p
        by_cases hq:0<q
        · exact False.elim (h ⟨q,(usable_header_exact E q).mpr
            ⟨hq,body,(unmark_exact hm).trans (congrArg mark (header_exact hh))⟩⟩)
        · simp [hh,hq]

theorem defaultHeader_sem (q b n T : Nat) (E W F : Bits) :
    Eval listModel (dynamicEnv q b n T) (traceStrings E W F) defaultHeader ↔ q=traceQ E := by
  have h : Eval listModel (dynamicEnv q b n T) (traceStrings E W F) defaultHeader ↔
      Usable E q ∨ (q=1 ∧ ¬∃ q',Usable E q') := by
    simp [defaultHeader,usableHeader,Usable,NativeFormula.and,NativeFormula.or,NativeFormula.not,
      all,existsN,imp,lt,le,eq,bit,one,succ,add,dynQ,free,len,Eval,evalTerm,listModel,
      dynamicEnv,traceStrings,push,Nat.lt_iff_le_and_ne]
    unfold bitAt
    grind
  rw [h]
  clear h
  constructor
  · rintro (h|⟨rfl,h⟩)
    · exact (usable_traceQ h).symm
    · rcases traceQ_cases E with ht|ht
      · exact False.elim (h ⟨_,ht⟩)
      · exact ht.1.symm
  · intro h
    subst q
    exact traceQ_cases E

#print axioms usable_header_exact
#print axioms usable_traceQ
#print axioms traceQ_cases
#print axioms defaultHeader_sem
end PaperI.InvalidSearchTrace
