import PaperITerminalFormula
namespace G3438
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

/-- Model-independent local logic of the actual rankFormula pivots.
The range comparison uses only linear order, not standard finiteness. -/
def Pivot {I : Type} [LT I] (old new : I → Prop) (p : I) : Prop :=
  ¬old p ∧ new p ∧ (∀j, j<p → (old j ↔ new j)) ∧
    (∀j, p<j → old j ∧ ¬new j)

theorem pivot_unique {I : Type} [LinearOrder I] (old old' new new' : I → Prop)
    (p q : I) (he : ∀j, old j ↔ old' j)
    (hp : Pivot old new p) (hq : Pivot old' new' q) :
    p=q := by
  rcases lt_trichotomy p q with h | h | h
  · exact False.elim (hq.1 ((he q).mp (hp.2.2.2 q h).1))
  · exact h
  · exact False.elim (hp.1 ((he p).mpr (hq.2.2.2 p h).1))

theorem pivot_copy {I : Type} [LinearOrder I] (old old' new new' : I → Prop)
    (p q : I) (he : ∀j, old j ↔ old' j)
    (hp : Pivot old new p) (hq : Pivot old' new' q) :
    ∀j,new j ↔ new' j := by
  have h := pivot_unique old old' new new' p q he hp hq
  subst q
  intro j
  rcases lt_trichotomy j p with h | h | h
  · exact (hp.2.2.1 j h).symm.trans ((he j).trans (hq.2.2.1 j h))
  · subst j
    exact ⟨fun _=>hq.2.1,fun _=>hp.2.1⟩
  · exact ⟨fun x=>False.elim ((hp.2.2.2 j h).2 x),fun x=>False.elim ((hq.2.2.2 j h).2 x)⟩

def Lex {I : Type} [LT I] (a b : I → Prop) : Prop :=
  ∃p,¬a p ∧ b p ∧ ∀j,j<p→(a j↔b j)

theorem pivot_lex {I : Type} [LT I] {a b : I → Prop} {p : I}
    (hp:Pivot a b p):Lex a b := ⟨p,hp.1,hp.2.1,hp.2.2.1⟩

theorem lex_irrefl {I : Type} [LT I] (a:I→Prop):¬Lex a a := by
  rintro ⟨_,hn,hy,_⟩
  exact hn hy

theorem lex_trans {I : Type} [LinearOrder I] {a b c:I→Prop}
    (h:Lex a b)(h':Lex b c):Lex a c := by
  obtain ⟨p,hpa,hpb,hpp⟩:=h
  obtain ⟨q,hqb,hqc,hqq⟩:=h'
  rcases lt_trichotomy p q with hlt|he|hgt
  · exact ⟨p,hpa,(hqq p hlt).mp hpb,fun j hj=>(hpp j hj).trans (hqq j (lt_trans hj hlt))⟩
  · subst q
    exact False.elim (hqb hpb)
  · exact ⟨q,fun hqa=>hqb ((hpp q hgt).mp hqa),hqc,fun j hj=>(hpp j (lt_trans hj hgt)).trans (hqq j hj)⟩

/-- Actual literal firstRecord (NOT NativeOuter2998) yields a sign at fixed
raw even when the two records have different dimensions and lengths. -/
theorem literal_sign_standard {q b n t q' b' n' t' : Nat}
    {E F W W' : PaperI.Native.Bits} {v v' : Bool}
    (h : ATG.TwoSorted.Eval PaperI.NativeFormula.listModel
      (PaperI.RankFormula.dynamicEnv q b n t)
      (PaperI.TransitionProof.traceStrings E W F) (PaperI.TerminalFormula.firstRecord v))
    (h' : ATG.TwoSorted.Eval PaperI.NativeFormula.listModel
      (PaperI.RankFormula.dynamicEnv q' b' n' t')
      (PaperI.TransitionProof.traceStrings E W' F) (PaperI.TerminalFormula.firstRecord v')) :
      t=t' ∧ v=v' := PaperI.TerminalFormula.standard_firstRecord_functional h h'

#print axioms pivot_unique
#print axioms pivot_copy
#print axioms pivot_lex
#print axioms lex_irrefl
#print axioms lex_trans
#print axioms literal_sign_standard
end G3438
