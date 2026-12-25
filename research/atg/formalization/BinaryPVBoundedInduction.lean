import BinaryPVGrammarIndependence

/-! Inherited sharply bounded induction is not dropped: the actual
binary length cut satisfies ordinary induction for every term-bounded
formula in the intrinsic PV language. -/
namespace ATG.BinaryPVBoundedInduction
open ATG.BinaryPVFOL ATG.BinaryPVFormation ATG.BinaryPVOpenInduction ATG.BinaryPVCut
open ATG.BinaryPVProof ATG.BinaryPVBaseAxioms
open ATG.NonstandardArithmetic ATG.NonstandardStrings Filter
noncomputable section
set_option maxHeartbeats 1500000

inductive BForm : Nat→Type
  | openF {n:Nat}:OpenFormula n→BForm n
  | not {n:Nat}:BForm n→BForm n
  | and {n:Nat}:BForm n→BForm n→BForm n
  | or {n:Nat}:BForm n→BForm n→BForm n
  | imp {n:Nat}:BForm n→BForm n→BForm n
  | someLE {n:Nat}:Term n→BForm (n+1)→BForm n
  | allLE {n:Nat}:Term n→BForm (n+1)→BForm n

def bEmbed : {n:Nat}→BForm n→Form n
  | _,.openF p=>embedOpen p
  | _,.not p=>.not (bEmbed p)
  | _,.and p q=>.and (bEmbed p) (bEmbed q)
  | _,.or p q=>.or (bEmbed p) (bEmbed q)
  | _,.imp p q=>.imp (bEmbed p) (bEmbed q)
  | _,.someLE t p=>.some (.and (.le (.var 0) (weaken t)) (bEmbed p))
  | _,.allLE t p=>.all (.imp (.le (.var 0) (weaken t)) (bEmbed p))

theorem some_sem (M:Structure){n:Nat}(x:Env M n)(t:Term n)(p:BForm (n+1)):
    Holds M x (bEmbed (.someLE t p))↔
    ∃ y:M.Carrier,M.le y (value M t x)∧Holds M (extend y x) (bEmbed p):=by
  simp only [bEmbed,Holds,value_weaken,value,extend]
  rfl

theorem all_sem (M:Structure){n:Nat}(x:Env M n)(t:Term n)(p:BForm (n+1)):
    Holds M x (bEmbed (.allLE t p))↔
    ∀ y:M.Carrier,M.le y (value M t x)→Holds M (extend y x) (bEmbed p):=by
  simp only [bEmbed,Holds,value_weaken,value,extend]
  rfl

def tenv {n:Nat}(x:Fin n→Nat→Nat)(hx:∀ j,Retained (x j)):Env cutStructure n:=
  fun j=>ofRetained (x j) (hx j)

theorem bound_los {n:Nat}(x:Fin n→Nat→Nat)(hx:∀ j,Retained (x j))(t:Term n)(y:Nat→Nat)(hy:Retained y):
    cutStructure.le (ofRetained y hy) (value cutStructure t (tenv x hx))↔
      ∀ᶠ i in (U:Filter Nat),y i≤value standardStructure t (fun j=>x j i):=by
  change leM (ofSeq y) (value cutStructure t (tenv x hx)).val↔_
  rw [cut_value]
  change leM (ofSeq y) (cutTerm t (fun j=>ofRetained (x j) (hx j))).val↔_
  rw [cutTerm_seq,leM_seq]
  exact Filter.eventually_congr (Filter.Eventually.of_forall fun i=>by rw [standard_value])

theorem extend_tenv {n:Nat}(x:Fin n→Nat→Nat)(hx:∀ j,Retained (x j))(y:Nat→Nat)(hy:Retained y):
    extend (ofRetained y hy) (tenv x hx)=tenv (pushS y x) (retained_push y x hy hx):=
  push_env y x hy hx

theorem bounded_los : {n:Nat}→(p:BForm n)→(x:Fin n→Nat→Nat)→(hx:∀ j,Retained (x j))→
    (Holds cutStructure (tenv x hx) (bEmbed p)↔
      ∀ᶠ i in (U:Filter Nat),Holds standardStructure (fun j=>x j i) (bEmbed p))
  | _,.openF p,x,hx=>by
    simp only [bEmbed]
    rw [cut_open]
    exact (cutEval_los p x hx).trans (Filter.eventually_congr (Filter.Eventually.of_forall fun i=>(standard_open p _).symm))
  | _,.not p,x,hx=>by simp only [bEmbed,Holds,bounded_los p x hx,Ultrafilter.eventually_not]
  | _,.and p q,x,hx=>by simp only [bEmbed,Holds,bounded_los p x hx,bounded_los q x hx,Filter.eventually_and]
  | _,.or p q,x,hx=>by simp only [bEmbed,Holds,bounded_los p x hx,bounded_los q x hx,Ultrafilter.eventually_or]
  | _,.imp p q,x,hx=>by simp only [bEmbed,Holds,bounded_los p x hx,bounded_los q x hx,Ultrafilter.eventually_imp]
  | _,.someLE t p,x,hx=>by
    constructor
    · intro h
      obtain ⟨Y,hY,hp⟩:=(some_sem cutStructure _ t p).mp h
      let y:=rep Y.val
      have hy:Retained y:=retained_rep Y
      have he:Y=ofRetained y hy:=Subtype.ext (rep_exact _).symm
      rw [he] at hY hp
      rw [extend_tenv] at hp
      have hb:=(bound_los x hx t y hy).mp hY
      have hh:=(bounded_los p _ _).mp hp
      exact (hb.and hh).mono fun i hi=>(some_sem standardStructure _ t p).mpr
        ⟨y i,hi.1,by simpa only [BinaryPVOpenInduction.push_at] using hi.2⟩
    · intro h
      have he:=h.mono fun i hi=>(some_sem standardStructure _ t p).mp hi
      obtain ⟨y,hy⟩:=(eventually_exists_choice _).mp he
      have hyr:Retained y:=retained_down (term_good t x hx) (hy.mono fun i hi=>by rw [←standard_value];exact hi.1)
      apply (some_sem cutStructure _ t p).mpr
      refine ⟨ofRetained y hyr,(bound_los x hx t y hyr).mpr (hy.mono fun _ hi=>hi.1),?_⟩
      rw [extend_tenv]
      exact (bounded_los p _ _).mpr (hy.mono fun i hi=>by simpa only [BinaryPVOpenInduction.push_at] using hi.2)
  | _,.allLE t p,x,hx=>by
    constructor
    · intro h
      by_contra hn
      have he:∀ᶠ i in (U:Filter Nat),∃ y:Nat,y≤value standardStructure t (fun j=>x j i)∧
          ¬Holds standardStructure (extend y (fun j=>x j i)) (bEmbed p):=by
        apply (Ultrafilter.eventually_not.mpr hn).mono
        intro i hi
        have hh:¬(∀ y:Nat,y≤value standardStructure t (fun j=>x j i)→
            Holds standardStructure (extend y (fun j=>x j i)) (bEmbed p)):=
          fun hall=>hi ((all_sem standardStructure _ t p).mpr hall)
        obtain ⟨a,ha⟩:=not_forall.mp hh
        refine ⟨a,?_,?_⟩
        · by_contra hn;exact ha (fun h=>(hn h).elim)
        · intro hp;exact ha (fun _=>hp)
      obtain ⟨y,hy⟩:=(eventually_exists_choice _).mp he
      have hyr:Retained y:=retained_down (term_good t x hx) (hy.mono fun i hi=>by rw [←standard_value];exact hi.1)
      have hb:=(bound_los x hx t y hyr).mpr (hy.mono fun _ hi=>hi.1)
      have hh:=(all_sem cutStructure _ t p).mp h (ofRetained y hyr) hb
      rw [extend_tenv] at hh
      have ht:=(bounded_los p _ _).mp hh
      exact Filter.eventually_const.mp ((ht.and hy).mono fun i hi=>hi.2.2 (by simpa only [BinaryPVOpenInduction.push_at] using hi.1))
    · intro h
      apply (all_sem cutStructure _ t p).mpr
      intro Y hY
      let y:=rep Y.val
      have hy:Retained y:=retained_rep Y
      have he:Y=ofRetained y hy:=Subtype.ext (rep_exact _).symm
      rw [he] at hY ⊢
      have hb:=(bound_los x hx t y hy).mp hY
      rw [extend_tenv]
      exact (bounded_los p _ _).mpr ((h.and hb).mono fun i hi=>by
        simpa only [BinaryPVOpenInduction.push_at] using (all_sem standardStructure _ t p).mp hi.1 (y i) hi.2)

#print axioms some_sem
#print axioms all_sem
#print axioms bound_los
#print axioms extend_tenv
#print axioms bounded_los
end
end ATG.BinaryPVBoundedInduction
