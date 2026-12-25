import LiteralFOLTermRealize

namespace ATG.LiteralFOL
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.GuardedResourcePrograms FirstOrder FirstOrder.Language
open FirstOrder.Language.Structure
open scoped FirstOrder
noncomputable section

variable {M : Model.{0,0}} {V : Type} [lang.Structure V] (I : SortedInterp M V)

theorem boundTrans_realize {α : Type} (p : ATG.TwoSorted.Formula)
    {n kn ks : Nat} (N S : Maps α n) (v : α→V) (xs : Fin n→V)
    (ne : NEnv M) (se : SEnv M)
    (hN : MapOK I.num ne N v xs kn) (hS : MapOK I.str se S v xs ks)
    (hp : formulaScoped kn ks p) :
    (boundTrans p N S).Realize v xs ↔ Eval M ne se p := by
  induction p generalizing n kn ks v ne se with
  | falsum=>simp [boundTrans,Eval]
  | truth=>simp [boundTrans,Eval]
  | eq a b=>
    simp only [boundTrans,BoundedFormula.Realize,Eval]
    rw [termTrans_realize I a N S v xs ne se hN hS hp.1,
      termTrans_realize I b N S v xs ne se hN hS hp.2]
    exact I.num_inj.eq_iff
  | strEq i j=>
    simp only [boundTrans,BoundedFormula.Realize,Eval]
    rw [hS i hp.1,hS j hp.2]
    exact I.str_inj.eq_iff
  | le a b=>
    simp only [boundTrans,relTwo_realize,Eval]
    rw [termTrans_realize I a N S v xs ne se hN hS hp.1,
      termTrans_realize I b N S v xs ne se hN hS hp.2,I.le_val]
  | bit a j=>
    simp only [boundTrans,relTwo_realize,Eval]
    rw [termTrans_realize I a N S v xs ne se hN hS hp.1,hS j hp.2,I.bit_val]
  | not p ih=>simpa only [boundTrans,BoundedFormula.realize_not,Eval] using not_congr (ih N S v xs ne se hN hS hp)
  | and p q ihp ihq=>
    simpa only [boundTrans,BoundedFormula.realize_inf,Eval] using and_congr (ihp N S v xs ne se hN hS hp.1) (ihq N S v xs ne se hN hS hp.2)
  | or p q ihp ihq=>
    simpa only [boundTrans,BoundedFormula.realize_sup,Eval] using or_congr (ihp N S v xs ne se hN hS hp.1) (ihq N S v xs ne se hN hS hp.2)
  | implies p q ihp ihq=>
    simpa only [boundTrans,BoundedFormula.realize_imp,Eval] using imp_congr (ihp N S v xs ne se hN hS hp.1) (ihq N S v xs ne se hN hS hp.2)
  | allLE t p ih=>
    simp only [boundTrans,BoundedFormula.realize_all,BoundedFormula.realize_imp,BoundedFormula.realize_inf,
      numTag_realize I,relTwo_realize,lastTerm_realize,liftTerm_realize,Eval]
    rw [termTrans_realize I t N S v xs ne se hN hS hp.1]
    constructor
    · intro H a ha
      have h := H (I.num a) ⟨⟨a,rfl⟩,(I.le_val _ _).mpr ha⟩
      exact (ih (pushMap N) (liftMap S) v (Fin.snoc xs (I.num a)) (push a ne) se
        (hN.push a) (hS.lift (I.num a)) hp.2).mp h
    · rintro H _ ⟨⟨a,rfl⟩,ha⟩
      exact (ih (pushMap N) (liftMap S) v (Fin.snoc xs (I.num a)) (push a ne) se
        (hN.push a) (hS.lift (I.num a)) hp.2).mpr (H a ((I.le_val _ _).mp ha))
  | someLE t p ih=>
    simp only [boundTrans,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
      numTag_realize I,relTwo_realize,lastTerm_realize,liftTerm_realize,Eval]
    rw [termTrans_realize I t N S v xs ne se hN hS hp.1]
    constructor
    · rintro ⟨_,⟨⟨a,rfl⟩,ha⟩,h⟩
      exact ⟨a,(I.le_val _ _).mp ha,(ih (pushMap N) (liftMap S) v (Fin.snoc xs (I.num a)) (push a ne) se
        (hN.push a) (hS.lift (I.num a)) hp.2).mp h⟩
    · rintro ⟨a,ha,h⟩
      exact ⟨I.num a,⟨⟨a,rfl⟩,(I.le_val _ _).mpr ha⟩,
        (ih (pushMap N) (liftMap S) v (Fin.snoc xs (I.num a)) (push a ne) se
        (hN.push a) (hS.lift (I.num a)) hp.2).mpr h⟩

theorem fullTrans_realize {α : Type} (p : FullFormula) {n kn ks : Nat}
    (N S : Maps α n) (v : α→V) (xs : Fin n→V)
    (ne : NEnv M) (se : SEnv M)
    (hN : MapOK I.num ne N v xs kn) (hS : MapOK I.str se S v xs ks)
    (hp : fullScoped kn ks p) :
    (fullTrans p N S).Realize v xs ↔ Holds M ne se p := by
  induction p generalizing n kn ks v ne se with
  | bounded p=>exact boundTrans_realize I p N S v xs ne se hN hS hp
  | falsum=>simp [fullTrans,Holds]
  | truth=>simp [fullTrans,Holds]
  | not p ih=>simpa only [fullTrans,BoundedFormula.realize_not,Holds] using not_congr (ih N S v xs ne se hN hS hp)
  | and p q ihp ihq=>
    simpa only [fullTrans,BoundedFormula.realize_inf,Holds] using and_congr (ihp N S v xs ne se hN hS hp.1) (ihq N S v xs ne se hN hS hp.2)
  | or p q ihp ihq=>
    simpa only [fullTrans,BoundedFormula.realize_sup,Holds] using or_congr (ihp N S v xs ne se hN hS hp.1) (ihq N S v xs ne se hN hS hp.2)
  | implies p q ihp ihq=>
    simpa only [fullTrans,BoundedFormula.realize_imp,Holds] using imp_congr (ihp N S v xs ne se hN hS hp.1) (ihq N S v xs ne se hN hS hp.2)
  | allN p ih=>
    simp only [fullTrans,BoundedFormula.realize_all,BoundedFormula.realize_imp,numTag_realize I,Holds]
    constructor
    · intro H a
      exact (ih (pushMap N) (liftMap S) v (Fin.snoc xs (I.num a)) (push a ne) se
        (hN.push a) (hS.lift (I.num a)) hp).mp (H _ ⟨a,rfl⟩)
    · rintro H _ ⟨a,rfl⟩
      exact (ih (pushMap N) (liftMap S) v (Fin.snoc xs (I.num a)) (push a ne) se
        (hN.push a) (hS.lift (I.num a)) hp).mpr (H _)
  | someN p ih=>
    simp only [fullTrans,BoundedFormula.realize_ex,BoundedFormula.realize_inf,numTag_realize I,Holds]
    constructor
    · rintro ⟨_,⟨a,rfl⟩,h⟩
      exact ⟨a,(ih (pushMap N) (liftMap S) v (Fin.snoc xs (I.num a)) (push a ne) se
        (hN.push a) (hS.lift (I.num a)) hp).mp h⟩
    · rintro ⟨a,h⟩
      exact ⟨I.num a,⟨a,rfl⟩,(ih (pushMap N) (liftMap S) v (Fin.snoc xs (I.num a)) (push a ne) se
        (hN.push a) (hS.lift (I.num a)) hp).mpr h⟩
  | allS p ih=>
    simp only [fullTrans,BoundedFormula.realize_all,BoundedFormula.realize_imp,strTag_realize I,Holds]
    constructor
    · intro H a
      exact (ih (liftMap N) (pushMap S) v (Fin.snoc xs (I.str a)) ne (push a se)
        (hN.lift (I.str a)) (hS.push a) hp).mp (H _ ⟨a,rfl⟩)
    · rintro H _ ⟨a,rfl⟩
      exact (ih (liftMap N) (pushMap S) v (Fin.snoc xs (I.str a)) ne (push a se)
        (hN.lift (I.str a)) (hS.push a) hp).mpr (H _)
  | someS p ih=>
    simp only [fullTrans,BoundedFormula.realize_ex,BoundedFormula.realize_inf,strTag_realize I,Holds]
    constructor
    · rintro ⟨_,⟨a,rfl⟩,h⟩
      exact ⟨a,(ih (liftMap N) (pushMap S) v (Fin.snoc xs (I.str a)) ne (push a se)
        (hN.lift (I.str a)) (hS.push a) hp).mp h⟩
    · rintro ⟨a,h⟩
      exact ⟨I.str a,⟨a,rfl⟩,(ih (liftMap N) (pushMap S) v (Fin.snoc xs (I.str a)) ne (push a se)
        (hN.lift (I.str a)) (hS.push a) hp).mpr h⟩

/-- For a genuinely closed source formula the dummy maps are never used
    at a free index. This yields an actual ordinary Mathlib sentence. -/
def translateSentence (p : FullFormula) : lang.Sentence :=
  fullTrans p (fun _=>constTerm Func.zero) (fun _=>constTerm Func.zero)

include I in
theorem sentence_realize (p : FullFormula) (hp : fullScoped 0 0 p)
    (ne : NEnv M) (se : SEnv M) :
    (translateSentence p).Realize V ↔ Holds M ne se p := by
  change (fullTrans p (fun _=>constTerm Func.zero) (fun _=>constTerm Func.zero) : MF Empty 0).Realize (default : Empty→V) (default : Fin 0→V) ↔ _
  exact fullTrans_realize I p _ _ default default ne se (by intro j hj; omega) (by intro j hj; omega) hp

#print axioms boundTrans_realize
#print axioms fullTrans_realize
#print axioms sentence_realize
end
end ATG.LiteralFOL
