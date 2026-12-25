import PaperIVSeries1083GateHalf
import Mathlib.Data.Nat.Size
namespace ATG.PaperIVSeries1083.Gate
open ATG.TwoSorted ATG.TwoSorted.FullFormula PaperI.NativeFormula
open ATG.PaperIVSeries1082.Word
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000

theorem eval_numer (n : NEnv listModel) (S : SEnv listModel) (v d : Nat) :
    ev n S (numer v) d = v := by
  induction v with
  | zero => rfl
  | succ v ih =>
    change ev n S (numer v) d + 1 = v + 1
    rw [ih]

theorem eval_const_fold (n : NEnv listModel) (S : SEnv listModel) (v : Nat)
    (j : E) (d : Nat) (L : List Nat) :
    Eval listModel n S
      ((L.foldr (fun i p=>if v.testBit i then or (eq j (numer i)) p else p)
        (fun _=>.falsum)) d) ↔
        ev n S j d ∈ L ∧ v.testBit (ev n S j d)=true := by
  induction L with
  | nil => simp [Eval]
  | cons i L ih =>
    simp only [List.foldr_cons]
    by_cases h : v.testBit i = true
    · simp only [h,if_true,PaperI.NativeFormula.or,PaperI.NativeFormula.eq,Eval, List.mem_cons]
      change (ev n S j d = ev n S (numer i) d ∨ _) ↔ _
      rw [eval_numer,ih]
      constructor
      · rintro (e|e)
        · exact ⟨Or.inl e,e ▸ h⟩
        · exact ⟨Or.inr e.1,e.2⟩
      · rintro ⟨e,hb⟩
        exact e.elim Or.inl (fun e=>Or.inr ⟨e,hb⟩)
    · simp only [h, Bool.false_eq_true, if_false,ih,List.mem_cons]
      constructor
      · rintro ⟨e,hb⟩; exact ⟨Or.inr e,hb⟩
      · rintro ⟨e,hb⟩
        rcases e with e|e
        · exact False.elim (h (e ▸ hb))
        · exact ⟨e,hb⟩

theorem eval_constBit (n : NEnv listModel) (S : SEnv listModel) (v : Nat)
    (j : E) (d : Nat) :
    Eval listModel n S (constBit v j d) ↔ v.testBit (ev n S j d)=true := by
  rw [constBit,eval_const_fold,List.mem_range]
  constructor
  · exact And.right
  · intro h
    refine ⟨?_,h⟩
    by_contra hn
    have ht : v.testBit (ev n S j d)=false :=
      Nat.testBit_eq_false_of_lt ((Nat.lt_size_self v).trans_le
        (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [ht] at h

theorem eval_opConst (n : NEnv listModel) (S : SEnv listModel) (k x : E)
    (v d : Nat) (hv : v < 2^(2*ev n S k d)) :
    Eval listModel n S (opConst k x v d) ↔ val (ev n S k d) (S 0) (ev n S x d)=v := by
  rw [opConst,sub2,eval_subBound]
  let K:=ev n S k d
  let X:=ev n S x d
  simp only [constBase,all,Eval,iff,imp,PaperI.NativeFormula.and,PaperI.NativeFormula.not,
    lt,le,eq,bitF,bit,twice,add,mul,succ,one,free,evalTerm,subNEnv,subSEnv,listModel,push]
  change (∀ j≤K+K, (j≤K+K ∧ j≠K+K) →
    ((readRow (K+K) X (S 0) j=true →
      Eval listModel (push j (subNEnv listModel n S (fun i=>(if i=0 then k else x) d)))
        (S ∘ id) (constBit v (fun e=>.var (e-1)) 1)) ∧
      (Eval listModel (push j (subNEnv listModel n S (fun i=>(if i=0 then k else x) d)))
        (S ∘ id) (constBit v (fun e=>.var (e-1)) 1) →
      readRow (K+K) X (S 0) j=true))) ↔ val K (S 0) X=v
  simp only [eval_constBit]
  change (∀ j≤K+K, (j≤K+K ∧ j≠K+K) →
    ((readRow (K+K) X (S 0) j=true → v.testBit j=true) ∧
     (v.testBit j=true → readRow (K+K) X (S 0) j=true))) ↔ val K (S 0) X=v
  rw [show K+K=2*K by omega]
  have hw : val K (S 0) X=v ↔ value (2*K) (readRow (2*K) X (S 0))=value (2*K) (fun j=>v.testBit j) := by
    rw [value_word (2*K) v hv]
    rfl
  rw [hw,value_bits_injective]
  constructor
  · intro h j hj
    exact (bool_eq_iff _ _).mp ⟨(h j hj.le ⟨hj.le,hj.ne⟩).1,(h j hj.le ⟨hj.le,hj.ne⟩).2⟩
  · intro h j hj hp
    have e := h j (by omega)
    simp [e]
#print axioms eval_numer
#print axioms eval_const_fold
#print axioms eval_constBit
#print axioms eval_opConst
end ATG.PaperIVSeries1083.Gate
