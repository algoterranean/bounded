import GrammarClosedTree
import PaperIPumpingPower1072

/-! Literal full and once-pumped old-language sentences for the actual
marked-word and seven-field parse-tree representation. Factor parameters
are lengths; equality checks every copy at its actual bit offset. -/
namespace ATG.PaperIPumpingLiteral1072
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATG.GrammarClosed ATG.GrammarClosedTree ATG.GrammarTreeBundle
open ATG.GrammarParseFormula

def treeMapN (n g : Nat) : NSub := fun i=>if i≤4 then .var (g+i) else .var n
def treeMapS (r g : Nat) : SSub := fun i=>if i≤4 then g+i else if i=5 then r else r+1
def parseAt (n g r s : Nat) : Formula := subBound (treeMapN n g) (treeMapS r s) tree

def markAt (n r : Nat) : Formula :=
  .and (.eq (.length r) (.add (.var n) .one)) (.bit (.var n) r)

/-- After choosing five factor lengths in order u,v,x,y,z, the reverse
de Bruijn positions are z,y,x,v,u,n,p. -/
def factor : Formula :=
  let z:=free 0; let y:=free 1; let x:=free 2; let v:=free 3
  let u:=free 4; let n:=free 5; let p:=free 6
  (conj [eq (add (add (add (add u v) x) y) z) n,
    lt (lit 0) (add v y),le (add (add v x) y) p]) 0

/-- At the innermost body: m,k,z,y,x,v,u,n,p; P',F',P,F,D,... .
The raw word F' is exactly uv^kxy^kz. -/
def repetition : Formula :=
  let m:=free 0; let k:=free 1; let z:=free 2; let y:=free 3
  let x:=free 4; let v:=free 5; let u:=free 6
  let first:=add u v
  let middle:=add first x
  let last:=add middle y
  let firstK:=add u (mul k v)
  let middleK:=add firstK x
  let lastK:=add middleK (mul k y)
  (conj [
    eq m (add lastK z),
    allLt u (fun i=>iff (bit i 1) (bit i 3)),
    allLt k (fun j=>allLt v (fun i=>iff (bit (add (add u (mul j v)) i) 1) (bit (add u i) 3))),
    allLt x (fun i=>iff (bit (add firstK i) 1) (bit (add first i) 3)),
    allLt k (fun j=>allLt y (fun i=>iff (bit (add (add middleK (mul j y)) i) 1) (bit (add middle i) 3))),
    allLt z (fun i=>iff (bit (add lastK i) 1) (bit (add last i) 3))]) 0

def pumpBody : FullFormula := .someN (.someS (.someS
  (.and (.bounded (markAt 0 1)) (.and (.bounded repetition) (.bounded (parseAt 0 9 0 4))))))

def repetitions (full : Bool) : FullFormula :=
  .allN (if full then pumpBody else
    .implies (.bounded (.eq (.var 0) (.add .one .one))) pumpBody)

def Pump (full : Bool) : FullFormula :=
  allNum 5 (allStr 5 (.implies (.bounded validAt) (.someN
    (.and (.bounded (.le .one (.var 0)))
      (.allN (.allS (.allS (.implies
        (.and (.bounded (.le (.var 1) (.var 0))) (.and (.bounded (markAt 0 1)) (.bounded (parseAt 0 2 0 2))))
        (someNum 5 (.and (.bounded factor) (repetitions full)))))))))))

def Once : FullFormula := Pump false
def Full : FullFormula := Pump true

theorem parseAt_eval (M : Model) (ns : NEnv M) (ss : SEnv M) (n g r s : Nat) :
    Eval M ns ss (parseAt n g r s) ↔
      Eval M (N M (ns g) (ns (g+1)) (ns (g+2)) (ns (g+3)) (ns (g+4)) (ns n))
        (S M (ss s) (ss (s+1)) (ss (s+2)) (ss (s+3)) (ss (s+4)) (ss r) (ss (r+1))) tree := by
  rw [parseAt,eval_subBound]
  have hn : subNEnv M ns ss (treeMapN n g) =
      N M (ns g) (ns (g+1)) (ns (g+2)) (ns (g+3)) (ns (g+4)) (ns n) := by
    funext i
    by_cases hi : i≤4
    · have h : i=0∨i=1∨i=2∨i=3∨i=4 := by omega
      rcases h with rfl|rfl|rfl|rfl|rfl <;> rfl
    · have h0 : i≠0 := by omega
      have h1 : i≠1 := by omega
      have h2 : i≠2 := by omega
      have h3 : i≠3 := by omega
      have h4 : i≠4 := by omega
      simp [subNEnv,treeMapN,N,hi,h0,h1,h2,h3,h4,evalTerm]
  have hs : subSEnv M ss (treeMapS r s) =
      S M (ss s) (ss (s+1)) (ss (s+2)) (ss (s+3)) (ss (s+4)) (ss r) (ss (r+1)) := by
    funext i
    by_cases hi : i≤4
    · have h : i=0∨i=1∨i=2∨i=3∨i=4 := by omega
      rcases h with rfl|rfl|rfl|rfl|rfl <;> rfl
    · have h0 : i≠0 := by omega
      have h1 : i≠1 := by omega
      have h2 : i≠2 := by omega
      have h3 : i≠3 := by omega
      have h4 : i≠4 := by omega
      by_cases h5 : i=5 <;> simp [subSEnv,treeMapS,S,hi,h0,h1,h2,h3,h4,h5]
  rw [hn,hs]

theorem markAt_eval (M : Model) (ns : NEnv M) (ss : SEnv M) (n r : Nat) :
    Eval M ns ss (markAt n r) ↔ Marked M (ns n) (ss r) := by
  rfl

-- The full formula literally implies the once version, in all models
-- without assumptions on the arithmetic structure.
theorem full_implies_once (M : Model) (ns : NEnv M) (ss : SEnv M) :
    Holds M ns ss Full → Holds M ns ss Once := by
  simp only [Full,Once,Pump,allNum,allStr,someNum,Holds,repetitions,if_true,if_false,Bool.false_eq_true]
  intro H z e m w q B T W G D hv
  obtain ⟨p,hp,H⟩ := H z e m w q B T W G D hv
  refine ⟨p,hp,?_⟩
  intro n F P h
  obtain ⟨u,v,x,y,z,hf,hk⟩ := H n F P h
  exact ⟨u,v,x,y,z,hf,fun k _=>hk k⟩

def Factor (M : Model) (n p u v x y z : M.Num) : Prop :=
  M.add (M.add (M.add (M.add u v) x) y) z=n ∧
  ATGPaperIIIV0Arith.strict M M.zero (M.add v y) ∧ M.le (M.add (M.add v x) y) p

def RepLength (M : Model) (k u v x y z : M.Num) : M.Num :=
  M.add (M.add (M.add (M.add u (M.mul k v)) x) (M.mul k y)) z

def Repeat (M : Model) (m k u v x y z : M.Num) (F F' : M.Str) : Prop :=
  let first := M.add u v
  let middle := M.add first x
  let last := M.add middle y
  let firstK := M.add u (M.mul k v)
  let middleK := M.add firstK x
  let lastK := M.add middleK (M.mul k y)
  m=RepLength M k u v x y z ∧
  (∀ i, ATGPaperIIIV0Arith.strict M i u → (M.bit i F' ↔ M.bit i F)) ∧
  (∀ j, ATGPaperIIIV0Arith.strict M j k → ∀ i,ATGPaperIIIV0Arith.strict M i v →
    (M.bit (M.add (M.add u (M.mul j v)) i) F' ↔ M.bit (M.add u i) F)) ∧
  (∀ i,ATGPaperIIIV0Arith.strict M i x → (M.bit (M.add firstK i) F' ↔ M.bit (M.add first i) F)) ∧
  (∀ j,ATGPaperIIIV0Arith.strict M j k → ∀ i,ATGPaperIIIV0Arith.strict M i y →
    (M.bit (M.add (M.add middleK (M.mul j y)) i) F' ↔ M.bit (M.add middle i) F)) ∧
  (∀ i,ATGPaperIIIV0Arith.strict M i z → (M.bit (M.add lastK i) F' ↔ M.bit (M.add last i) F))

theorem factor_eval (M : Model) (ns : NEnv M) (ss : SEnv M) :
    Eval M ns ss factor ↔ Factor M (ns 5) (ns 6) (ns 4) (ns 3) (ns 2) (ns 1) (ns 0) := by
  simp [factor,Factor,conj,GrammarParseFormula.and,eq,lt,le,add,lit,num,free,V0.lt,Eval,evalTerm,
    ATGPaperIIIV0Arith.strict]

theorem repetition_eval (M : Model) (ns : NEnv M) (ss : SEnv M) :
    Eval M ns ss repetition ↔ Repeat M (ns 0) (ns 1) (ns 6) (ns 5) (ns 4) (ns 3) (ns 2) (ss 3) (ss 1) := by
  simp only [repetition,Repeat,RepLength,conj,GrammarParseFormula.and,eq,lt,le,add,mul,bit,iff,imp,allLt,all,
    lit,num,free,V0.lt,V0.iffB,Eval,evalTerm,push,ATGPaperIIIV0Arith.strict]
  simp only [Nat.zero_add,and_true]
  constructor
  · rintro ⟨he,h1,h2,h3,h4,h5⟩
    exact ⟨he,fun i hi=>⟨(h1 i hi.1 hi).1,(h1 i hi.1 hi).2⟩,
      fun j hj i hi=>⟨(h2 j hj.1 hj i hi.1 hi).1,(h2 j hj.1 hj i hi.1 hi).2⟩,
      fun i hi=>⟨(h3 i hi.1 hi).1,(h3 i hi.1 hi).2⟩,
      fun j hj i hi=>⟨(h4 j hj.1 hj i hi.1 hi).1,(h4 j hj.1 hj i hi.1 hi).2⟩,
      fun i hi=>⟨(h5 i hi.1 hi).1,(h5 i hi.1 hi).2⟩⟩
  · rintro ⟨he,h1,h2,h3,h4,h5⟩
    exact ⟨he,fun i hi hj=>⟨(h1 i hj).1,(h1 i hj).2⟩,
      fun j hj hj0 i hi hi0=>⟨(h2 j hj0 i hi0).1,(h2 j hj0 i hi0).2⟩,
      fun i hi hj=>⟨(h3 i hj).1,(h3 i hj).2⟩,
      fun j hj hj0 i hi hi0=>⟨(h4 j hj0 i hi0).1,(h4 j hj0 i hi0).2⟩,
      fun i hi hj=>⟨(h5 i hj).1,(h5 i hj).2⟩⟩

def PumpProp (M : Model) (full : Bool) : Prop :=
  ∀ q w m e z : M.Num,∀ D G W T B : M.Str,
    Valid M q w m e z D G W T B → ∃ p,M.le M.one p ∧
      ∀ n F P, M.le p n ∧ Marked M n F ∧
        Eval M (N M q w m e z n) (S M D G W T B P F) tree →
        ∃ u v x y z',Factor M n p u v x y z' ∧
          ∀ k, (full=true ∨ k=M.add M.one M.one) →
            ∃ m' F' P', Marked M m' F' ∧ Repeat M m' k u v x y z' F F' ∧
              Eval M (N M q w m e z m') (S M D G W T B P' F') tree

theorem Pump_semantics (M : Model) (ns : NEnv M) (ss : SEnv M) (full : Bool) :
    Holds M ns ss (Pump full) ↔ PumpProp M full := by
  cases full <;>
    simp only [Pump,PumpProp,allNum,allStr,someNum,Holds,repetitions,
      pumpBody,if_true,if_false,Bool.false_eq_true,false_or,true_or,true_implies,
      markAt_eval,parseAt_eval,factor_eval,repetition_eval,Eval,evalTerm,push]
  all_goals
    constructor
    · intro H q w m e z D G W T B hv
      exact H z e m w q B T W G D ((validAt_eval M q w m e z D G W T B ns ss).mpr hv)
    · intro H z e m w q B T W G D hv
      exact H q w m e z D G W T B ((validAt_eval M q w m e z D G W T B ns ss).mp hv)

#print axioms parseAt_eval
#print axioms markAt_eval
#print axioms full_implies_once
#print axioms factor_eval
#print axioms repetition_eval
#print axioms Pump_semantics
end ATG.PaperIPumpingLiteral1072
