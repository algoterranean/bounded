import PaperIVBalancedBlockExtract1084

/-! Literal low-to-high unsigned strict comparator allocation in bare
V0. A four-gate mux per bit overwrites the lower-order comparison only
if the current and candidate bits differ. Actual selector table is
input string 4. The first and final boundary states are forced zero. -/
namespace ATG.PaperIVBalanced1085
open ATG.TwoSorted FullFormula
open PaperI.NativeFormula ATGPaperIIIModEntail ATGPaperIIIModSyntax
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open PaperIVBalanced1079 PaperIVBalanced1081 PaperIVBalanced1082 PaperIVBalanced1083 PaperIVBalanced1084

def aux (rp i j:E) : E := add (dim rp) (add (mul i (numeral 4)) j)
def auxM (M:Model) (rp i j:M.Num) := M.add (suc M rp) (M.add (M.mul i (nv M 4)) j)
def cmpMax (rp w:E) : E := aux rp w zero
def cmpMaxM (M:Model) (rp w:M.Num) := auxM M rp w M.zero
def cmpFinal (m w:E) : E := add (succ m) (mul w (numeral 4))
def cmpFinalM (M:Model) (m w:M.Num) := M.add (suc M m) (M.mul w (nv M 4))
def cmpCount (m w:E) : E := succ (cmpFinal m w)
def cmpCountM (M:Model) (m w:M.Num) := suc M (cmpFinalM M m w)
def cmpRow (m i l:E) : E := add (succ m) (add (mul i (numeral 4)) l)
def cmpRowM (M:Model) (m i l:M.Num) := M.add (suc M m) (M.add (M.mul i (nv M 4)) l)

def costBitP (r i g a:E):P := existsN r fun v=>and (table r i v 4) (eq a (blockWire r g v))
def CostBit (M:Model) (r i g a:M.Num) (s:SEnv M) : Prop :=
  ∃ v,M.le v r ∧ tableM M r i v (s 4) ∧ a=blockWireM M r g v

def cmpRecipe (rp r i l a:E) (j:Nat) : P :=
  if j=0 then
    or (and (eq l zero) (costBitP r i (numeral 2) a))
      (or (and (eq l one) (costBitP r i one a))
        (or (and (eq l (numeral 2)) (eq a (aux rp i one)))
          (and (eq l (numeral 3)) (eq a (aux rp i zero)))))
  else if j=1 then
    or (and (eq l zero) (costBitP r i one a))
      (or (and (eq l one) (eq a (aux rp i zero)))
        (or (and (eq l (numeral 2)) (eq a (aux rp i (numeral 2))))
          (and (eq l (numeral 3)) (eq a (aux rp i (numeral 3))))))
  else
    or (and (eq l zero) (eq a (aux rp i one)))
      (or (and (eq l one) (eq a (aux rp i (numeral 2))))
        (or (and (eq l (numeral 2)) (eq a (aux rp i (numeral 3))))
          (and (eq l (numeral 3)) (eq a (aux rp (succ i) zero)))))

def CmpRecipe (M:Model) (rp r i l a:M.Num) (j:Nat) (s:SEnv M) : Prop :=
  if j=0 then
    (l=M.zero ∧ CostBit M r i (nv M 2) a s) ∨
    (l=M.one ∧ CostBit M r i M.one a s) ∨
    (l=nv M 2 ∧ a=auxM M rp i M.one) ∨
    (l=nv M 3 ∧ a=auxM M rp i M.zero)
  else if j=1 then
    (l=M.zero ∧ CostBit M r i M.one a s) ∨
    (l=M.one ∧ a=auxM M rp i M.zero) ∨
    (l=nv M 2 ∧ a=auxM M rp i (nv M 2)) ∨
    (l=nv M 3 ∧ a=auxM M rp i (nv M 3))
  else
    (l=M.zero ∧ a=auxM M rp i M.one) ∨
    (l=M.one ∧ a=auxM M rp i (nv M 2)) ∨
    (l=nv M 2 ∧ a=auxM M rp i (nv M 3)) ∨
    (l=nv M 3 ∧ a=auxM M rp (suc M i) M.zero)

def cmpBit (u rp r m w:E) (j:Nat) : P :=
  let R:=cmpMax rp w
  or (existsN m fun k=>and (lt k m) (existsN rp fun a=>
      and (table rp k a j) (eq u (index R k a))))
    (or (eq u (index R m (aux rp zero zero)))
      (or (eq u (index R (cmpFinal m w) (aux rp w zero)))
        (existsN w fun i=>and (lt i w) (existsN (numeral 3) fun l=>existsN R fun a=>
          and (eq u (index R (cmpRow m i l) a)) (cmpRecipe rp r i l a j)))))
def cmpTagBit (u m w:E) : P :=
  or (and (lt u m) (bit u 3))
    (existsN w fun i=>and (lt i w) (eq u (cmpRow m i (numeral 2))))

def CmpBit (M:Model) (rp r m w u:M.Num) (j:Nat) (s:SEnv M) : Prop :=
  (∃ k,M.le k m ∧ strict M k m ∧ ∃ a,M.le a rp ∧ tableM M rp k a (s j) ∧
      u=indexM M (cmpMaxM M rp w) k a) ∨
    u=indexM M (cmpMaxM M rp w) m (auxM M rp M.zero M.zero) ∨
    u=indexM M (cmpMaxM M rp w) (cmpFinalM M m w) (auxM M rp w M.zero) ∨
    ∃ i,M.le i w ∧ strict M i w ∧ ∃ l,M.le l (nv M 3) ∧ ∃ a,M.le a (cmpMaxM M rp w) ∧
      u=indexM M (cmpMaxM M rp w) (cmpRowM M m i l) a ∧ CmpRecipe M rp r i l a j s
def CmpTag (M:Model) (m w k:M.Num) (s:SEnv M) : Prop :=
  (strict M k m ∧ M.bit k (s 3)) ∨ ∃ i,M.le i w ∧ strict M i w ∧ k=cmpRowM M m i (nv M 2)

def CmpEmit (M:Model) (rp r m w:M.Num) (s q:SEnv M) : Prop :=
  (∀ j,j<3→∀ u,strict M u (M.mul (cmpCountM M m w) (suc M (cmpMaxM M rp w)))→
    (M.bit u (q j) ↔ CmpBit M rp r m w u j s)) ∧
  (∀ k,strict M k (cmpCountM M m w)→ (M.bit k (q 3) ↔ CmpTag M m w k s))

theorem cmp_bit_semantics (M:Model) (n:NEnv M) (s:SEnv M) (j:Nat) :
    Eval M n s ((cmpBit (free 0) (free 1) (free 2) (free 3) (free 4) j) 0) ↔
      CmpBit M (n 1) (n 2) (n 3) (n 4) (n 0) j s := by
  by_cases hj:j=0 <;> by_cases hj1:j=1 <;>
    simp [hj,hj1,cmpBit,CmpBit,cmpRecipe,CmpRecipe,costBitP,CostBit,cmpMax,cmpMaxM,cmpRow,cmpRowM,
      cmpFinal,cmpFinalM,aux,auxM,blockPos,blockPosM,blockWire,blockWireM,table,tableM,index,indexM,dim,
      strict,existsN,free,bit,eq,le,lt,PaperI.NativeFormula.and,PaperI.NativeFormula.or,add,mul,zero,one,
      succ,numeral,Eval,evalTerm,push,evalNatTerm_generic,suc,nv]

theorem cmp_tag_semantics (M:Model) (n:NEnv M) (s:SEnv M) :
    Eval M n s ((cmpTagBit (free 0) (free 1) (free 2)) 0) ↔ CmpTag M (n 1) (n 2) (n 0) s := by
  simp [cmpTagBit,CmpTag,cmpRow,cmpRowM,strict,existsN,free,bit,eq,le,lt,
    PaperI.NativeFormula.and,PaperI.NativeFormula.or,add,mul,zero,one,succ,numeral,Eval,evalTerm,push,
    evalNatTerm_generic,suc,nv]

theorem cmp_tables_exist (M:Model) (HV:Satisfies M V0.Axiom) (rp r m w:M.Num) (s:SEnv M) :
    ∃ q,CmpEmit M rp r m w s q := by
  let n:NEnv M:=fun j=>if j=0 then rp else if j=1 then r else if j=2 then m else w
  let b:=M.mul (cmpCountM M m w) (suc M (cmpMaxM M rp w))
  have make (j:Nat) : ∃ X:M.Str,∀ u,strict M u b→(M.bit u X ↔ CmpBit M rp r m w u j s) := by
    obtain ⟨X,_,h⟩:=comprehension_of_satisfies M HV
      ((cmpBit (free 0) (free 1) (free 2) (free 3) (free 4) j) 0) n s b
    exact ⟨X,fun u hu=>(h u hu).trans (cmp_bit_semantics M (push u n) s j)⟩
  obtain ⟨A,hA⟩:=make 0
  obtain ⟨B,hB⟩:=make 1
  obtain ⟨C,hC⟩:=make 2
  let n':NEnv M:=fun j=>if j=0 then m else w
  obtain ⟨D,_,hD⟩:=comprehension_of_satisfies M HV ((cmpTagBit (free 0) (free 1) (free 2)) 0)
    n' s (cmpCountM M m w)
  refine ⟨fun j=>if j=0 then A else if j=1 then B else if j=2 then C else D,?_,?_⟩
  · intro j hj u hu
    have h:j=0 ∨ j=1 ∨ j=2 := by omega
    rcases h with rfl|rfl|rfl
    · exact hA u hu
    · exact hB u hu
    · exact hC u hu
  · intro k hk
    exact (hD k hk).trans (cmp_tag_semantics M (push k n') s)

end ATG.PaperIVBalanced1085
