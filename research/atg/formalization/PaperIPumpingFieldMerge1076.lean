import PaperIPumpingCopyOriginUnique1075
import PaperIPumpingLargerFields1075

/-! Actual bounded physical seven-field merge of the dense copied
parse. Label and branch tag are read from the unique old origin;
new interval endpoints and parent/child indexes come from the
represented span/link field tables. The old cap guard is essential:
out-of-cap old row bits cannot be smuggled into the new larger record. -/
namespace ATG.PaperIPumpingFieldMerge1076
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.GrammarParseFormula
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIIModEntail ATGPaperIIICNBarePow
open ATG.GuardedResourcePrograms ATG.PaperIPumpingModelParse1073 ATG.PaperIPumpingLarger1075
open ATG.PaperIPumpingSpan1073 ATG.PaperIPumpingCopyRank1075 ATG.PaperIPumpingCopyDense1075
open ATG.PaperIPumpingCopyOrigin1075
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

def OriginTable (M:Model){h:M.Num}(D:Masks M h)(k:M.Num)(O:M.Str):Prop:=
  ∀ t tag j r,M.bit (originIdx M t tag j r) O ↔
    strict M t (copySize M D.out.total D.ctx.total D.inn.total k)∧
    M.le tag (nv M 2)∧M.le j k∧strict M r h∧Origin M D k t tag j r

def OneField (M:Model)(N C:M.Num)(P:M.Str)(f:Nat):Prop:=
  ∀ t,strict M t N→∃ v,M.le v C∧∀ x,M.le x C→(pbit M P t f x↔x=v)

def SpanFields (M:Model)(N C:M.Num)(S:M.Str):Prop:=OneField M N C S 1∧OneField M N C S 2
def LinkFields (M:Model)(N C:M.Num)(L:M.Str):Prop:=OneField M N C L 3∧OneField M N C L 4∧OneField M N C L 5

def CopiedField (M:Model)(h k C0:M.Num)(O P:M.Str)(t f v:M.Num):Prop:=
  M.le v C0∧∃ tag,M.le tag (nv M 2)∧∃ j,M.le j k∧∃ r,strict M r h∧
    M.bit (originIdx M t tag j r) O∧M.bit (idxM M r f v) P

def Merged (M:Model)(h k C0:M.Num)(O P S L:M.Str)(t f v:M.Num):Prop:=
  ((f=nv M 0∨f=nv M 6)∧CopiedField M h k C0 O P t f v)∨
  ((f=nv M 1∨f=nv M 2)∧M.bit (idxM M t f v) S)∨
  ((f=nv M 3∨f=nv M 4∨f=nv M 5)∧M.bit (idxM M t f v) L)

def MergeTable (M:Model)(h k N C C0:M.Num)(O P S L Y:M.Str):Prop:=
  ∀ t f v,M.bit (idxM M t f v) Y↔strict M t N∧M.le f (nv M 6)∧M.le v C∧
    Merged M h k C0 O P S L t f v

/-- Free numbers: address, old row count, repeats, new row count,
new field cap, old field cap. Strings origin, old parse, spans, links. -/
def mergeSelector : Formula :=
  let addr:=free 0;let h:=free 1;let k:=free 2;let N:=free 3;let C:=free 4;let C0:=free 5
  (ex N fun t=>ex (lit 6) fun f=>ex C fun v=>
    conj [lt t N,eq addr (idxE t f v),
      or (conj [or (eq f (lit 0)) (eq f (lit 6)),le v C0,
        ex (lit 2) fun tag=>ex k fun j=>ex h fun r=>
          conj [lt r h,bit (originE t tag j r) 0,bit (idxE r f v) 1]])
        (or (conj [or (eq f (lit 1)) (eq f (lit 2)),bit (idxE t f v) 2])
          (conj [or (eq f (lit 3)) (or (eq f (lit 4)) (eq f (lit 5))),bit (idxE t f v) 3]))]) 0

def mergeN (M:Model)(h k N C C0:M.Num):NEnv M:=fun j=>
  if j=0 then h else if j=1 then k else if j=2 then N else if j=3 then C else C0
def mergeS (M:Model)(O P S L:M.Str):SEnv M:=fun j=>
  if j=0 then O else if j=1 then P else if j=2 then S else L

theorem selector_exact (M:Model)(h k N C C0 z:M.Num)(O P S L:M.Str):
    Eval M (push z (mergeN M h k N C C0)) (mergeS M O P S L) mergeSelector↔
    ∃ t,strict M t N∧∃ f,M.le f (nv M 6)∧∃ v,M.le v C∧
      z=idxM M t f v∧Merged M h k C0 O P S L t f v:=by
  simp only [mergeSelector,ex,conj,lt,le,eq,add,mul,lit,free,bit,GrammarParseFormula.or,
    GrammarParseFormula.and,idxE,idxM,originE,originIdx,pair,pairT_model,numVal_eq,Eval,evalTerm,push,mergeN,mergeS,
    if_true,if_false,Nat.one_ne_zero,show (2:Nat)≠0 by decide,show (2:Nat)≠1 by decide,
    show (3:Nat)≠0 by decide,show (3:Nat)≠1 by decide,show (3:Nat)≠2 by decide,
    show (4:Nat)≠0 by decide,show (4:Nat)≠1 by decide,show (4:Nat)≠2 by decide,show (4:Nat)≠3 by decide,
    strict,Merged,CopiedField,and_true,Nat.zero_add]
  constructor
  · rintro ⟨t,_,f,hf,v,hv,ht,he,hm⟩
    refine ⟨t,ht,f,hf,v,hv,he,?_⟩
    rcases hm with ⟨hf,hC,tag,hTag,j,hj,r,_,hr,hO,hP⟩|hm
    · exact Or.inl ⟨hf,hC,tag,hTag,j,hj,r,hr,hO,hP⟩
    · exact Or.inr hm
  · rintro ⟨t,ht,f,hf,v,hv,he,hm⟩
    refine ⟨t,ht.1,f,hf,v,hv,ht,he,?_⟩
    rcases hm with ⟨hf,hC,tag,hTag,j,hj,r,hr,hO,hP⟩|hm
    · exact Or.inl ⟨hf,hC,tag,hTag,j,hj,r,hr.1,hr,hO,hP⟩
    · exact Or.inr hm

variable {M:Model}(A:BasicFacts M)(HV:Satisfies M V0.Axiom)(ss:SEnv M)
include A HV ss

theorem actual_merge (h k N C C0:M.Num)(O P S L:M.Str):
    ∃ Y:M.Str,MergeTable M h k N C C0 O P S L Y:=by
  let K:=idxM M N (nv M 6) C
  obtain ⟨Y,hY,hy⟩:=comprehension_of_satisfies M HV mergeSelector
    (mergeN M h k N C C0) (mergeS M O P S L) (suc M K)
  refine ⟨Y,?_⟩
  intro t f v
  constructor
  · intro hbit
    have hlt:=strict_le_trans A HV ss _ _ _ (A.L1 _ _ hbit) hY
    obtain ⟨t',ht,f',hf,v',hv,he,hm⟩:=(selector_exact M h k N C C0 _ O P S L).mp ((hy _ hlt).mp hbit)
    obtain ⟨h1,h2⟩:=pairM_injective A HV ss _ _ _ _ he
    obtain ⟨h3,h4⟩:=pairM_injective A HV ss _ _ _ _ h1
    subst t';subst f';subst v'
    exact ⟨ht,hf,hv,hm⟩
  · rintro ⟨ht,hf,hv,hm⟩
    have hidx:M.le (idxM M t f v) K:=
      pairM_mono A HV ss _ _ _ _ (pairM_mono A HV ss _ _ _ _ ht.1 hf) hv
    exact (hy _ ((A.B11 _ _).mp hidx)).mpr
      ((selector_exact M h k N C C0 _ O P S L).mpr ⟨t,ht,f,hf,v,hv,rfl,hm⟩)

theorem origin_bit_exists {h:M.Num}(D:Masks M h)(k t:M.Num)(O:M.Str)
    (hO:OriginTable M D k O)(ht:strict M t (copySize M D.out.total D.ctx.total D.inn.total k)):
    ∃ tag j r,M.bit (originIdx M t tag j r) O ∧strict M r h:=by
  obtain ⟨tag,htag,j,hj,r,hr,hOrg⟩:=origin_exists A HV ss D k t ht
  exact ⟨tag,j,r,(hO _ _ _ _).mpr ⟨ht,htag,hj,hr,hOrg⟩,hr⟩

theorem copied_exact {h:M.Num}(D:Masks M h)(k C0 t f v tag j r:M.Num)(O P:M.Str)
    (hO:OriginTable M D k O)(horig:M.bit (originIdx M t tag j r) O):
    CopiedField M h k C0 O P t f v↔M.le v C0∧M.bit (idxM M r f v) P:=by
  constructor
  · rintro ⟨hC,tag',_,j',_,r',_,hbit,hP⟩
    obtain ⟨_,_,he⟩:=origin_unique A HV ss D k t tag j r tag' j' r'
      ((hO _ _ _ _).mp horig).2.2.2.2 ((hO _ _ _ _).mp hbit).2.2.2.2
    exact ⟨hC,he.symm ▸ hP⟩
  · rintro ⟨hC,hP⟩
    have h:= (hO _ _ _ _).mp horig
    exact ⟨hC,tag,h.2.1,j,h.2.2.1,r,h.2.2.2.1,horig,hP⟩

theorem merge_copied {h:M.Num}(D:Masks M h)(k N C C0 t tag j r v:M.Num)
    (O P S L Y:M.Str)(f:Nat)(hf:f=0∨f=6)
    (hO:OriginTable M D k O)(horig:M.bit (originIdx M t tag j r) O)
    (ht:strict M t N)(hv:M.le v C)(hY:MergeTable M h k N C C0 O P S L Y):
    pbit M Y t f v↔M.le v C0∧pbit M P r f v:=by
  unfold pbit
  rw [hY]
  rcases hf with rfl|rfl <;>
    simp only [ht,hv,true_and,nv_le A 0 6 (by decide),nv_le A 6 6 (by decide),
      Merged,true_or,or_true,nv_ne A 0 1 (by decide),nv_ne A 0 2 (by decide),
      nv_ne A 0 3 (by decide),nv_ne A 0 4 (by decide),nv_ne A 0 5 (by decide),
      nv_ne A 6 1 (by decide),nv_ne A 6 2 (by decide),nv_ne A 6 3 (by decide),
      nv_ne A 6 4 (by decide),nv_ne A 6 5 (by decide),false_or,false_and,and_false,or_false, and_true]
  all_goals exact copied_exact A HV ss D k C0 t _ v tag j r O P hO horig

theorem merge_span (h k N C C0 t v:M.Num)(O P S L Y:M.Str)(f:Nat)(hf:f=1∨f=2)
    (ht:strict M t N)(hv:M.le v C)(hY:MergeTable M h k N C C0 O P S L Y):
    pbit M Y t f v↔pbit M S t f v:=by
  unfold pbit
  rw [hY]
  rcases hf with rfl|rfl <;>
    simp only [ht,hv,true_and,nv_le A 1 6 (by decide),nv_le A 2 6 (by decide),Merged,true_or,or_true,
      nv_ne A 1 0 (by decide),nv_ne A 1 6 (by decide),nv_ne A 1 3 (by decide),nv_ne A 1 4 (by decide),nv_ne A 1 5 (by decide),
      nv_ne A 2 0 (by decide),nv_ne A 2 6 (by decide),nv_ne A 2 3 (by decide),nv_ne A 2 4 (by decide),nv_ne A 2 5 (by decide),
      false_or,false_and,and_false,or_false,and_true]

theorem merge_link (h k N C C0 t v:M.Num)(O P S L Y:M.Str)(f:Nat)(hf:f=3∨f=4∨f=5)
    (ht:strict M t N)(hv:M.le v C)(hY:MergeTable M h k N C C0 O P S L Y):
    pbit M Y t f v↔pbit M L t f v:=by
  unfold pbit
  rw [hY]
  rcases hf with rfl|rfl|rfl <;>
    simp only [ht,hv,true_and,nv_le A 3 6 (by decide),nv_le A 4 6 (by decide),nv_le A 5 6 (by decide),Merged,true_or,or_true,
      nv_ne A 3 0 (by decide),nv_ne A 3 6 (by decide),nv_ne A 3 1 (by decide),nv_ne A 3 2 (by decide),
      nv_ne A 4 0 (by decide),nv_ne A 4 6 (by decide),nv_ne A 4 1 (by decide),nv_ne A 4 2 (by decide),
      nv_ne A 5 0 (by decide),nv_ne A 5 6 (by decide),nv_ne A 5 1 (by decide),nv_ne A 5 2 (by decide),
      false_or,false_and,and_false,or_false,and_true]

#print axioms selector_exact
#print axioms actual_merge
#print axioms origin_bit_exists
#print axioms copied_exact
#print axioms merge_copied
#print axioms merge_span
#print axioms merge_link
end
end ATG.PaperIPumpingFieldMerge1076
