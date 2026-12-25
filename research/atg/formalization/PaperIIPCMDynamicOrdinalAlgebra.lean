import PaperIIPCMPermitTableFull
import PaperIIPCMPermitTableAlgebra
import PaperIIPCMRecordCompose

/-! Uniform ordinal-threading through actual native word/Boolean
composition and the genuine parameterized bounded table compiler.
The ordinal is a literal first raw pair field; nested loops retain it
through their actual context parameter and do not instantiate a
different fixed-r code at runtime. -/
namespace ATG.PaperII.PCMDynamicOrdinalAlgebra
open PaperI.Native PCMKernelClosure PCMPermitTableAlgebra
open PCMRecordCompose PCMRecordLocal PCMRecordTapeStep PCMRecordLengthOrder
set_option maxHeartbeats 1000000

def liftW (f:Nat→Word→Word)(w:Word):Word:=f (left w).length (right w)
def liftB (f:Nat→Word→Bool)(w:Word):Bool:=f (left w).length (right w)
def UWord (f:Nat→Word→Word):Prop:=WRep (liftW f)
def UBool (f:Nat→Word→Bool):Prop:=BRep (liftB f)

theorem word_const (f:Word→Word)(hf:WRep f):UWord (fun _=>f):=
  PCMWordCompFull.wordComp f right hf PCMRight.right_rep
theorem bool_const (f:Word→Bool)(hf:BRep f):UBool (fun _=>f):=
  PCMBooleanComp.boolComp f right hf PCMRight.right_rep

theorem ordinal : UWord (fun r _=>List.replicate r true):=
  PCMWordCompFull.wordComp (fun w=>List.replicate w.length true) left ProducerBasic.unary_rep PCMLeft.left_rep

def extend (g:Nat→Word→Word)(w:Word):Word:=pairRaw (left w) (liftW g w)
theorem extend_rep (g:Nat→Word→Word)(hg:UWord g):WRep (extend g):=
  PCMPairFull.pair _ _ PCMLeft.left_rep hg

theorem word_comp (f g:Nat→Word→Word)(hf:UWord f)(hg:UWord g):
    UWord (fun r w=>f r (g r w)) := by
  have h:=PCMWordCompFull.wordComp (liftW f) (extend g) hf (extend_rep g hg)
  have he:(fun w=>liftW f (extend g w))=liftW (fun r w=>f r (g r w)):=by
    funext w;simp [liftW,extend,left_pair,right_pair]
  rwa [he] at h

theorem bool_comp (f:Nat→Word→Bool)(g:Nat→Word→Word)(hf:UBool f)(hg:UWord g):
    UBool (fun r w=>f r (g r w)) := by
  have h:=PCMBooleanComp.boolComp (liftB f) (extend g) hf (extend_rep g hg)
  have he:(fun w=>liftB f (extend g w))=liftB (fun r w=>f r (g r w)):=by
    funext w;simp [liftW,liftB,extend,left_pair,right_pair]
  rwa [he] at h

theorem word_pair (f g:Nat→Word→Word)(hf:UWord f)(hg:UWord g):
    UWord (fun r w=>pairRaw (f r w) (g r w)):=
  PCMPairFull.pair _ _ hf hg

theorem complement (f:Nat→Word→Bool)(hf:UBool f):UBool (fun r w=> !f r w):=
  PCMBooleanClosure.complement _ hf

theorem conjunction (f g:Nat→Word→Bool)(hf:UBool f)(hg:UBool g):
    UBool (fun r w=>f r w && g r w):=
  PCMConjunctionFull.conjunction _ _ hf hg

theorem disjunction (f g:Nat→Word→Bool)(hf:UBool f)(hg:UBool g):
    UBool (fun r w=>f r w || g r w):=
  PCMBooleanClosure.disjunction _ _ hf hg

def swapContext (w:Word):Word:=pairRaw (left (right w)) (pairRaw (left w) (right (right w)))
theorem swapContext_rep:WRep swapContext:=
  PCMPairFull.pair _ _ (PCMWordCompFull.wordComp left right PCMLeft.left_rep PCMRight.right_rep)
    (PCMPairFull.pair _ _ PCMLeft.left_rep (PCMWordCompFull.wordComp right right PCMRight.right_rep PCMRight.right_rep))

theorem swapContext_exact (i:Nat)(a b:Word):
    swapContext (pairRaw (List.replicate i true) (pairRaw a b))=
      pairRaw a (pairRaw (List.replicate i true) b) :=by simp [swapContext,left_pair,right_pair]

def localW (f:Nat→Word→Word)(w:Word):Word:=liftW f (swapContext w)
def localB (f:Nat→Word→Bool)(w:Word):Bool:=liftB f (swapContext w)
theorem localW_rep (f:Nat→Word→Word)(hf:UWord f):WRep (localW f):=
  PCMWordCompFull.wordComp (liftW f) swapContext hf swapContext_rep
theorem localB_rep (f:Nat→Word→Bool)(hf:UBool f):BRep (localB f):=
  PCMBooleanComp.boolComp (liftB f) swapContext hf swapContext_rep

theorem localW_exact (f:Nat→Word→Word)(i:Nat)(a b:Word):
    localW f (pairRaw (List.replicate i true) (pairRaw a b))=
      f a.length (pairRaw (List.replicate i true) b) :=by
  rw [localW,swapContext_exact];simp [liftW,left_pair,right_pair]
theorem localB_exact (f:Nat→Word→Bool)(i:Nat)(a b:Word):
    localB f (pairRaw (List.replicate i true) (pairRaw a b))=
      f a.length (pairRaw (List.replicate i true) b) :=by
  rw [localB,swapContext_exact];simp [liftB,left_pair,right_pair]

theorem table_uniform (f cap ctx:Nat→Word→Word)(hf:UWord f)(hc:UWord cap)(hx:UWord ctx):
    UWord (fun r=>tableOf (f r) (cap r) (ctx r)) :=by
  have h:=tableOf_rep PCMPermitTableFull.table _ _ _ (localW_rep f hf) hc (extend_rep ctx hx)
  have he:tableOf (localW f) (liftW cap) (extend ctx)=liftW (fun r=>tableOf (f r) (cap r) (ctx r)):=by
    funext w
    rw [tableOf_exact]
    change _=tableOf (f (left w).length) (cap (left w).length) (ctx (left w).length) (right w)
    rw [tableOf_exact]
    simp [extend,liftW,localW_exact]
  rwa [he] at h

theorem any_uniform (f:Nat→Word→Bool)(cap ctx:Nat→Word→Word)
    (hf:UBool f)(hc:UWord cap)(hx:UWord ctx):
    UBool (fun r=>anyOf (f r) (cap r) (ctx r)) :=by
  have h:=anyOf_rep PCMPermitTableFull.table _ _ _ (localB_rep f hf) hc (extend_rep ctx hx)
  have he:anyOf (localB f) (liftW cap) (extend ctx)=liftB (fun r=>anyOf (f r) (cap r) (ctx r)):=by
    funext w
    apply Bool.eq_iff_iff.mpr
    rw [anyOf_exact]
    unfold liftB
    rw [anyOf_exact]
    simp [extend,liftW,localB_exact]
  rwa [he] at h

theorem all_uniform (f:Nat→Word→Bool)(cap ctx:Nat→Word→Word)
    (hf:UBool f)(hc:UWord cap)(hx:UWord ctx):
    UBool (fun r=>allOf (f r) (cap r) (ctx r)) :=by
  have h:=allOf_rep PCMPermitTableFull.table _ _ _ (localB_rep f hf) hc (extend_rep ctx hx)
  have he:allOf (localB f) (liftW cap) (extend ctx)=liftB (fun r=>allOf (f r) (cap r) (ctx r)):=by
    funext w
    apply Bool.eq_iff_iff.mpr
    rw [allOf_exact]
    unfold liftB
    rw [allOf_exact]
    simp [extend,liftW,localB_exact]
  rwa [he] at h

theorem count_uniform (f:Nat→Word→Bool)(cap ctx:Nat→Word→Word)
    (hf:UBool f)(hc:UWord cap)(hx:UWord ctx):
    UWord (fun r=>countOf (f r) (cap r) (ctx r)) :=by
  have h:=countOf_rep PCMPermitTableFull.table _ _ _ (localB_rep f hf) hc (extend_rep ctx hx)
  have he:countOf (localB f) (liftW cap) (extend ctx)=liftW (fun r=>countOf (f r) (cap r) (ctx r)):=by
    funext w
    rw [countOf_exact]
    change _=countOf (f (left w).length) (cap (left w).length) (ctx (left w).length) (right w)
    rw [countOf_exact]
    simp [extend,liftW,localB_exact]
  rwa [he] at h

theorem mask_uniform (f:Nat→Word→Bool)(cap ctx:Nat→Word→Word)
    (hf:UBool f)(hc:UWord cap)(hx:UWord ctx):
    UWord (fun r=>maskOf (f r) (cap r) (ctx r)) :=by
  have h:=maskOf_rep PCMPermitTableFull.table _ _ _ (localB_rep f hf) hc (extend_rep ctx hx)
  have he:maskOf (localB f) (liftW cap) (extend ctx)=liftW (fun r=>maskOf (f r) (cap r) (ctx r)):=by
    funext w
    rw [maskOf_exact]
    change _=maskOf (f (left w).length) (cap (left w).length) (ctx (left w).length) (right w)
    rw [maskOf_exact]
    simp [extend,liftW,localB_exact]
  rwa [he] at h

#print axioms word_const
#print axioms bool_const
#print axioms ordinal
#print axioms extend_rep
#print axioms word_comp
#print axioms bool_comp
#print axioms word_pair
#print axioms complement
#print axioms conjunction
#print axioms disjunction
#print axioms swapContext_rep
#print axioms swapContext_exact
#print axioms localW_rep
#print axioms localB_rep
#print axioms localW_exact
#print axioms localB_exact
#print axioms table_uniform
#print axioms any_uniform
#print axioms all_uniform
#print axioms count_uniform
#print axioms mask_uniform
end ATG.PaperII.PCMDynamicOrdinalAlgebra
