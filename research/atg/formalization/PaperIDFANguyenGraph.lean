import PaperIDFANguyenSequence
import PaperIDFASinglePath

/-! Actual paired graph representation of Nguyen's Definition 3.33.
No restriction on the given graph string outside the vertex square is
assumed. The reverse reduction generates a graph with no out-of-range
marked pair, which is needed because the printed transition condition
does not separately impose a bound on the sequence values. -/
namespace PaperI.RelDFA
open ATG.TwoSorted ATG.TwoSorted.FullFormula PaperI.NativeFormula
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
noncomputable section
set_option maxHeartbeats 3000000

def NgOneHot (M : Model) (a x : M.Num) (E : M.Str) : Prop :=
  ∃ y,strict M y a∧nBit M E x y∧∀ z,strict M z a→nBit M E x z→z=y

def NgGraph (M : Model) (a : M.Num) (E : M.Str) : Prop :=
  ∀ x,strict M x a→NgOneHot M a x E

def ngOneHotF (a x : E) (s : Nat) : P :=
  existsN a fun y=>NativeFormula.and (lt y a)
    (NativeFormula.and (bit (ngPairF x y) s)
      (all a fun z=>imp (lt z a) (imp (bit (ngPairF x z) s) (eq z y))))

def ngGraphF (a : E) (s : Nat) : P :=
  all a fun x=>imp (lt x a) (ngOneHotF a x s)

def ngGraphFormula : Formula := ngGraphF (free 0) 0 0

theorem ng_graph_sem (M : Model) (n : NEnv M) (s : SEnv M) :
    Eval M n s ngGraphFormula↔NgGraph M (n 0) (s 0) := by
  simp only [ngGraphFormula,ngGraphF,ngOneHotF,NgGraph,NgOneHot,nBit,ngPairF,ngPair,ngBase,
    free,lt,le,eq,bit,add,mul,succ,one,all,existsN,imp,NativeFormula.and,Eval,evalTerm,push,suc,strict]
  grind

def pairedGraphFormula : Formula :=
  (existsN (free 1) fun x=>existsN (free 1) fun y=>
    NativeFormula.and (lt x (free 1)) (NativeFormula.and (lt y (free 1))
      (NativeFormula.and (eq (free 0) (ngPairF x y)) (atRow (free 1) x y 0)))) 0

theorem paired_graph_sem (M : Model) (a j : M.Num) (H : M.Str) :
    Eval M (push j (fun _=>a)) (fun _=>H) pairedGraphFormula↔
      ∃ x y,strict M x a∧strict M y a∧j=ngPair M x y∧row M a x y H := by
  simp only [pairedGraphFormula,existsN,NativeFormula.and,free,lt,le,eq,ngPairF,atRow,addr,bit,add,mul,succ,one,
    Eval,evalTerm,push,ngPair,ngBase,row,suc,strict]
  grind

def pairedToRectFormula : Formula := (bit (ngPairF (free 0) (free 1)) 0) 0

variable {M : Model} (F : BasicFacts M) (B : Satisfies M V0.Axiom) (S : SEnv M)
include F B S

theorem pair_graph_rect (a : M.Num) (E : M.Str) :
    ∃ H : M.Str,M.le (M.length H) (M.mul a a)∧
      ∀ x y,strict M x a→strict M y a→(row M a x y H↔nBit M E x y) := by
  obtain ⟨H,hL,hRows⟩:=rect_emit F B S a a (fun _=>a) (fun _=>E) pairedToRectFormula
  exact ⟨H,hL,fun x y hx hy=>hRows x y hx hy⟩

theorem ng_graph_to_rect (a : M.Num) (E : M.Str) (ha:strict M M.zero a) (H:NgGraph M a E) :
    ∃ R : M.Str,FuncGraph M a R∧
      ∀ x y,strict M x a→strict M y a→(row M a x y R↔nBit M E x y) := by
  obtain ⟨R,hL,hEq⟩:=pair_graph_rect F B S a E
  refine ⟨R,⟨ha,hL,?_⟩,hEq⟩
  intro x hx
  obtain ⟨y,hy,hB,hU⟩:=H x hx
  exact ⟨y,hy,(hEq x y hx hy).mpr hB,fun z hz hZ=>hU z hz ((hEq _ _ hx hz).mp hZ)⟩

theorem rect_graph_normalized (a : M.Num) (R : M.Str) :
    ∃ E : M.Str,M.le (M.length E) (ngPair M a a)∧
      ∀ x y,nBit M E x y↔(strict M x a∧strict M y a∧row M a x y R) := by
  obtain ⟨E,hLen,hBits⟩:=ATGPaperIIIModEntail.comprehension_of_satisfies M B pairedGraphFormula
    (fun _=>a) (fun _=>R) (ngPair M a a)
  refine ⟨E,hLen,?_⟩
  intro x y
  constructor
  · intro hB
    have hBound:=strict_le_trans F B S _ _ _ (F.L1 _ _ hB) hLen
    obtain ⟨u,v,hu,hv,he,hR⟩:=(paired_graph_sem M a (ngPair M x y) R).mp ((hBits _ hBound).mp hB)
    obtain ⟨h1,h2⟩:=ng_pair_injective F B S _ _ _ _ he
    subst u;subst v
    exact ⟨hu,hv,hR⟩
  · rintro ⟨hx,hy,hR⟩
    exact (hBits _ (ng_pair_bound F B S _ _ _ hx.1 hy)).mpr
      ((paired_graph_sem M a (ngPair M x y) R).mpr ⟨x,y,hx,hy,rfl,hR⟩)

theorem func_graph_to_ng (a : M.Num) (R : M.Str) (H:FuncGraph M a R) :
    ∃ E : M.Str,NgGraph M a E∧
      ∀ x y,nBit M E x y↔(strict M x a∧strict M y a∧row M a x y R) := by
  obtain ⟨E,_,hEq⟩:=rect_graph_normalized F B S a R
  refine ⟨E,?_,hEq⟩
  intro x hx
  obtain ⟨y,hy,hB,hU⟩:=H.2.2 x hx
  exact ⟨y,hy,(hEq _ _).mpr ⟨hx,hy,hB⟩,fun z hz hZ=>hU z hz ((hEq _ _).mp hZ).2.2⟩

theorem empty_string_exists : ∃ P : M.Str,M.length P=M.zero := by
  obtain ⟨P,hL,_⟩:=ATGPaperIIIModEntail.comprehension_of_satisfies M B .falsum (fun _=>M.zero) S M.zero
  exact ⟨P,F.B7 _ _ hL (F.B9 _)⟩

theorem empty_seq_zero (P : M.Str) (hP:M.length P=M.zero) (i : M.Num) : SeqRead M P i M.zero := by
  refine Or.inr ⟨?_,hP.symm⟩
  intro z hz
  rw [hP] at hz
  exact False.elim (hz.2 (F.B7 _ _ hz.1 (F.B9 _)))

theorem graph_zero (E : M.Str) : NgGraph M M.zero E := by
  intro x hx
  exact False.elim (hx.2 (F.B7 _ _ hx.1 (F.B9 _)))

#print axioms ng_graph_sem
#print axioms paired_graph_sem
#print axioms pair_graph_rect
#print axioms ng_graph_to_rect
#print axioms rect_graph_normalized
#print axioms func_graph_to_ng
#print axioms empty_string_exists
#print axioms empty_seq_zero
#print axioms graph_zero
end
end PaperI.RelDFA
