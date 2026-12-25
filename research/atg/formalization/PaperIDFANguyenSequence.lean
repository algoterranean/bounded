import PaperIDFANguyenPair

namespace PaperI.RelDFA
open ATG.TwoSorted ATG.TwoSorted.FullFormula PaperI.NativeFormula
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
noncomputable section
set_option maxHeartbeats 2500000

def nBit (M : Model) (P : M.Str) (i r : M.Num) : Prop := M.bit (ngPair M i r) P

/-- Def.2.20: least marked coordinate, or length of P if no coordinate
below that length is marked. -/
def SeqRead (M : Model) (P : M.Str) (i r : M.Num) : Prop :=
  (strict M r (M.length P)∧nBit M P i r∧∀ z,strict M z r→¬nBit M P i z)∨
  ((∀ z,strict M z (M.length P)→¬nBit M P i z)∧r=M.length P)

def seqReadF (i r : E) (P : Nat) : PaperI.NativeFormula.P :=
  NativeFormula.or
    (NativeFormula.and (lt r (len P)) (NativeFormula.and (bit (ngPairF i r) P)
      (all r fun z=>imp (lt z r) (NativeFormula.not (bit (ngPairF i z) P)))))
    (NativeFormula.and
      (all (len P) fun z=>imp (lt z (len P)) (NativeFormula.not (bit (ngPairF i z) P)))
      (eq r (len P)))

def seqFormula : Formula := seqReadF (free 0) (free 1) 0 0

theorem seq_formula_sem (M : Model) (n : NEnv M) (s : SEnv M) :
    Eval M n s seqFormula↔SeqRead M (s 0) (n 0) (n 1) := by
  simp only [seqFormula,seqReadF,SeqRead,nBit,ngPairF,ngPair,ngBase,NativeFormula.and,NativeFormula.or,NativeFormula.not,
    free,len,eq,lt,le,bit,add,mul,succ,one,all,imp,Eval,evalTerm,push,suc,strict]
  grind

def rowToSeqFormula : Formula :=
  (existsN (free 1) fun i=>existsN (free 1) fun r=>
    NativeFormula.and (lt r (free 1))
      (NativeFormula.and (eq (free 0) (ngPairF i r)) (atRow (free 1) i r 0))) 0

theorem row_to_seq_sem (M : Model) (a j : M.Num) (H : M.Str) :
    Eval M (push j (fun _=>a)) (fun _=>H) rowToSeqFormula↔
    ∃ i r,M.le i a∧strict M r a∧j=ngPair M i r∧row M a i r H := by
  simp only [rowToSeqFormula,existsN,NativeFormula.and,free,lt,le,eq,ngPairF,atRow,addr,bit,add,mul,succ,one,
    Eval,evalTerm,push,ngPair,ngBase,row,suc,strict]
  grind

variable {M : Model} (F : BasicFacts M) (B : Satisfies M V0.Axiom) (S : SEnv M)
include F B S

theorem seq_read_unique {P : M.Str} {i r w : M.Num} (hr:SeqRead M P i r) (hw:SeqRead M P i w) : r=w := by
  rcases hr with ⟨hr,hR,hr'⟩|⟨hr,he⟩ <;> rcases hw with ⟨hw,hW,hw'⟩|⟨hw,he'⟩
  · apply Classical.byContradiction
    intro hn
    rcases F.B10 r w with h|h
    · exact hw' r ⟨h,hn⟩ hR
    · exact hr' w ⟨h,Ne.symm hn⟩ hW
  · exact False.elim (hw r hr hR)
  · exact False.elim (hr w hw hW)
  · exact he.trans he'.symm

theorem rows_to_nguyen_sequence (a : M.Num) (H : M.Str)
    (hOH:∀ i,M.le i a→OneHot M a i H) :
    ∃ P : M.Str,M.le (M.length P) (ngPair M a a)∧
      ∀ i r,M.le i a→strict M r a→(SeqRead M P i r↔row M a i r H) := by
  obtain ⟨P,hL,hBits⟩:=ATGPaperIIIModEntail.comprehension_of_satisfies M B rowToSeqFormula
    (fun _=>a) (fun _=>H) (ngPair M a a)
  have hEq : ∀ i r,M.le i a→strict M r a→(nBit M P i r↔row M a i r H) := by
    intro i r hi hr
    unfold nBit
    rw [hBits _ (ng_pair_bound F B S _ _ _ hi hr),row_to_seq_sem]
    constructor
    · rintro ⟨j,v,hj,hv,he,hB⟩
      obtain ⟨h1,h2⟩:=ng_pair_injective F B S _ _ _ _ he
      subst j;subst v;exact hB
    · intro hB;exact ⟨i,r,hi,hr,rfl,hB⟩
  have hRead : ∀ i r,M.le i a→strict M r a→ row M a i r H→SeqRead M P i r := by
    intro i r hi hr hR
    have hR' := (hEq i r hi hr).mpr hR
    have hrL:=le_strict_trans F B S _ _ _ (ng_coord_le F B S i r) (F.L1 _ _ hR')
    refine Or.inl ⟨hrL,hR',?_⟩
    intro z hz hZ
    have hz':=strict_le_trans F B S _ _ _ hz hr.1
    have he:=oneHot_equal (hOH i hi) hz' hr ((hEq i z hi hz').mp hZ) hR
    exact hz.2 he
  refine ⟨P,hL,?_⟩
  intro i r hi hr
  constructor
  · intro hR
    obtain ⟨v,hv,hV,_⟩:=hOH i hi
    have he:=seq_read_unique F B S hR (hRead i v hi hv hV)
    rwa [he]
  · exact hRead i r hi hr

theorem nguyen_sequence_to_rows (a : M.Num) (P : M.Str)
    (hRead:∀ i,M.le i a→∃ r,strict M r a∧SeqRead M P i r) :
    ∃ H : M.Str,M.le (M.length H) (M.mul (suc M a) a)∧
      (∀ i,M.le i a→OneHot M a i H)∧
      ∀ i r,M.le i a→strict M r a→(row M a i r H↔SeqRead M P i r) := by
  obtain ⟨H,hL,hRows⟩:=rect_emit F B S (suc M a) a (fun _=>a) (fun _=>P) seqFormula
  have hEq : ∀ i r,M.le i a→strict M r a→(row M a i r H↔SeqRead M P i r) := by
    intro i r hi hr
    rw [hRows _ _ ((F.B11 _ _).mp hi) hr,seq_formula_sem];rfl
  refine ⟨H,hL,?_,hEq⟩
  intro i hi
  obtain ⟨r,hr,hR⟩:=hRead i hi
  exact ⟨r,hr,(hEq _ _ hi hr).mpr hR,fun v hv hV=>seq_read_unique F B S ((hEq _ _ hi hv).mp hV) hR⟩

#print axioms seq_formula_sem
#print axioms row_to_seq_sem
#print axioms seq_read_unique
#print axioms rows_to_nguyen_sequence
#print axioms nguyen_sequence_to_rows
end
end PaperI.RelDFA
