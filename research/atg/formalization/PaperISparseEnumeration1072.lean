import PaperIHardNativeShort
import PaperIIFairProducer
import Mathlib.Data.Nat.Log

/-! Rev941 sparse diagonal language, block b=[false]. The actual native
search-table candidate enumeration is the prescribed MSB tail 1^r0ev,
with positive coefficient and invalid default. -/
namespace PaperI.SparseEnumeration1072
open PaperI.Native PaperI.NativeFormula ATG.PaperII.RawParser
open ATG.PaperII.FairProducer (iterate)
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

def payload (j:Nat):Bits:=beBits j.log2 (j-2^j.log2)
def idx (w:Bits):Nat:=2^w.length+beValue w

theorem index_positive (w:Bits):0 < idx w:=by
  unfold idx
  have :=Nat.two_pow_pos w.length;omega

theorem index_log (w:Bits):(idx w).log2=w.length:=by
  apply (Nat.log2_eq_iff (Nat.ne_of_gt (index_positive w))).mpr
  have h:=beValue_bound w
  unfold idx
  rw [pow_succ]
  omega

theorem payload_index (w:Bits):payload (idx w)=w:=by
  unfold payload
  rw [index_log]
  have he:idx w-2^w.length=beValue w:=by unfold idx;omega
  rw [he]
  apply beValue_injective
  · exact beBits_length _ _
  · exact beBits_value _ _ (beValue_bound w)

def candidate (j:Nat):Bits×Nat:=
  match readPair (mark (payload j)) with
  | none=>([],1)
  | some (E,v)=>if 0<beValue v then (E,beValue v) else ([],1)

def candidateIndex (E:Bits)(c:Nat):Nat:=
  idx (List.replicate E.length true++[false]++E++beBits (c.log2+1) c)

theorem candidateIndex_pos (E:Bits)(c:Nat):0<candidateIndex E c:=index_positive _

theorem candidate_complete (E:Bits)(c:Nat)(hc:0<c):candidate (candidateIndex E c)=(E,c):=by
  unfold candidate candidateIndex
  rw [payload_index]
  have he:mark (List.replicate E.length true++[false]++E++beBits (c.log2+1) c)=pairEncode E (beBits (c.log2+1) c):=rfl
  rw [he,readPair_complete]
  change (if 0<beValue (beBits (c.log2+1) c) then (E,beValue (beBits (c.log2+1) c)) else ([],1))=_
  rw [beBits_value _ _ ((Nat.log2_eq_iff (Nat.ne_of_gt hc)).mp rfl).2]
  simp [hc]

theorem candidate_bounds (j:Nat)(hj:0<j):
    (candidate j).1.length≤j.log2 ∧ 0<(candidate j).2 ∧ (candidate j).2≤j+1:=by
  unfold candidate
  cases hp:readPair (mark (payload j)) with
  | none=>simp
  | some p=>
    obtain ⟨E,v⟩:=p
    by_cases hc:0<beValue v
    · simp only [if_pos hc]
      have he:=readPair_sound hp
      have hlen:E.length+v.length≤j.log2:=by
        have hh:=congrArg List.length he
        simp [pairEncode,mark,payload,beBits_length] at hh
        omega
      have hv:=beValue_bound v
      have hb:2^v.length≤2^j.log2:=Nat.pow_le_pow_right (by decide) (by omega)
      have hj':2^j.log2≤j:=((Nat.log2_eq_iff (Nat.ne_of_gt hj)).mp rfl).1
      exact ⟨by omega,hc,by omega⟩
    · simp [hc]

def sparseWord (j:Nat):Bits:=List.replicate (2^(j+2)) false
def sparseLength (j:Nat):Nat:=2^(j+2)
def sparseIndex (F:Bits):Nat:=F.length.log2-2

def distinguished (F:Bits):Bool:=
  decide (0<sparseIndex F ∧ F.length=sparseLength (sparseIndex F)) &&
    F.all (fun b=>!b)

theorem sparse_index (j:Nat):(sparseWord j).length=sparseLength j ∧ sparseIndex (sparseWord j)=j:=by
  simp [sparseWord,sparseLength,sparseIndex,Nat.log2_two_pow]

theorem distinguished_iff (F:Bits):distinguished F=true↔∃ j,0<j∧F=sparseWord j:=by
  unfold distinguished
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,Bool.not_eq_true]
  constructor
  · rintro ⟨⟨hj,hl⟩,hz⟩
    refine ⟨sparseIndex F,hj,?_⟩
    apply List.ext_getElem (by simpa [sparseWord,sparseLength] using hl)
    intro i hi hj'
    have hb:F[i]=false:=by have hh:=hz _ (List.getElem_mem hi);cases he:F[i] <;>simp_all
    simpa [sparseWord] using hb
  · rintro ⟨j,hj,rfl⟩
    rw [(sparse_index j).2,(sparse_index j).1]
    exact ⟨⟨hj,rfl⟩,fun b hb=>by simpa [sparseWord] using List.eq_of_mem_replicate hb⟩

def machine (E:Bits):Option Code:=parseMarked .search (mark E)
def result (E F:Bits)(t:Nat):Config:=
  iterate (step .search (machine E) F) (initial .search (machine E) t) t
def term (E F:Bits)(t:Nat):Prop:=codeQ (machine E)≤(result E F t).state
def yes (E F:Bits)(t:Nat):Bool:=decide ((result E F t).state=codeQ (machine E))
def D (s:Nat)(F:Bits):Bool:=
  if distinguished F then
    let (E,c):=candidate (sparseIndex F)
    !(yes E F (c*(F.length+2)^s))
  else false

theorem diagonal (s:Nat)(E:Bits)(c:Nat)(hc:0<c):
    let j:=candidateIndex E c
    let F:=sparseWord j
    D s F= !(yes E F (c*(F.length+2)^s)):=by
  dsimp only
  have hd:(distinguished (sparseWord (candidateIndex E c)))=true:=
    (distinguished_iff _).mpr ⟨_,candidateIndex_pos _ _,rfl⟩
  simp only [D,hd,if_true,(sparse_index _).2,candidate_complete E c hc]

theorem diagonal_failure (s:Nat)(E:Bits)(c:Nat)(hc:0<c):
    ∃ F:Bits,¬term E F (c*(F.length+2)^s)∨yes E F (c*(F.length+2)^s)≠D s F:=by
  let F:=sparseWord (candidateIndex E c)
  refine ⟨F,Or.inr ?_⟩
  rw [show D s F= !(yes E F (c*(F.length+2)^s)) from diagonal s E c hc]
  cases yes E F (c*(F.length+2)^s) <;>decide

theorem distinguished_budget (s:Nat)(F:Bits)(h:distinguished F=true):
    let j:=sparseIndex F
    let (E,c):=candidate j
    E.length≤j.log2 ∧ c*(F.length+2)^s≤(F.length+2)^(s+1):=by
  obtain ⟨j,hj,rfl⟩:=(distinguished_iff _).mp h
  rw [(sparse_index j).2]
  have hb:=candidate_bounds j hj
  have hjn:j+1≤(sparseWord j).length+2:=by
    rw [(sparse_index j).1]
    unfold sparseLength
    have h:=Nat.lt_two_pow_self (n:=j+2)
    omega
  exact ⟨hb.1,by rw [pow_succ,Nat.mul_comm (((sparseWord j).length+2)^s)]; exact Nat.mul_le_mul_right _ (hb.2.2.trans hjn)⟩

#print axioms index_positive
#print axioms index_log
#print axioms payload_index
#print axioms candidateIndex_pos
#print axioms candidate_complete
#print axioms candidate_bounds
#print axioms sparse_index
#print axioms distinguished_iff
#print axioms diagonal
#print axioms diagonal_failure
#print axioms distinguished_budget
end
end PaperI.SparseEnumeration1072
