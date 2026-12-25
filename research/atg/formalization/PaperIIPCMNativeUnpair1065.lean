import PaperIIPCMFairScan1065
import PaperIIPCMRecordLengthOrder
/-! Exact unary ordinal decoder for the actual Nat.pair lane indexing.
It visits the standard square shell in its Nat.pair order, using only
two unary counters and the actual bounded native iteration. -/
set_option maxHeartbeats 450000
namespace ATG.PaperII.PCMNativeUnpair1065
open PaperI.Native PCMKernelClosure PCMRecordFields PCMRecordCompose
open PCMRecordLengthOrder PCMWordCompFull SourceGuardedIteration ConePack
abbrev U (n:Nat):Word:=List.replicate n true

def nextPair (a b:Nat):Nat×Nat:=
  if a<b then if a+1<b then (a+1,b) else (b,0)
  else if b<a then (a,b+1) else (0,a+1)

theorem next_pair (a b:Nat):
    Nat.pair (nextPair a b).1 (nextPair a b).2=Nat.pair a b+1:=by
  unfold nextPair
  by_cases hab:a<b
  · rw [if_pos hab]
    by_cases h:a+1<b
    · simp only [if_pos h,Nat.pair,if_pos hab]
      omega
    · have he:b=a+1:=by omega
      subst b
      simp [h,Nat.pair,hab]
      omega
  · rw [if_neg hab]
    by_cases h:b<a
    · simp only [if_pos h,Nat.pair,if_neg hab]
      rw [if_neg (by omega : ¬a<b+1)]
      omega
    · have he:a=b:=by omega
      subst b
      simp [Nat.pair,Nat.pow_succ]
      nlinarith

theorem next_bounds (a b k:Nat)(ha:a≤k)(hb:b≤k):
    (nextPair a b).1≤k+1 ∧ (nextPair a b).2≤k+1:=by
  unfold nextPair
  split <;> split <;> simp <;> omega

def encoded (a b:Nat):Word:=encode [U a,U b]
def init (_:Word):Word:=encoded 0 0
def plus (j:Nat)(w:Word):Word:=nth j w++[true]
def less (f g:Word→Word)(w:Word):Bool:=lenLE (fun w=>f w++[true]) g w
theorem plus_rep (j:Nat):WRep (plus j):=
  ProducerClockFields.append_rep _ _ (nth_rep _) (ProducerBasic.const_rep _)
theorem less_rep (f g:Word→Word)(hf:WRep f)(hg:WRep g):BRep (less f g):=
  lenLE_rep _ _ (ProducerClockFields.append_rep _ _ hf (ProducerBasic.const_rep _)) hg
theorem less_exact (f g:Word→Word)(w:Word):less f g w=true ↔ (f w).length<(g w).length:=by
  rw [less,lenLE_exact]
  simp
  omega

def stepWord (w:Word):Word:=
  if less (nth 0) (nth 1) w then
    if less (plus 0) (nth 1) w then packFields [plus 0,nth 1] w
    else packFields [nth 1,fun _=>[]] w
  else if less (nth 1) (nth 0) w then packFields [nth 0,plus 1] w
    else packFields [fun _=>[],plus 0] w

theorem step_rep:WRep stepWord:=by
  have h (a b:Word→Word)(ha:WRep a)(hb:WRep b):WRep (packFields [a,b]):=by
    apply packFields_rep
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl <;> assumption
  exact PCMConditionalWord.ifWord_rep _ _ _ (less_rep _ _ (nth_rep 0) (nth_rep 1))
    (PCMConditionalWord.ifWord_rep _ _ _ (less_rep _ _ (plus_rep 0) (nth_rep 1))
      (h _ _ (plus_rep 0) (nth_rep 1)) (h _ _ (nth_rep 1) (ProducerBasic.const_rep [])))
    (PCMConditionalWord.ifWord_rep _ _ _ (less_rep _ _ (nth_rep 1) (nth_rep 0))
      (h _ _ (nth_rep 0) (plus_rep 1)) (h _ _ (ProducerBasic.const_rep []) (plus_rep 0)))

theorem step_exact (a b:Nat):
    stepWord (encoded a b)=encoded (nextPair a b).1 (nextPair a b).2:=by
  have h0:nth 0 (encoded a b)=U a:=nth_encode _ _ (by simp)
  have h1:nth 1 (encoded a b)=U b:=nth_encode _ _ (by simp)
  have hp0:plus 0 (encoded a b)=U (a+1):=by simp [plus,h0,U,List.replicate_add]
  have hp1:plus 1 (encoded a b)=U (b+1):=by simp [plus,h1,U,List.replicate_add]
  have ha:less (nth 0) (nth 1) (encoded a b)=true ↔ a<b:=by simp [less_exact,h0,h1,U]
  have hb:less (plus 0) (nth 1) (encoded a b)=true ↔ a+1<b:=by simp [less_exact,hp0,h1,U]
  have hc:less (nth 1) (nth 0) (encoded a b)=true ↔ b<a:=by simp [less_exact,h1,h0,U]
  unfold stepWord
  by_cases h:a<b
  · rw [if_pos (ha.mpr h)]
    by_cases h':a+1<b
    · rw [if_pos (hb.mpr h')]
      simp only [packFields,List.map_cons,List.map_nil,hp0,h1,nextPair,if_pos h,if_pos h']
      rfl
    · rw [if_neg (fun e=>h' (hb.mp e))]
      simp only [packFields,List.map_cons,List.map_nil,h1,nextPair,if_pos h,if_neg h']
      rfl
  · rw [if_neg (fun e=>h (ha.mp e))]
    by_cases h':b<a
    · rw [if_pos (hc.mpr h')]
      simp only [packFields,List.map_cons,List.map_nil,h0,hp1,nextPair,if_neg h,if_pos h']
      rfl
    · rw [if_neg (fun e=>h' (hc.mp e))]
      simp only [packFields,List.map_cons,List.map_nil,hp0,nextPair,if_neg h,if_neg h']
      rfl

theorem unpair_next (n:Nat):
    nextPair (Nat.unpair n).1 (Nat.unpair n).2=Nat.unpair (n+1):=by
  have h:=next_pair (Nat.unpair n).1 (Nat.unpair n).2
  rw [Nat.pair_unpair] at h
  have he:=congrArg Nat.unpair h
  rw [Nat.unpair_pair] at he
  exact he

theorem recurrence_exact (x:Word)(i:Nat):
    recurrence init stepWord x i=encoded (Nat.unpair i).1 (Nat.unpair i).2:=by
  induction i with
  | zero=>rfl
  | succ i ih=>rw [recurrence,ih,step_exact,unpair_next]

theorem unpair_bounds (i : Nat) : (Nat.unpair i).1 ≤ i ∧ (Nat.unpair i).2 ≤ i := by
  induction i with
  | zero=>decide
  | succ i ih=>rw [←unpair_next];exact next_bounds _ _ _ ih.1 ih.2

theorem unpair_native:
    WRep (fun x=>encoded (Nat.unpair x.length).1 (Nat.unpair x.length).2):=by
  have hi:WRep init:=ProducerBasic.const_rep _
  obtain ⟨f,hf,he⟩:=guarded_iteration_exact 4 init stepWord hi step_rep
  let arg:=fun x:Word=>pairRaw (U x.length) x
  have ha:WRep arg:=PCMPairFull.pair _ _ ProducerBasic.unary_rep PCMIdentity.identity_rep
  have hp:=wordComp f arg hf ha
  have hE:(fun x=>f (arg x))=fun x=>encoded (Nat.unpair x.length).1 (Nat.unpair x.length).2:=by
    funext x
    unfold arg
    rw [he x.length x,recurrence_exact]
    intro i hi
    rw [recurrence_exact,encoded,ConePack.encode_exact]
    have hk:=unpair_bounds i
    have hb:2≤x.length+2:=by omega
    have h6:8≤(x.length+2)^3:=(by decide:8≤2^3).trans (Nat.pow_le_pow_left hb 3)
    have h8:8*(x.length+2)≤(x.length+2)^4:=by
      rw [show (4:Nat)=3+1 by decide,Nat.pow_succ]
      exact Nat.mul_le_mul_right _ h6
    simp [U]
    omega
  rwa [hE] at hp

#print axioms next_pair
#print axioms next_bounds
#print axioms step_rep
#print axioms step_exact
#print axioms unpair_next
#print axioms recurrence_exact
#print axioms unpair_bounds
#print axioms unpair_native
end ATG.PaperII.PCMNativeUnpair1065
