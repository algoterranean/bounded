import PaperIIPCMSearchTwin

/-! The genuine native unary first-occurrence guard primitive for the
frozen two-bit token format. Two synchronized work heads traverse a
prefix of introduced-name marks; work B marks the true origin. A name
can extend the prefix by exactly one, never jump over it. The input
position is at the first unary stroke (after the sign tag). -/
namespace PaperI.ConventionalSourceGuard
open PaperI.Native ATG.PaperII.PCMSearchTwin
open ATG.PaperII.PCMCutoff (iter iter_shift iter_add)
set_option maxHeartbeats 1000000

def guardAction (s a w v:Nat) : Action :=
  if s=0 then
    if a=2 then
      if w=1 then ⟨0,2,w,2,v,2,0⟩ else ⟨3,1,w,1,v,1,0⟩
    else if a=1 then ⟨1,2,1,1,v,1,0⟩
    else ⟨3,1,w,1,v,1,0⟩
  else if v=2 then ⟨2,1,w,1,v,1,0⟩
  else ⟨1,1,w,0,v,0,0⟩

def guardSpec : Spec where
  q:=2
  action:=guardAction
  pos:=by decide
  legal:=by
    intro s a w v hs ha hw hv
    unfold guardAction
    split <;> repeat' split <;> simp_all

def seenTape (T seen:Nat) : List Nat :=
  List.replicate seen 1++List.replicate (T+1-seen) 0

def originTape (T:Nat) : List Nat := 2::List.replicate T 0

def scanCfg (T s pos j seen:Nat) : Config :=
  cfg T s pos j j (seenTape T seen) (originTape T) []

theorem seen_length (T seen:Nat) (h:seen≤T+1) : (seenTape T seen).length=T+1 := by
  simp [seenTape];omega

theorem seen_read (T seen j:Nat) : (seenTape T seen).getD j 0=if j<seen then 1 else 0 := by
  rw [List.getD_eq_getElem?_getD]
  by_cases hj:j<seen
  · have hh:j<(List.replicate seen (1:Nat)).length:=by simpa
    simp only [seenTape,List.getElem?_append_left hh,List.getElem?_replicate,if_pos hj,Option.getD_some]
  · have hh:(List.replicate seen (1:Nat)).length≤j:=by simp;omega
    rw [seenTape,List.getElem?_append_right hh,List.getElem?_replicate]
    simp only [if_neg hj]
    split <;> rfl

theorem origin_read (T j:Nat) : (originTape T).getD j 0=if j=0 then 2 else 0 := by
  cases j with
  | zero=>rfl
  | succ j=>
    rw [if_neg (Nat.succ_ne_zero j)]
    change (List.replicate T 0).getD j 0=0
    rw [List.getD_eq_getElem?_getD,List.getElem?_replicate]
    split <;> rfl

theorem set_same (xs:List Nat) (j:Nat) : xs.set j (xs.getD j 0)=xs := by
  by_cases hj:j<xs.length
  · rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj,Option.getD_some,List.set_getElem_self hj]
  · exact List.set_eq_of_length_le (by omega)

theorem seen_extend (T seen:Nat) (hs:seen<T+1) :
    (seenTape T seen).set seen 1=seenTape T (seen+1) := by
  have hlen:T+1-seen=(T-seen)+1:=by omega
  unfold seenTape
  rw [hlen,List.replicate_succ (n:=T-seen)]
  rw [List.set_append_right seen 1 (by simp)]
  simp only [List.length_replicate,Nat.sub_self,List.set_cons_zero]
  rw [List.replicate_succ',show T+1-(seen+1)=T-seen by omega]
  simp [List.append_assoc]

theorem seen_install (T seen j:Nat) (h:j≤seen) (hs:seen<T+1) :
    (seenTape T seen).set j 1=seenTape T (if j=seen then seen+1 else seen) := by
  by_cases he:j=seen
  · subst j
    simpa using seen_extend T seen hs
  · have hh:j<seen:=by omega
    have hread:(seenTape T seen).getD j 0=1:=by rw [seen_read,if_pos hh]
    rw [←hread,set_same,if_neg he]

def unarySource (pre:Bits) (j:Nat) (rest:Bits) : Bits :=
  pre++List.replicate j true++false::rest

theorem stroke_scan_symbol (pre:Bits) (j k:Nat) (rest:Bits) (hk:k<j) :
    inputSymbol (unarySource pre j rest) (pre.length+k+1)=2 := by
  have hn:pre.length+k<(unarySource pre j rest).length:=by simp [unarySource];omega
  have hd:(unarySource pre j rest).getD (pre.length+k) false=true:=by
    rw [List.getD_eq_getElem?_getD]
    unfold unarySource
    rw [List.append_assoc,List.getElem?_append_right (by omega)]
    simp only [Nat.add_sub_cancel_left]
    rw [List.getElem?_append_left (by simpa using hk),List.getElem?_replicate,if_pos hk]
    rfl
  simp only [inputSymbol,show pre.length+k+1≠0 by omega,if_false,show pre.length+k+1≤(unarySource pre j rest).length by omega,if_true,Nat.add_sub_cancel,hd,bitNat]

theorem stroke_step (pre:Bits) (j k seen T:Nat) (rest:Bits) (hk:k<j) (hs:k<seen) :
    step .search (some (code guardSpec)) (unarySource pre j rest)
      (scanCfg T 0 (pre.length+k+1) k seen)=scanCfg T 0 (pre.length+(k+1)+1) (k+1) seen := by
  unfold scanCfg
  have hw:(seenTape T seen).getD k 0<3:=by rw [seen_read];split <;> decide
  have hv:(originTape T).getD k 0<3:=by rw [origin_read];split <;> decide
  rw [step_live _ _ _ _ _ _ _ _ _ _ (by decide) hw hv,stroke_scan_symbol _ _ _ _ hk]
  have he:(seenTape T seen).getD k 0=1:=by rw [seen_read,if_pos hs]
  have hsame:(seenTape T seen).set k 1=seenTape T seen:=by rw [←he,set_same]
  have hm:pre.length+k+1+1≤(unarySource pre j rest).length+1:=by simp [unarySource];omega
  simp only [guardSpec,guardAction,he,if_pos rfl,if_true]
  rw [hsame,set_same]
  simp [moveHead,moveInput,Nat.min_eq_right hm,appendAction,cfg] <;> omega

theorem scan_prefix (pre:Bits) (j k seen T:Nat) (rest:Bits) (hk:k≤j) (hs:k≤seen) :
    iter (step .search (some (code guardSpec)) (unarySource pre j rest))
      (scanCfg T 0 (pre.length+1) 0 seen) k=scanCfg T 0 (pre.length+k+1) k seen := by
  induction k with
  | zero=>rfl
  | succ k ih=>rw [iter,ih (by omega) (by omega)];exact stroke_step pre j k seen T rest (by omega) (by omega)

theorem jump_reject (pre:Bits) (j seen T:Nat) (rest:Bits) (h:seen<j) :
    iter (step .search (some (code guardSpec)) (unarySource pre j rest))
      (scanCfg T 0 (pre.length+1) 0 seen) (seen+1)=scanCfg T 3 (pre.length+seen+1) seen seen := by
  rw [iter,scan_prefix pre j seen seen T rest (by omega) le_rfl]
  unfold scanCfg
  have hw:(seenTape T seen).getD seen 0=0:=by rw [seen_read,if_neg (Nat.lt_irrefl _)]
  have hv:(originTape T).getD seen 0<3:=by rw [origin_read];split <;> decide
  rw [step_live _ _ _ _ _ _ _ _ _ _ (by decide) (by rw [hw];decide) hv,stroke_scan_symbol _ _ _ _ h]
  have hsame:(seenTape T seen).set seen 0=seenTape T seen:=by rw [←hw,set_same]
  have hm:pre.length+seen+1≤(unarySource pre j rest).length+1:=by simp [unarySource];omega
  simp only [guardSpec,guardAction,hw,if_pos rfl,if_true,if_false,show (0:Nat)≠1 by decide]
  rw [hsame,set_same]
  simp [moveHead,moveInput,Nat.min_eq_right hm,appendAction,cfg] <;> omega

#print axioms seen_length
#print axioms seen_read
#print axioms origin_read
#print axioms set_same
#print axioms seen_extend
#print axioms seen_install
#print axioms stroke_scan_symbol
#print axioms stroke_step
#print axioms scan_prefix
#print axioms jump_reject
end PaperI.ConventionalSourceGuard
