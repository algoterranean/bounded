import PaperIIPCMNativeUnpair1065
/-! Literal squarePrefix address order for the variable list of source
stages. Nat.pair orders each shell slightly differently; the actual
native decoder corrects this order, including the changed diagonal. -/
set_option maxHeartbeats 450000
namespace ATG.PaperII.PCMSquareOrdinal1065
open PaperI.Native PCMKernelClosure PCMRecordFields PCMRecordCompose
open PCMRecordLocal PCMRecordHeadStep PCMNativeUnpair1065 ConePack
open FiniteFairIndices PCMWordCompFull

def adjust (p:Nat×Nat):Nat×Nat:=
  if p.1<p.2 then p else if p.2=0 then (p.1,p.1) else (p.1,p.2-1)
def entry (j:Nat):Nat×Nat:=adjust (Nat.unpair j)

theorem entry_first (n i:Nat)(hi:i≤n):entry (n*n+i)=(i,n):=by
  by_cases h:i<n
  · have he:Nat.pair i n=n*n+i:=by simp [Nat.pair,h]
    rw [←he,entry,Nat.unpair_pair]
    simp [adjust,h]
  · have he:i=n:=by omega
    subst i
    have he:Nat.pair n 0=n*n+n:=by simp [Nat.pair]
    rw [←he,entry,Nat.unpair_pair]
    simp [adjust]

theorem entry_second (n j:Nat)(hj:j<n):entry (n*n+n+1+j)=(n,j):=by
  have he:Nat.pair n (j+1)=n*n+n+1+j:=by
    rw [Nat.pair,if_neg (by omega : ¬n<j+1)]
    omega
  rw [←he,entry,Nat.unpair_pair]
  simp [adjust,show ¬n<j+1 by omega]

theorem shell_get (n i:Nat)(hi:i<2*n+1):(shell n)[i]?=some (entry (n*n+i)):=by
  by_cases h:i<n+1
  · unfold shell
    rw [List.getElem?_append_left (by simp;omega)]
    simp [List.getElem?_map,List.getElem?_range,h,entry_first n i (by omega)]
  · unfold shell
    rw [List.getElem?_append_right (by simp;omega)]
    simp only [List.length_map,List.length_range,List.getElem?_map]
    have hj:i-(n+1)<n:=by omega
    have he:n*n+i=n*n+n+1+(i-(n+1)):=by omega
    rw [List.getElem?_range hj,Option.map_some,he,entry_second _ _ hj]

theorem square_get (n i:Nat)(hi:i<n*n):(squarePrefix n)[i]?=some (entry i):=by
  induction n with
  | zero=>omega
  | succ n ih=>
    rw [squarePrefix]
    by_cases h:i<n*n
    · rw [List.getElem?_append_left (by rw [square_length];exact h)]
      exact ih h
    · rw [List.getElem?_append_right (by rw [square_length];omega),square_length]
      have hh:i-n*n<2*n+1:=by
        have he:(n+1)*(n+1)=n*n+2*n+1:=by ring
        rw [he] at hi
        omega
      rw [shell_get n (i-n*n) hh]
      rw [show n*n+(i-n*n)=i by omega]

def dec (w:Word):Word:=predWord (nth 1 w)
theorem dec_rep:WRep dec:=wordComp predWord (nth 1) predWord_rep (nth_rep 1)

def adjustWord (w:Word):Word:=
  if less (nth 0) (nth 1) w then w else
  if eqConst [] (nth 1 w) then packFields [nth 0,nth 0] w
  else packFields [nth 0,dec] w

theorem adjust_rep:WRep adjustWord:=by
  have h (a b:Word→Word)(ha:WRep a)(hb:WRep b):WRep (packFields [a,b]):=by
    apply packFields_rep
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl <;> assumption
  exact PCMConditionalWord.ifWord_rep _ _ _ (less_rep _ _ (nth_rep 0) (nth_rep 1))
    PCMIdentity.identity_rep (PCMConditionalWord.ifWord_rep _ _ _
      (PCMBooleanComp.boolComp _ _ (eqConst_rep []) (nth_rep 1))
      (h _ _ (nth_rep 0) (nth_rep 0)) (h _ _ (nth_rep 0) dec_rep))

theorem adjust_exact (a b:Nat):
    adjustWord (encoded a b)=encoded (adjust (a,b)).1 (adjust (a,b)).2:=by
  have h0:nth 0 (encoded a b)=U a:=nth_encode _ _ (by simp)
  have h1:nth 1 (encoded a b)=U b:=nth_encode _ _ (by simp)
  have hl:less (nth 0) (nth 1) (encoded a b)=true ↔ a<b:=by simp [less_exact,h0,h1,U]
  have hz:eqConst [] (nth 1 (encoded a b))=true ↔ b=0:=by simp [eqConst,h1,U]
  have hd:dec (encoded a b)=U (b-1):=by
    rw [dec,h1,predWord_tail]
    cases b <;> rfl
  unfold adjustWord
  by_cases h:a<b
  · rw [if_pos (hl.mpr h)];simp [adjust,h]
  · rw [if_neg (fun e=>h (hl.mp e))]
    by_cases h':b=0
    · rw [if_pos (hz.mpr h')]
      simp only [packFields,List.map_cons,List.map_nil,h0,adjust,if_neg h,if_pos h']
      rfl
    · rw [if_neg (fun e=>h' (hz.mp e))]
      simp only [packFields,List.map_cons,List.map_nil,h0,hd,adjust,if_neg h,if_neg h']
      rfl

theorem entry_native:WRep (fun x=>encoded (entry x.length).1 (entry x.length).2):=by
  have h:=wordComp adjustWord (fun x=>encoded (Nat.unpair x.length).1 (Nat.unpair x.length).2)
    adjust_rep unpair_native
  have e:(fun x:Word=>adjustWord (encoded (Nat.unpair x.length).1 (Nat.unpair x.length).2))=
    fun x:Word=>encoded (entry x.length).1 (entry x.length).2:=by
    funext x
    rw [adjust_exact]
    rfl
  rwa [e] at h

#print axioms entry_first
#print axioms entry_second
#print axioms shell_get
#print axioms square_get
#print axioms dec_rep
#print axioms adjust_rep
#print axioms adjust_exact
#print axioms entry_native
end ATG.PaperII.PCMSquareOrdinal1065
