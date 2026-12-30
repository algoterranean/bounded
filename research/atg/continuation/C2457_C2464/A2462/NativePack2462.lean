import LegalOnly
import PaperIIPCMListCountFull
import PaperIISourceGuardedIteration
import PaperIIPCMIndexFull
import PaperIIPCMRecordSlices
import PaperIIPCMRecordCompose

namespace ATG.PaperII.NativePack2462
open PaperI.Native PCMKernelClosure PCMRecordFields PCMRecordCompose
open PCMWordCompFull ConePack SourceGuardedIteration PCMIndexFull PCMRecordLocal
set_option maxHeartbeats 400000
def predCounter (w : Word) : Word := (nth 1 w).drop 1
theorem predCounter_rep : WRep predCounter := by
  have h := PCMRecordSlices.dropBy_rep (fun _ => [true]) (nth 1) (ProducerBasic.const_rep _) (nth_rep 1)
  have he : PCMRecordSlices.dropBy (fun _ => [true]) (nth 1) = predCounter := by
    funext w
    unfold predCounter
    by_cases h : 1≤(nth 1 w).length
    · exact PCMRecordSlices.dropBy_exact _ _ _ h
    · have hnil : nth 1 w=[] := by
        apply List.length_eq_zero_iff.mp
        omega
      simp only [PCMRecordSlices.dropBy,PCMRecordSlices.splitRaw,hnil,List.length_cons,List.length_nil,List.replicate_one,List.nil_append,List.append_nil]
      rw [PCMRight.right_semantics]
      rfl
  rwa [he] at h

def fetch (w : Word) : Word := lookup (pairRaw (predCounter w) (nth 0 w))
theorem fetch_rep : WRep fetch := wordComp lookup (fun w=>pairRaw (predCounter w) (nth 0 w)) lookup_rep (PCMPairFull.pair predCounter (nth 0) predCounter_rep (nth_rep 0))

def consOutput (f : WF) (w : Word) : Word :=
   mark (pairRaw (f (fetch w)) (nth 2 w))
theorem consOutput_rep (f : WF) (hf : WRep f) : WRep (consOutput f) := by
  exact wordComp mark (fun w=>pairRaw (f (fetch w)) (nth 2 w)) PCMMarker.marker_rep (PCMPairFull.pair (f ∘ fetch) (nth 2) (wordComp f fetch hf fetch_rep) (nth_rep 2))

def init (w : Word) : Word := encode [w,PCMListCountFull.listLength w,[true]]
theorem init_rep : WRep init := by
  change WRep (packFields [id,PCMListCountFull.listLength,fun _=>[true]])
  apply packFields_rep
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl
  · exact PCMIdentity.identity_rep
  · exact PCMListCountFull.count_rep
  · exact ProducerBasic.const_rep _

def next (p : BF) (f : WF) (w : Word) : Word :=
  encode [nth 0 w,predCounter w,if p (fetch w) then consOutput f w else nth 2 w]
theorem next_rep (p : BF) (f : WF) (hp : BRep p) (hf : WRep f) : WRep (next p f) := by
  change WRep (packFields [nth 0,predCounter,fun w=>if p (fetch w) then consOutput f w else nth 2 w])
  apply packFields_rep
  intro g hg
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl|rfl
  · exact nth_rep 0
  · exact predCounter_rep
  · exact PCMConditionalWord.ifWord_rep _ _ _ (PCMBooleanComp.boolComp p fetch hp fetch_rep) (consOutput_rep _ hf) (nth_rep 2)

def mapped (p : BF) (f : WF) (ls : List Word) : List Word := (ls.filter p).map f
def state (w : Word) (k : Nat) (ls : List Word) : Word := encode [w,U k,encode ls]

theorem next_exact (p:BF) (f:WF) (w:Word) (ls:List Word) (k:Nat) (h : decode w=some ls) (hk:k<ls.length) (out:List Word) :
    next p f (state w (k+1) out) =
      state w k (if p ls[k] then f ls[k]::out else out) := by
  have h0:nth 0 (state w (k+1) out)=w:=nth_encode _ _ (by simp)
  have h1:nth 1 (state w (k+1) out)=U (k+1):=nth_encode _ _ (by simp)
  have h2:nth 2 (state w (k+1) out)=encode out:=nth_encode _ _ (by simp)
  have hp:predCounter (state w (k+1) out)=U k:=by simp [predCounter,h1,U,List.drop_replicate]
  have hfetch:fetch (state w (k+1) out)=ls[k]:=by
    simp [fetch,lookup,h0,hp,left_pair,right_pair,h,U,hk]
  simp only [next,h0,hp,hfetch,consOutput,h2]
  unfold state
  split
  · rw [mark_pairRaw]
    rfl
  · rfl

theorem mapped_append (p:BF)(f:WF)(a b:List Word) :
    mapped p f (a++b)=mapped p f a ++ mapped p f b := by simp [mapped]

theorem recurrence_exact (p:BF)(f:WF)(w:Word)(ls:List Word)
    (h:decode w=some ls) (i:Nat)(hi:i≤ls.length):
    recurrence init (next p f) w i =
      state w (ls.length-i) (mapped p f (ls.drop (ls.length-i))) := by
  induction i with
  | zero =>
    simp [recurrence,init,state,U,PCMListCountFull.listLength,h,mapped,ConePack.encode]
  | succ i ih =>
    have hk : ls.length-(i+1)<ls.length:=by omega
    have he : ls.length-i=(ls.length-(i+1))+1:=by omega
    rw [recurrence,ih (by omega),he,next_exact p f w ls _ h hk]
    have hdrop := List.drop_eq_getElem_cons (l:=ls) hk
    rw [hdrop]
    simp only [mapped,List.filter_cons]
    split <;> simp_all

theorem mapped_bound (p:BF)(f:WF)(hf:∀ w,(f w).length≤w.length)(ls:List Word):
    (encode (mapped p f ls)).length≤(encode ls).length := by
  induction ls with
  | nil=>rfl
  | cons a ls ih=>
    by_cases h:p a=true
    · simp [mapped,h,encode_cons_length] at *
      have hh:=hf a
      omega
    · simp [mapped,Bool.eq_false_of_not_eq_true h,encode_cons_length] at *
      omega

theorem encode_drop_bound (ls:List Word)(n:Nat):
    (encode (ls.drop n)).length≤(encode ls).length := by
  induction ls generalizing n with
  | nil=>simp
  | cons a ls ih=>
    cases n with
    | zero=>simp
    | succ n=>
      rw [List.drop_succ_cons,encode_cons_length]
      have hh:=ih n
      omega

theorem recurrence_bound (p:BF)(f:WF)(hf:∀ w,(f w).length≤w.length)
    (w:Word)(i:Nat)(hi:i≤(PCMListCountFull.listLength w).length):
    (recurrence init (next p f) w i).length≤(w.length+2)^4 := by
  cases h:decode w with
  | none=>
    have hi0:i=0:=by simpa [PCMListCountFull.listLength,h] using hi
    subst i
    simp only [recurrence,init,encode_exact,List.map_cons,List.length_cons,List.length_nil,List.sum_cons,List.map_nil,List.sum_nil,PCMListCountFull.listLength,h,Option.getD_none,List.replicate_zero,List.length_replicate]
    have h8:8≤(w.length+2)^3:=(by decide:8≤2^3).trans (Nat.pow_le_pow_left (by omega) 3)
    have hmul:=Nat.mul_le_mul_right (w.length+2) h8
    rw [show (4:Nat)=3+1 by decide,Nat.pow_succ]
    omega
  | some ls=>
    have hil:i≤ls.length:=by simpa [PCMListCountFull.listLength,h] using hi
    rw [recurrence_exact p f w ls h i hil,state,encode_exact]
    have hout: (encode (mapped p f (ls.drop (ls.length-i)))).length ≤ w.length:=by
      rw [←decode_sound _ _ h]
      exact (mapped_bound _ _ hf _).trans (encode_drop_bound _ _)
    have hlen:ls.length≤w.length:=by
      rw [←decode_sound _ _ h]
      have hh:=encode_ge ls
      omega
    simp only [List.map_cons,List.map_nil,List.length_cons,List.length_nil,List.sum_cons,List.sum_nil,U,List.length_replicate]
    have h8:8≤(w.length+2)^3:=(by decide:8≤2^3).trans (Nat.pow_le_pow_left (by omega) 3)
    have hmul:=Nat.mul_le_mul_right (w.length+2) h8
    rw [show (4:Nat)=3+1 by decide,Nat.pow_succ]
    omega

def selectMap (p:BF)(f:WF)(w:Word):Word:=encode (mapped p f (decode w |>.getD []))
theorem selectMap_rep (p:BF)(f:WF)(hp:BRep p)(hf:WRep f)
    (hsize:∀ w,(f w).length≤w.length):WRep (selectMap p f) := by
  obtain ⟨g,hg,he⟩:=guarded_iteration_exact 4 init (next p f) init_rep (next_rep _ _ hp hf)
  let arg := fun w : Word => pairRaw (PCMListCountFull.listLength w) w
  have ha:WRep arg:=PCMPairFull.pair _ _ PCMListCountFull.count_rep PCMIdentity.identity_rep
  have hrep := wordComp (nth 2) (fun w=>g (arg w)) (nth_rep 2) (wordComp _ _ hg ha)
  have E:(fun w=>nth 2 (g (arg w)))=selectMap p f:=by
    funext w
    unfold arg
    have hE := he (PCMListCountFull.listLength w).length w (fun i hi=>recurrence_bound p f hsize w i hi)
    have hU : U (PCMListCountFull.listLength w).length=PCMListCountFull.listLength w := by simp [U,PCMListCountFull.listLength]
    change g (pairRaw (U (PCMListCountFull.listLength w).length) w)=_ at hE
    rw [←hU,hE]
    cases h:decode w with
    | none =>
      simp [PCMListCountFull.listLength,h,recurrence,init,selectMap,mapped]
      exact nth_encode _ _ (by simp)
    | some ls =>
      simp only [PCMListCountFull.listLength,h,Option.getD_some,List.length_replicate]
      rw [recurrence_exact p f w ls h ls.length (by omega),Nat.sub_self,List.drop_zero]
      simp only [selectMap,h,Option.getD_some,state]
      exact nth_encode _ _ (by simp)
  rwa [E] at hrep

def legalFilter : WF := selectMap legal id
theorem legalFilter_rep : WRep legalFilter :=
  selectMap_rep legal id legal_rep PCMIdentity.identity_rep (fun _=>Nat.le_refl _)
theorem legalFilter_exact (w:Word) : legalFilter w=encode (((decode w).getD []).filter legal) := by
  simp [legalFilter,selectMap,mapped]

#print axioms legal_rep
#print axioms selectMap_rep
#print axioms legalFilter_rep
#print axioms legalFilter_exact


end ATG.PaperII.NativePack2462
