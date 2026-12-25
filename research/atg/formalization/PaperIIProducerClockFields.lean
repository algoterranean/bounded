import PaperIIProducerPower
/-! Actual ordinary native construction of the literal time, degree and
clock rectangle fields for a certified fixed descriptor on a marked
source input. The one-hot rows are formed using genuine native unary
powers, concatenation, physical pair-projection subtraction and a fixed
finite field-list encoder. -/
set_option maxHeartbeats 3000000
namespace ATG.PaperII.ProducerClockFields
open PaperI.Native PCMKernelClosure PCMSearchTwin
open PCMNormalizeSearch (TotalRaw baseRun)
open PCMClockSplice (zeroTape zero_good read_good)
open PCMSearchPhase (run)
open PCMCutoff (iter)
open ProducerBasic (const_rep)
open PCMWordCompFull (wordComp)

theorem append_rep (f g:Word→Word) (hf:WRep f) (hg:WRep g) :
    WRep (fun x=>f x++g x) := by
  exact PCMTotalSerial.to_WRep _ (PCMTotalSerial.append _ _
    (PCMTotalSerial.append _ _ (PCMPairTransforms.field_total f hf) (PCMPairTransforms.field_total g hg))
    (by simpa [mark] using ProducerBasic.const_total []))

def zeroSpec:Spec where
  q:=1
  action _ a w v:=
    if a=3 then ⟨1,1,w,1,v,1,2⟩ else ⟨0,2,w,1,v,1,if a=0 then 0 else 1⟩
  pos:=by decide
  legal:=by intro s a w v hs ha hw hv;split <;> (try split) <;> simp [hw,hv]

theorem zeros_run (X:Word) (T i:Nat) (hi:i≤X.length):
    run zeroSpec X (cfg T 0 0 0 0 (zeroTape T) (zeroTape T) []) (i+1)=
      cfg T 0 (i+1) 0 0 (zeroTape T) (zeroTape T) (List.replicate i false) := by
  induction i with
  | zero=>
    change step .search (some (code zeroSpec)) X (cfg T 0 0 0 0 (zeroTape T) (zeroTape T) [])=_
    rw [step_live _ _ _ _ _ _ _ _ _ _ (by decide) (read_good _ _ (zero_good _)) (read_good _ _ (zero_good _))]
    simp [zeroSpec,inputSymbol,moveInput,moveHead,appendAction]
  | succ i ih=>
    change step .search (some (code zeroSpec)) X (run zeroSpec X (cfg T 0 0 0 0 (zeroTape T) (zeroTape T) []) (i+1))=_
    rw [ih (by omega),step_live _ _ _ _ _ _ _ _ _ _ (by decide) (read_good _ _ (zero_good _)) (read_good _ _ (zero_good _))]
    have ha:inputSymbol X (i+1)≠0∧inputSymbol X (i+1)≠3:=by
      simp [inputSymbol,show i+1≤X.length by omega,bitNat];split <;> decide
    have rep:∀ n,List.replicate (n+1) false=List.replicate n false++[false]:=by
      intro n
      induction n with
      | zero=>rfl
      | succ n ih=>change false::List.replicate (n+1) false=false::(List.replicate n false++[false]);rw [ih]
    simp [zeroSpec,ha.1,ha.2,moveInput,moveHead,appendAction,Nat.min_eq_right (show i+2≤X.length+1 by omega),rep i]

theorem zeros_rep : WRep (fun X=>List.replicate X.length false) := by
  apply PCMTotalSerial.to_WRep
  refine ⟨zeroSpec,1,by decide,?_⟩
  intro X T hT
  have he:run zeroSpec X (cfg T 0 0 0 0 (zeroTape T) (zeroTape T) []) (X.length+2)=
      cfg T zeroSpec.q (X.length+1) 0 0 (zeroTape T) (zeroTape T) (mark (List.replicate X.length false)):=by
    change step .search (some (code zeroSpec)) X
      (run zeroSpec X (cfg T 0 0 0 0 (zeroTape T) (zeroTape T) []) (X.length+1))=_
    rw [zeros_run _ _ _ (by omega),step_live _ _ _ _ _ _ _ _ _ _
      (by decide) (read_good _ _ (zero_good _)) (read_good _ _ (zero_good _))]
    simp [zeroSpec,inputSymbol,moveInput,moveHead,appendAction,mark]
  refine ⟨X.length+2,by simp,?_,?_⟩
  · change (run zeroSpec X (cfg T 0 0 0 0 (zeroTape T) (zeroTape T) []) (X.length+2)).state=_
    rw [he];rfl
  · change (run zeroSpec X (cfg T 0 0 0 0 (zeroTape T) (zeroTape T) []) (X.length+2)).output=_
    rw [he];rfl

theorem zerosOf (f:Word→Word) (hf:WRep f) : WRep (fun x=>List.replicate (f x).length false):=
  wordComp (fun X=>List.replicate X.length false) f zeros_rep hf

theorem unary_sub (a b:Nat) (hab:a≤b) :
    right (List.replicate a true++[false]++List.replicate b true)=List.replicate (b-a) true := by
  have h:List.replicate b true=List.replicate a true++List.replicate (b-a) true:=by
    rw [←List.replicate_add,show a+(b-a)=b by omega]
  have he:List.replicate a true++[false]++List.replicate b true=
      pairRaw (List.replicate a true) (List.replicate (b-a) true):=by
    unfold pairRaw RawParser.pairEncode
    simp [mark,unmark,h,List.append_assoc]
  rw [he,right_pair]

theorem unarySub_rep (f g:Word→Nat) (hf:WRep (fun X=>List.replicate (f X) true))
    (hg:WRep (fun X=>List.replicate (g X) true)) (h:∀ X,f X≤g X) :
    WRep (fun X=>List.replicate (g X-f X) true) := by
  have hraw:=append_rep _ _ (append_rep _ _ hf (const_rep [false])) hg
  have hr:=wordComp right _ PCMRight.right_rep hraw
  have he:(fun X=>right ((List.replicate (f X) true++[false])++List.replicate (g X) true))=
      (fun X=>List.replicate (g X-f X) true):=funext fun X=>unary_sub _ _ (h X)
  rw [←he];exact hr

theorem oneHot_split (τ v:Nat) (hv:v≤τ) :
    ClockRecord.oneHot τ v=List.replicate v false++[true]++List.replicate (τ-v) false := by
  refine List.ext_getElem ?_ ?_
  · simp [ClockRecord.oneHot];omega
  · intro j hj h'
    have hj':j<τ+1:=by simpa [ClockRecord.oneHot] using hj
    simp only [ClockRecord.oneHot,List.getElem_map,List.getElem_range]
    by_cases hl:j<v
    · have hlt:j<(List.replicate v false++[true]).length:=by simp;omega
      simp [List.getElem_append_left,hlt,hl,show j≠v by omega]
    · by_cases he:j=v
      · subst j
        simp [List.getElem_append_left,List.getElem_append_right]
      · have hgt:v<j:=by omega
        have hlt:(List.replicate v false++[true]).length≤j:=by simp;omega
        rw [List.getElem_append_right hlt]
        simp [he]

theorem oneHot_rep (τ v:Word→Nat)
    (hτ:WRep (fun X=>List.replicate (τ X) true)) (hv:WRep (fun X=>List.replicate (v X) true))
    (hle:∀ X,v X≤τ X) :
    WRep (fun X=>ClockRecord.oneHot (τ X) (v X)) := by
  have hsub:=unarySub_rep v τ hv hτ hle
  have hz1:=zerosOf _ hv
  have hz2:=zerosOf _ hsub
  have h:=append_rep _ _ (append_rep _ _ hz1 (const_rep [true])) hz2
  have he:(fun X=>ClockRecord.oneHot (τ X) (v X))=
      (fun X=>List.replicate (v X) false++[true]++List.replicate (τ X-v X) false):=funext fun X=>oneHot_split _ _ (hle X)
  rw [he]
  simpa using h

theorem clockRow (d j:Nat) (hj:j≤d):
    WRep (fun X=>ClockRecord.oneHot (((X.length+2)^d)+1) ((X.length+2)^j)) := by
  let τ:=fun X:Word=>(X.length+2)^d+1
  let v:=fun X:Word=>(X.length+2)^j
  have hτ:WRep (fun X=>List.replicate (τ X) true):=by
    have h:=append_rep _ _ (ProducerPower.power_rep d) (const_rep [true])
    have he:(fun X=>List.replicate (τ X) true)=(fun X=>List.replicate ((X.length+2)^d) true++[true]):=by
      funext X; exact PCMTablesTail.rep_tail _
    rwa [he]
  exact oneHot_rep τ v hτ (ProducerPower.power_rep j) (fun X=>by
    have hh: v X≤(X.length+2)^d:=Nat.pow_le_pow_right (by omega) hj
    dsimp [τ];omega)

theorem clockRectangle (d:Nat):
    WRep (fun X=>ConePack.encode (ClockRecord.rectangle (X.length+2) ((X.length+2)^d+1) d)) := by
  let fs:List (Word→Word):=(List.range (d+1)).map fun j X=>ClockRecord.oneHot ((X.length+2)^d+1) ((X.length+2)^j)
  have hfs:∀ f∈fs,WRep f:=by
    intro f hf
    obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hf
    exact clockRow d j (by have:=List.mem_range.mp hj;omega)
  have h:=ProducerAssembly.finite_list_rep fs hfs
  have he:(fun X=>ConePack.encode (ClockRecord.rectangle (X.length+2) ((X.length+2)^d+1) d))=
      (fun X=>ConePack.encode (fs.map (fun f=>f X))):=by
    funext X
    unfold ClockRecord.rectangle fs
    simp only [List.map_map,Function.comp_def]
    congr 1
    apply List.map_congr_left
    intro j hj
    have hj':j≤d:=by have:=List.mem_range.mp hj;omega
    have hpow:(X.length+2)^j≤(X.length+2)^d:=Nat.pow_le_pow_right (by omega) hj'
    rw [cappedValue_eq _ _ _ (by omega) (by omega),Nat.min_eq_right (by omega)]
  rwa [he]
#print axioms append_rep
#print axioms zeros_run
#print axioms zeros_rep
#print axioms zerosOf
#print axioms unary_sub
#print axioms unarySub_rep
#print axioms oneHot_split
#print axioms oneHot_rep
#print axioms clockRow
#print axioms clockRectangle
end ATG.PaperII.ProducerClockFields
