import PaperIVBalancedTypedCircuit1087

namespace ATG.PaperIVBalanced1087
open ATG.TwoSorted FullFormula ATG.StandardV0 ATGPaperIIIV0Arith
open PaperIVBalanced1079 PaperIVBalanced1080 PaperIVBalanced1081 PaperIVBalanced1083 PaperIVBalanced1085
open SparsePLSPoint

def nextCode {n k l w:Nat} (L:LOC n k l w) (i:Nat) : Nat :=
  if h0:i=0 then 0 else if h:i≤n then codeWire (outputWire (L.nout ⟨i-1,by omega⟩)) else 0

def costCode {n k l w:Nat} (L:LOC n k l w) (i:Nat) : Nat :=
  if h:i<w then codeWire (outputWire (L.cout ⟨i,h⟩)) else 0

def nextSelector {n k l w:Nat} (L:LOC n k l w) : stdCanonical.Str :=
  tableWord (sourceR n k) (n+1) (nextCode L)
def costSelector {n k l w:Nat} (L:LOC n k l w) : stdCanonical.Str :=
  tableWord (sourceR n l) w (costCode L)

theorem nextCode_bound {n k l w:Nat} (L:LOC n k l w) (i:Nat) :
    nextCode L i≤sourceR n k := by
  unfold nextCode
  split
  · omega
  split
  · exact Nat.le_of_lt (codeWire_bound _)
  · omega

theorem costCode_bound {n k l w:Nat} (L:LOC n k l w) (i:Nat) :
    costCode L i≤sourceR n l := by
  unfold costCode
  split
  · exact Nat.le_of_lt (codeWire_bound _)
  · omega

theorem next_selector_bit {n k l w:Nat} (L:LOC n k l w) (i v:Nat) (hi:i≤n) (hv:v≤sourceR n k) :
    tableM stdCanonical (sourceR n k) i v (nextSelector L) ↔ v=nextCode L i :=
  table_word_exact _ _ _ _ _ (by omega) hv

theorem cost_selector_bit {n k l w:Nat} (L:LOC n k l w) (i v:Nat) (hi:i<w) (hv:v≤sourceR n l) :
    tableM stdCanonical (sourceR n l) i v (costSelector L) ↔ v=costCode L i :=
  table_word_exact _ _ _ _ _ hi hv

theorem next_selector_WF {n k l w:Nat} (L:LOC n k l w) :
    SelectorWF stdCanonical (sourceR n k) n (nextSelector L) := by
  intro i hi
  have h:=nextCode_bound L i
  exact ⟨nextCode L i,h,(next_selector_bit L i _ hi h).mpr rfl,
    fun v hv ht=>(next_selector_bit L i v hi hv).mp ht⟩

theorem cost_selector_WF {n k l w:Nat} (L:LOC n k l w) :
    PrefixSelectorWF stdCanonical (sourceR n l) w (costSelector L) := by
  intro i hi
  have hi':Nat.lt i w:=Nat.lt_of_le_of_ne hi.1 hi.2
  have h:=costCode_bound L i
  exact ⟨costCode L i,h,(cost_selector_bit L i _ hi' h).mpr rfl,
    fun v hv ht=>(cost_selector_bit L i v hi' hv).mp ht⟩

theorem next_chart {n k l w:Nat} (L:LOC n k l w) :
    tableM stdCanonical (sourceR n k) stdCanonical.zero stdCanonical.zero (nextSelector L) :=
  (next_selector_bit L 0 0 (Nat.zero_le _) (Nat.zero_le _)).mpr rfl

theorem nextCode_index {n k l w:Nat} (L:LOC n k l w) (i:Fin n) :
    nextCode L (i.val+1)=codeWire (outputWire (L.nout i)) := by
  have h0:i.val+1≠0:=by omega
  have h1:i.val+1≤n:=by omega
  simp [nextCode,h0,h1]

theorem costCode_index {n k l w:Nat} (L:LOC n k l w) (i:Fin w) :
    costCode L i.val=codeWire (outputWire (L.cout i)) := by
  simp [costCode,i.isLt]

theorem cost_selected_exact {n k l w:Nat} (L:LOC n k l w) (W:stdCanonical.Str) (i:Nat) (hi:i<w) :
    SelectedBit stdCanonical (sourceR n l) i (costSelector L) W ↔
      readNat W (codeWire (outputWire (L.cout ⟨i,hi⟩)))=true := by
  let v:=codeWire (outputWire (L.cout ⟨i,hi⟩))
  have hv: v≤sourceR n l:=Nat.le_of_lt (codeWire_bound _)
  have he:=costCode_index L ⟨i,hi⟩
  have hs:tableM stdCanonical (sourceR n l) i v (costSelector L):=(cost_selector_bit L i v hi hv).mpr he.symm
  constructor
  · rintro ⟨a,ha,hsel,hbit⟩
    have he':a=v:=(cost_selector_bit L i a hi ha).mp hsel |>.trans he
    change readNat W a=true at hbit
    rwa [he'] at hbit
  · exact fun h=>⟨v,hv,hs,h⟩

theorem actual_cost_eval {n k l w:Nat} (L:LOC n k l w) (W:stdCanonical.Str)
    (hW:GateWitness stdCanonical (sourceR n l) (sourceM n l) (sourceDescriptor L.C) W) (i:Nat) (hi:i<w) :
    SelectedBit stdCanonical (sourceR n l) i (costSelector L) W ↔
      (L.cost (readInput n W)).getD i false=true := by
  rw [cost_selected_exact L W i hi,source_witness_eval L.C W hW]
  simp [LOC.cost,List.getD,List.getElem?_ofFn,hi]

theorem original_cost_lexical {n k l w:Nat} (L:LOC n k l w) (A B:stdCanonical.Str)
    (hA:GateWitness stdCanonical (sourceR n l) (sourceM n l) (sourceDescriptor L.C) A)
    (hB:GateWitness stdCanonical (sourceR n l) (sourceM n l) (sourceDescriptor L.C) B) :
    OriginalCostLess stdCanonical (sourceR n l) w (costSelector L) A B ↔
      LexLess PaperI.NativeFormula.listModel (L.cost (readInput n A)) (L.cost (readInput n B)) w := by
  constructor
  · rintro ⟨j,hj,ha,hb,he⟩
    have hj':Nat.lt j w:=Nat.lt_of_le_of_ne hj.1 hj.2
    refine ⟨j,hj,fun hh=>ha ((actual_cost_eval L A hA j hj').mpr hh),(actual_cost_eval L B hB j hj').mp hb,?_⟩
    intro k hk hjk
    have hk':Nat.lt k w:=Nat.lt_of_le_of_ne hk.1 hk.2
    exact ((actual_cost_eval L A hA k hk').symm.trans (he k hk hjk)).trans (actual_cost_eval L B hB k hk')
  · rintro ⟨j,hj,ha,hb,he⟩
    have hj':Nat.lt j w:=Nat.lt_of_le_of_ne hj.1 hj.2
    refine ⟨j,hj,fun hh=>ha ((actual_cost_eval L A hA j hj').mp hh),(actual_cost_eval L B hB j hj').mpr hb,?_⟩
    intro k hk hjk
    have hk':Nat.lt k w:=Nat.lt_of_le_of_ne hk.1 hk.2
    exact ((actual_cost_eval L A hA k hk').trans (he k hk hjk)).trans (actual_cost_eval L B hB k hk').symm

end ATG.PaperIVBalanced1087
