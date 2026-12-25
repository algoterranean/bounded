import PaperIISourceUnaryClosure
/-! The actual source representative x ↦ unary(|x|+2) used as the
ordinary represented exponent. No pre-evaluated arbitrary source is
required; exactly one streaming scan and two genuine final outputs. -/
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
namespace ATG.PaperII.SourceDegree
open PaperI.Native ATG.PaperII.Loader ATG.PaperII.FairProducer ATG.PaperII.SourceModel
open ATG.PaperII.SourceOutputRoutine ATG.PaperII.SourceMarkerClosure ATG.PaperII.SourceEnumeration
open ATG.PaperII ATG.PaperII.SaturatedSourceHull
abbrev Bits := PaperI.Native.Bits

def row (s a : Nat) : Row :=
  if s=1 then ⟨2,[0,0,1,1,1,2]⟩
  else if a=3 then ⟨1,[0,0,1,1,1,2]⟩
  else ⟨0,[0,0,2,1,1,if a=0 then 0 else 2]⟩

def degreeCode : Code :=
  ⟨2,(List.range 72).map (fun i=>row (i/36) (i%36/9))⟩

theorem degree_legal : Legal .search degreeCode := by
  refine ⟨by decide,by decide,?_⟩
  intro r hr
  obtain ⟨i,hi,rfl⟩:=List.mem_map.mp hr
  have h:i<72:=List.mem_range.mp hi
  unfold row
  split <;> try decide
  split <;> try decide
  by_cases ha:i%36/9=0 <;> simp [ha,rowOK,fields]

def cfg (T s h z : Nat) : Config :=
  ⟨s,h,[0,0],List.replicate 2 (List.replicate (T+1) 0),List.replicate z true⟩

theorem rule_cfg (x : Bits) (T s h z : Nat) (hs:s<2) :
    actualRule .search degreeCode x (cfg T s h z)=row s (inputSymbol x h) := by
  have hw:scannedWork .search (cfg T s h z)=[0,0]:=by
    simp [scannedWork,cfg,tapes,List.range_succ,List.replicate_succ]
  have ha:=inputSymbol_bound x h
  let j:=s*36+inputSymbol x h*9
  have hj:j<72:=by dsimp [j];omega
  have hd:j/36=s:=by dsimp [j];omega
  have hm:j%36/9=inputSymbol x h:=by dsimp [j];omega
  unfold actualRule degreeCode
  rw [hw]
  have he:rowIndex .search (cfg T s h z).state (inputSymbol x (cfg T s h z).inputHead) [0,0]=j:=by
    simp [j,cfg,rowIndex,scanCode,search_scans];omega
  rw [he]
  change ((List.range 72).map (fun i=>row (i/36) (i%36/9))).getD j _=_
  simp [List.getD_eq_getElem?_getD,List.getElem?_range hj,hd,hm]

@[local simp] theorem replicate_append (n:Nat) :
    List.replicate n true++[true]=true::List.replicate n true := by
  induction n with
  | zero=>rfl
  | succ n ih=>simp [List.replicate_succ,ih]

theorem start (x : Bits) (T : Nat) :
    step .search (some degreeCode) x (cfg T 0 0 0)=cfg T 0 1 0 := by
  rw [step,if_pos (by change 0<2; decide),rule_cfg x T 0 0 0 (by decide)]
  simp [cfg,row,inputSymbol,applyRow,tapes,appendAction,moveInput,moveHead,
    List.range_succ,List.replicate_succ]

theorem advance (x : Bits) (T i : Nat) (hi:i<x.length) :
    step .search (some degreeCode) x (cfg T 0 (i+1) i)=cfg T 0 (i+2) (i+1) := by
  rw [step,if_pos (by change 0<2; decide),rule_cfg x T 0 (i+1) i (by decide)]
  have hs:inputSymbol x (i+1)=bitNat (x.getD i false)+1:=by simp [inputSymbol,show i+1≤x.length by omega]
  rw [hs]
  cases h:x.getD i false <;>
    simp [cfg,row,h,bitNat,applyRow,tapes,appendAction,moveInput,moveHead,
      Nat.min_eq_right (show i+2≤x.length+1 by omega),List.range_succ,List.replicate_succ,List.replicate_add]

theorem scan (x : Bits) (T i : Nat) (hi:i≤x.length) :
    iterate (step .search (some degreeCode) x) (cfg T 0 0 0) (i+1)=cfg T 0 (i+1) i := by
  induction i with
  | zero=>exact start x T
  | succ i ih=>rw [iterate,ih (by omega),advance x T i (by omega)]

theorem wall (x : Bits) (T : Nat) :
    step .search (some degreeCode) x (cfg T 0 (x.length+1) x.length)=cfg T 1 (x.length+1) (x.length+1) := by
  rw [step,if_pos (by change 0<2; decide),rule_cfg x T 0 _ _ (by decide)]
  simp [cfg,row,inputSymbol,applyRow,tapes,appendAction,moveInput,moveHead,
    List.range_succ,List.replicate_succ,List.replicate_add]

theorem final (x : Bits) (T : Nat) :
    step .search (some degreeCode) x (cfg T 1 (x.length+1) (x.length+1))=cfg T 2 (x.length+1) (x.length+2) := by
  rw [step,if_pos (by change 1<2; decide),rule_cfg x T 1 _ _ (by decide)]
  simp [cfg,row,inputSymbol,applyRow,tapes,appendAction,moveInput,moveHead,
    List.range_succ,List.replicate_succ,List.replicate_add]

theorem at_final (x : Bits) (T : Nat) :
    iterate (step .search (some degreeCode) x) (initial .search (some degreeCode) T) (x.length+3)=
      cfg T 2 (x.length+1) (x.length+2) := by
  have h0:initial .search (some degreeCode) T=cfg T 0 0 0:=by
    simp [initial,nonempty degree_legal,cfg,tapes]
  rw [h0,show x.length+3=(x.length+2)+1 by omega,iterate,show x.length+2=(x.length+1)+1 by omega,
    iterate,scan _ _ _ (by omega),wall,final]

def degreeRoutine : Routine where
  code:=degreeCode
  legal:=degree_legal
  coeff:=2
  degree:=1
  stops:=by
    intro x
    simp only [pow_one]
    let T:=2*(x.length+2)
    change degreeCode.q≤(iterate (step .search (some degreeCode) x) (initial .search (some degreeCode) T) T).state
    have ht:x.length+3≤T:=by dsimp [T];omega
    have he:=at_final x T
    have hs:degreeCode.q≤(iterate (step .search (some degreeCode) x) (initial .search (some degreeCode) T) (x.length+3)).state:=by rw [he]; change 2≤2; omega
    have hh:=frozen_iter degreeCode x _ (x.length+3) (T-(x.length+3)) hs
    rw [show x.length+3+(T-(x.length+3))=T by omega] at hh
    rw [hh];exact hs

theorem degree_value (x : Bits) :
    value degreeRoutine x=List.replicate (degree x) true := by
  let T:=SourceModel.budget degreeRoutine x
  have ht:x.length+3≤T:=by simp [T,SourceModel.budget,degreeRoutine];omega
  have hstop:degreeCode.q≤(iterate (step .search (some degreeCode) x) (initial .search (some degreeCode) T) (x.length+3)).state:=by
    rw [at_final]; change 2≤2; omega
  have hfirst:firstTime degreeRoutine x≤x.length+3:=by
    by_contra h
    exact Nat.not_lt_of_ge hstop (actual_live degreeRoutine x T (firstTime_spec degreeRoutine x).1 (x.length+3) (by omega))
  have hfreeze:=frozen_iter degreeCode x (initial .search (some degreeCode) T)
    (firstTime degreeRoutine x) (x.length+3-firstTime degreeRoutine x) (actual_stop degreeRoutine x T (firstTime_spec degreeRoutine x).1)
  rw [show firstTime degreeRoutine x+(x.length+3-firstTime degreeRoutine x)=x.length+3 by omega,at_final] at hfreeze
  exact (congrArg Config.output hfreeze).symm

theorem degree_rep (U : Large Bits) (g : Nat→Routine) (hg:Covers g) : RepresentedNat U g degree := by
  apply rep_saturate U g (covers_rep U g hg degreeRoutine)
  exact U.mono (fun x _=>(degree_value x).symm) U.whole

#print axioms degree_legal
#print axioms rule_cfg
#print axioms start
#print axioms advance
#print axioms scan
#print axioms wall
#print axioms final
#print axioms at_final
#print axioms degree_value
#print axioms degree_rep
end ATG.PaperII.SourceDegree
