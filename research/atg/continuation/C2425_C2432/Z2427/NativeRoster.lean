import BatchController
import PaperIILoader
namespace ATG.PaperII.BatchModel.NativeRoster
open PaperI.Native
open ATG.PaperII.Loader
open ATG.PaperII.BatchModel (Raw rawIndex rawIndex_correct)

/-- All literal prefixes, including root. A nonmatching prefix returns
NO immediately; there is no query-dependent code generation. -/
def prefixes (L : List Raw) : List Raw :=
  [] :: L.flatMap (fun F => (List.range (F.length+1)).map (fun j=>F.take j))

theorem prefix_mem (L : List Raw) (F : Raw) (hF : F ∈ L) (j : Nat)
    (hj : j ≤ F.length) : F.take j ∈ prefixes L :=
  List.mem_cons.mpr (Or.inr (List.mem_flatMap.mpr
    ⟨F,hF,List.mem_map.mpr ⟨j,List.mem_range.mpr (by omega),rfl⟩⟩))

def q (L : List Raw) := (prefixes L).length+1

def loc (L : List Raw) (p : Raw) : Nat := rawIndex (prefixes L) p + 1

theorem loc_live (L : List Raw) (p : Raw) (hp : p ∈ prefixes L) : loc L p < q L := by
  have h := rawIndex_correct (prefixes L) p hp
  have hh : rawIndex (prefixes L) p < (prefixes L).length := by
    by_contra! hn
    rw [List.getElem?_eq_none hn] at h
    contradiction
  unfold loc q; omega

theorem loc_get (L : List Raw) (p : Raw) (hp : p ∈ prefixes L) :
    (prefixes L).getD (loc L p-1) [] = p := by
  simp [loc,List.getD_eq_getElem?_getD,rawIndex_correct _ _ hp]

def act (mv : Nat) : List Nat := [0,0,0,0,0,mv,1,1,1,1,1]

def row (L : List Raw) (s input : Nat) : PaperI.Native.Row :=
  if s = 0 then ⟨loc L [],act 2⟩ else
    let p := (prefixes L).getD (s-1) []
    if input = 3 then ⟨if p ∈ L then q L else q L+1,act 1⟩ else
    if input = 1 ∨ input = 2 then
      let next := p ++ [decide (input = 2)]
      if next ∈ prefixes L then ⟨loc L next,act 2⟩ else ⟨q L+1,act 1⟩
    else ⟨q L+1,act 1⟩

def code (L : List Raw) : Code :=
  ⟨q L,(List.range (q L*972)).map (fun j=>row L (j/972) (j%972/243))⟩

theorem act_legal (L : List Raw) (dest mv : Nat) (hd : dest ≤ q L+1)
    (hm : mv < 3) : rowOK .decision (q L) ⟨dest,act mv⟩ = true := by
  apply (rowOK_iff _ _ _).mpr
  refine ⟨hd,rfl,?_⟩
  intro a ha
  simp [act] at ha
  omega

theorem row_legal (L : List Raw) (s input : Nat) : rowOK .decision (q L) (row L s input) = true := by
  unfold row
  split
  · apply act_legal _ _ _ _ (by decide)
    have h := loc_live L [] (by simp [prefixes])
    omega
  · try dsimp only
    split
    · apply act_legal _ _ _ _ (by decide)
      split <;> omega
    · split
      · change rowOK .decision (q L) (if ((prefixes L).getD (s-1) []) ++ [decide (input=2)] ∈ prefixes L then ⟨loc L (((prefixes L).getD (s-1) []) ++ [decide (input=2)]),act 2⟩ else ⟨q L+1,act 1⟩) = true
        split
        · rename_i h
          apply act_legal _ _ _ _ (by decide)
          have hl := loc_live L _ h
          omega
        · exact act_legal _ _ _ (by omega) (by decide)
      · exact act_legal _ _ _ (by omega) (by decide)

theorem code_legal (L : List Raw) : Legal .decision (code L) := by
  refine ⟨by simp [code,q],by simp [code,decision_scans],?_⟩
  intro r hr
  obtain ⟨j,_,rfl⟩:=List.mem_map.mp hr
  exact row_legal L _ _

def cfg (T s hd : Nat) : Config :=
  ⟨s,hd,List.replicate 5 0,List.replicate 5 (List.replicate (T+1) 0),[]⟩

theorem initial_cfg (L : List Raw) (T : Nat) : initial .decision (some (code L)) T = cfg T 0 0 := by
  have h := (code_legal L).2.1
  have hn : (code L).rows.isEmpty = false := by
    apply List.isEmpty_eq_false_iff.mpr
    intro hh
    rw [hh] at h
    simp [decision_scans] at h
    have hq := (code_legal L).1
    omega
  simp [initial,hn,cfg,tapes]


theorem actual_row (L : List Raw) (F : Raw) (T s hd : Nat) (hs : s < q L) :
    actualRule .decision (code L) F (cfg T s hd) = row L s (inputSymbol F hd) := by
  have hidx : rowIndex .decision s (inputSymbol F hd) (scannedWork .decision (cfg T s hd)) =
    s*972 + inputSymbol F hd*243 := by
    simp [scannedWork,cfg,tapes,rowIndex,scanCode,decision_scans,List.range_succ,List.replicate_succ]
    omega
  let j:=s*972 + inputSymbol F hd*243
  have hi:=inputSymbol_bound F hd
  have hj:j<q L*972 := by dsimp [j]; omega
  have hu : j/972=s := by dsimp [j]; omega
  have hv : j%972/243=inputSymbol F hd := by dsimp [j]; omega
  unfold actualRule
  change (code L).rows.getD (rowIndex .decision s (inputSymbol F hd) _) _ = _
  rw [hidx]
  change ((List.range (q L*972)).map (fun j=>row L (j/972) (j%972/243))).getD j _=_
  simp [List.getD_eq_getElem?_getD,List.getElem?_range hj,hu,hv]

theorem act_exact (F : Raw) (T s hd dest mv : Nat) :
    applyRow .decision F (cfg T s hd) ⟨dest,act mv⟩ =
      cfg T dest (moveInput F.length hd mv) := by
  simp [applyRow,cfg,tapes,act,appendAction,moveHead,List.range_succ,List.replicate_succ]

theorem start_step (L : List Raw) (F : Raw) (T : Nat) :
    PaperI.Native.step .decision (some (code L)) F (cfg T 0 0) = cfg T (loc L []) 1 := by
  have h : 0 < q L := by simp [q]
  rw [PaperI.Native.step]
  change (if 0 < q L then applyRow .decision F (cfg T 0 0)
    (actualRule .decision (code L) F (cfg T 0 0)) else _) = _
  rw [if_pos h,actual_row L F _ _ _ h]
  simp only [row,if_true]
  rw [act_exact]
  simp [moveInput,moveHead]

theorem match_step (L : List Raw) (F : Raw) (T i : Nat)
    (hi : i < F.length) (hp : F.take i ∈ prefixes L)
    (hn : F.take (i+1) ∈ prefixes L) :
    PaperI.Native.step .decision (some (code L)) F (cfg T (loc L (F.take i)) (i+1)) =
      cfg T (loc L (F.take (i+1))) (i+2) := by
  have hs:=loc_live L _ hp
  have hnon : loc L (F.take i) ≠ 0 := by simp [loc]
  rw [PaperI.Native.step]
  change (if loc L (F.take i) < q L then applyRow .decision F _ (actualRule .decision (code L) F _) else _) = _
  rw [if_pos hs,actual_row L F _ _ _ hs]
  have hinput : inputSymbol F (i+1) = bitNat F[i]+1 := by
    simp [inputSymbol,show i+1≤F.length by omega,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]
  have hnext : F.take i ++ [F[i]] = F.take (i+1) := by
    rw [List.take_succ_eq_append_getElem hi]
  rw [row,if_neg hnon,loc_get L _ hp,hinput]
  cases hb : F[i] <;> simp [bitNat,hb,←hnext] at * <;> rw [if_pos hn,act_exact] <;> simp [moveInput,moveHead,Nat.min_eq_right (by omega : i+2≤F.length+1)]

#print axioms row_legal
#print axioms code_legal
#print axioms initial_cfg
#print axioms actual_row
#print axioms act_exact
#print axioms start_step
#print axioms match_step
end ATG.PaperII.BatchModel.NativeRoster
