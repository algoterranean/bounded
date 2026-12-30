import CappedSourceResult
/-! Actual physical source-status wrapper. Retain all original search
rows and make its two original terminal labels into live flag writers.
Append one bit in the actual running output; preserve both physical
tapes and all heads. The new common terminal is a genuine source YES.
Timeout is still represented by no terminal, not by an output suffix. -/
namespace ATG.PaperII.PhysicalSourceFlag1300
open PaperI.Native ATG.PaperII.Loader ATG.PaperII.CanonicalDeadline1284
open ATG.PaperII.CappedSourceResult1292
open ATG.PaperII.PositiveNativeRecord1276.Standalone (iterate firstTerminal firstTerminal_exact)

def flagRow (q j:Nat) (b:Bool):Row:=
  ⟨q+2,[j/3%3,j%3,1,1,1,if b then 2 else 1]⟩

def flagBlock (q:Nat) (b:Bool):List Row:=
  (List.range 36).map (fun j=>flagRow q j b)

def flagged (H:Code):Code:=
  ⟨H.q+2,H.rows++flagBlock H.q true++flagBlock H.q false⟩

theorem flagRow_legal (q j:Nat) (b:Bool):
    rowOK .search (q+2) (flagRow q j b)=true:=by
  apply (rowOK_iff _ _ _).mpr
  refine ⟨by simp [flagRow],rfl,?_⟩
  have h0:j/3%3<3:=Nat.mod_lt _ (by decide)
  have h1:j%3<3:=Nat.mod_lt _ (by decide)
  cases b <;> simp [flagRow,h0,h1]

theorem flagged_legal (H:Code) (hH:Legal .search H):Legal .search (flagged H):=by
  refine ⟨by simp [flagged],?_,?_⟩
  · have h:=hH.2.1
    rw [search_scans] at h
    simp [flagged,flagBlock,search_scans,h]
    omega
  · intro r hr
    simp only [flagged,List.mem_append] at hr
    rcases hr with (hr|hr)|hr
    · have h:rowOK .search H.q r=true:=hH.2.2 r hr
      obtain ⟨hd,hl,ha⟩:=(rowOK_iff _ _ _).mp h
      apply (rowOK_iff _ _ _).mpr
      exact ⟨by change r.dest≤H.q+2+1;omega,hl,ha⟩
    · obtain ⟨j,_,rfl⟩:=List.mem_map.mp hr
      exact flagRow_legal H.q j true
    · obtain ⟨j,_,rfl⟩:=List.mem_map.mp hr
      exact flagRow_legal H.q j false

theorem flagged_origin (H:Code) (B:Nat) (hH:Legal .search H):
    initial .search (some (flagged H)) B=initial .search (some H) B:=by
  have hn:H.rows≠[]:=by
    intro he
    have h:=hH.2.1
    rw [he,search_scans] at h
    simp at h
    have hp:=hH.1
    omega
  have hn':(flagged H).rows≠[]:=by simp [flagged,flagBlock]
  simp [initial,hn,hn']

theorem flagged_rule_old (H:Code) (x:Bits) (B i:Nat) (c:Config)
    (hH:Legal .search H) (hi:Inv .search (some H) x B i c)
    (hl:c.state<H.q):
    actualRule .search (flagged H) x c=actualRule .search H x c:=by
  have hidx:=rowIndex_bound .search H.q c.state (inputSymbol x c.inputHead)
    (scannedWork .search c) hl (inputSymbol_bound _ _) (by simp [scannedWork]) (inv_scanned hi)
  have hb:rowIndex .search c.state (inputSymbol x c.inputHead) (scannedWork .search c)<H.rows.length:=by
    rwa [hH.2.1]
  unfold actualRule flagged
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_left (by simp; omega),List.getElem?_append_left hb]
  simp [List.getElem?_eq_getElem hb]

theorem flagged_step_old (H:Code) (x:Bits) (B i:Nat) (c:Config)
    (hH:Legal .search H) (hi:Inv .search (some H) x B i c) (hl:c.state<H.q):
    step .search (some (flagged H)) x c=step .search (some H) x c:=by
  have hh:c.state<(flagged H).q:=by change c.state<H.q+2;omega
  simp only [step,hl,hh,if_pos,flagged_rule_old H x B i c hH hi hl]

theorem flag_prefix (H:Code) (x:Bits) (B t:Nat) (hH:Legal .search H)
    (hlive:∀ i<t,(sourceAt H x B i).state<H.q):
    sourceAt (flagged H) x B t=sourceAt H x B t:=by
  induction t with
  | zero=>exact flagged_origin H B hH
  | succ t ih=>
    have hp:=ih (fun i hi=>hlive i (by omega))
    change step .search (some (flagged H)) x (sourceAt (flagged H) x B t)=
      step .search (some H) x (sourceAt H x B t)
    rw [hp]
    exact flagged_step_old H x B t _ hH
      (iterate_inv .search H x B t (serialize_exact _ _ hH)) (hlive t (by omega))

theorem list_set_self (xs:List Nat) (j:Nat):
    xs.set j (xs.getD j 0)=xs:=by
  by_cases hj:j<xs.length
  · rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj]
    exact List.set_getElem_self hj
  · exact List.set_eq_of_length_le (by omega)

def statusCfg (H:Code) (c:Config) (b:Bool):Config:=
  {c with state:=H.q+2, output:=c.output++[b]}

theorem flag_rule_terminal (H:Code) (x:Bits) (B i:Nat) (c:Config) (b:Bool)
    (hH:Legal .search H) (hi:Inv .search (some H) x B i c)
    (hs:c.state=(if b then H.q else H.q+1)):
    actualRule .search (flagged H) x c=
      ⟨H.q+2,[(c.workCells.getD 0 []).getD (c.workHeads.getD 0 0) 0,
        (c.workCells.getD 1 []).getD (c.workHeads.getD 1 0) 0,1,1,1,if b then 2 else 1]⟩:=by
  let a:=(c.workCells.getD 0 []).getD (c.workHeads.getD 0 0) 0
  let z:=(c.workCells.getD 1 []).getD (c.workHeads.getD 1 0) 0
  have hsc:scannedWork .search c=[a,z]:=by simp [scannedWork,tapes,List.range_succ,a,z]
  have hv:=inv_scanned hi
  rw [hsc] at hv
  have ha:a<3:=hv _ (by simp)
  have hz:z<3:=hv _ (by simp)
  let j:=inputSymbol x c.inputHead*9+a*3+z
  have hj:j<36:=by have h:=inputSymbol_bound x c.inputHead;dsimp [j];omega
  have hdecode0:j/3%3=a:=by dsimp [j];omega
  have hdecode1:j%3=z:=by dsimp [j];omega
  have hlen:H.rows.length=H.q*36:=by simpa [search_scans] using hH.2.1
  have hidx:rowIndex .search c.state (inputSymbol x c.inputHead) (scannedWork .search c)=
      c.state*36+j:=by simp [rowIndex,search_scans,hsc,scanCode,j];omega
  unfold actualRule
  rw [hidx,hs]
  cases b
  · change ((H.rows++flagBlock H.q true)++flagBlock H.q false).getD
      ((H.q+1)*36+j) _=_
    simp only [List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by simp [flagBlock,hlen];omega)]
    rw [show (H.q+1)*36+j-(H.rows++flagBlock H.q true).length=j by simp [flagBlock,hlen];omega]
    simp [flagBlock,List.getElem?_map,List.getElem?_range hj,flagRow,hdecode0,hdecode1,a,z]
  · change ((H.rows++flagBlock H.q true)++flagBlock H.q false).getD
      (H.q*36+j) _=_
    simp only [List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_left (by simp [flagBlock,hlen];omega),List.getElem?_append_right (by omega)]
    rw [show H.q*36+j-H.rows.length=j by omega]
    simp [flagBlock,List.getElem?_map,List.getElem?_range hj,flagRow,hdecode0,hdecode1,a,z]

theorem flag_step_terminal (H:Code) (x:Bits) (B i:Nat) (c:Config) (b:Bool)
    (hH:Legal .search H) (hi:Inv .search (some H) x B i c)
    (hs:c.state=(if b then H.q else H.q+1)):
    step .search (some (flagged H)) x c=statusCfg H c b:=by
  have hl:c.state<(flagged H).q:=by change c.state<H.q+2; cases b <;> simp at hs <;> omega
  have hin:=hi.2.1
  have hh:=hi.2.2.1
  have hc:=hi.2.2.2.2.1
  rw [step,if_pos hl,flag_rule_terminal H x B i c b hH hi hs]
  have hHeads:c.workHeads=[c.workHeads.getD 0 0,c.workHeads.getD 1 0]:=by
    have h:c.workHeads.length=2:=hh
    cases he:c.workHeads with
    | nil=>simp [he] at h
    | cons a as=>
      cases he':as with
      | nil=>simp [he,he'] at h
      | cons z zs=>
        have hnil:zs=[]:=by simpa [he,he'] using h
        simp [hnil]
  have hCells:c.workCells=[c.workCells.getD 0 [],c.workCells.getD 1 []]:=by
    have h:c.workCells.length=2:=hc
    cases he:c.workCells with
    | nil=>simp [he] at h
    | cons a as=>
      cases he':as with
      | nil=>simp [he,he'] at h
      | cons z zs=>
        have hnil:zs=[]:=by simpa [he,he'] using h
        simp [hnil]
  cases b <;>
    simp [applyRow,statusCfg,tapes,List.range_succ,moveInput,moveHead,
      appendAction,Nat.min_eq_right hin]
  all_goals
    constructor
    · exact hHeads.symm
    · change [(c.workCells.getD 0 []).set (c.workHeads.getD 0 0)
          ((c.workCells.getD 0 []).getD (c.workHeads.getD 0 0) 0),
        (c.workCells.getD 1 []).set (c.workHeads.getD 1 0)
          ((c.workCells.getD 1 []).getD (c.workHeads.getD 1 0) 0)]=c.workCells
      rw [list_set_self,list_set_self]
      exact hCells.symm


/-- Exactly one extra actual transition after original first terminal.
All predecessor rows remain live in the flagged controller. -/
theorem flag_first (H:Code) (x:Bits) (B t:Nat) (hH:Legal .search H)
    (hfirst:sourceFirst H x B=some t) (ht:t<B):
    sourceFirst (flagged H) x B=some (t+1) ∧
      sourceAt (flagged H) x B (t+1)=
        statusCfg H (sourceAt H x B t) (decide ((sourceAt H x B t).state=H.q)):=by
  obtain ⟨_,hend,hlive⟩:=(firstTerminal_exact
    (step .search (some H) x) H.q (initial .search (some H) B) B t).mp hfirst
  let c:=sourceAt H x B t
  let b:=decide (c.state=H.q)
  have hInv:Inv .search (some H) x B t c:=
    iterate_inv .search H x B t (serialize_exact _ _ hH)
  have hmax:c.state≤H.q+1:=hInv.1
  have hterm:H.q≤c.state:=hend
  have hstatus:c.state=(if b then H.q else H.q+1):=by
    unfold b
    by_cases h:c.state=H.q
    · simp [h]
    · simp [h]; omega
  have hprefix:sourceAt (flagged H) x B t=c:=flag_prefix H x B t hH hlive
  have hstep:sourceAt (flagged H) x B (t+1)=statusCfg H c b:=by
    change step .search (some (flagged H)) x (sourceAt (flagged H) x B t)=_
    rw [hprefix]
    exact flag_step_terminal H x B t c b hH hInv hstatus
  refine ⟨?_,hstep⟩
  apply (firstTerminal_exact (step .search (some (flagged H)) x) (flagged H).q
    (initial .search (some (flagged H)) B) B (t+1)).mpr
  refine ⟨by omega,?_,?_⟩
  · change (flagged H).q≤(sourceAt (flagged H) x B (t+1)).state
    rw [hstep]
    exact Nat.le_refl _
  · intro i hi
    have hip:sourceAt (flagged H) x B i=sourceAt H x B i:=
      flag_prefix H x B i hH (fun j hj=>hlive j (by omega))
    change (sourceAt (flagged H) x B i).state<(flagged H).q
    rw [hip]
    have hI:=iterate_inv .search H x B i (serialize_exact _ _ hH)
    have hmax':(sourceAt H x B i).state≤H.q+1:=hI.1
    change (sourceAt H x B i).state<H.q+2
    omega

def decodeStatus (w:Bits):Option Bits:=
  match w.reverse with
  | true::rest=>some rest.reverse
  | _=>none

theorem decodeStatus_append (a:Bits) (b:Bool):
    decodeStatus (a++[b])=(if b then some a else none):=by
  cases b <;> simp [decodeStatus,List.reverse_append]

/-- Exact physical option decode at a budget one tick greater than
the original source budget. This includes timeout at the last old
step, and never decodes an arbitrary partial output as the flag. -/
theorem flag_option_exact (H:Code) (x:Bits) (L:Nat) (hH:Legal .search H):
    (sourceResult (flagged H) x (L+1)).bind decodeStatus=sourceResult H x L:=by
  let B:=L+1
  cases he:sourceFirst H x L with
  | none=>
    have hl:(sourceAt H x L L).state<H.q:=by
      by_cases h:(sourceAt H x L L).state<H.q
      · exact h
      · obtain ⟨t,ht⟩:=firstTerminal_exists (step .search (some H) x) H.q
          (initial .search (some H) L) L (Nat.le_of_not_gt h)
        change sourceFirst H x L=some t at ht
        rw [he] at ht
        contradiction
    have hlive (i:Nat) (hi:i<B):(sourceAt H x B i).state<H.q:=by
      have hp:=source_pad H x B L i hH (by dsimp [B];omega) (by dsimp [B] at hi;omega)
      have hps:(sourceAt H x B i).state=(sourceAt H x L i).state:=by
        have h:=congrArg Config.state hp
        exact h
      rw [hps]
      by_cases hh:(sourceAt H x L i).state<H.q
      · exact hh
      · have hstay:=source_stays H x L i L (by dsimp [B] at hi;omega) (Nat.le_of_not_gt hh)
        have heq:=congrArg Config.state hstay
        omega
    have hprefix:=flag_prefix H x B B hH hlive
    have hi:=iterate_inv .search H x B B (serialize_exact _ _ hH)
    have hh:(sourceAt H x B B).state≤H.q+1:=hi.1
    have hnot:(sourceAt (flagged H) x B B).state≠(flagged H).q:=by
      rw [hprefix]
      change (sourceAt H x B B).state≠H.q+2
      omega
    have hn:(sourceAt H x L L).state≠H.q:=by omega
    change (sourceResult (flagged H) x B).bind decodeStatus=_
    simp [sourceResult,hnot,hn]
  | some t=>
    have ⟨ht,hr⟩:=(source_first_own H x L t hH).mp he
    have hef:sourceFirst H x B=some t:=(source_first_own H x B t hH).mpr
      ⟨by dsimp [B];omega,hr⟩
    have ⟨hf,hstep⟩:=flag_first H x B t hH hef (by dsimp [B];omega)
    let c:=sourceAt H x B t
    let b:=decide (c.state=H.q)
    have hstep':sourceAt (flagged H) x B (t+1)=statusCfg H c b:=hstep
    have hterminal:(flagged H).q≤(sourceAt (flagged H) x B (t+1)).state:=by
      rw [hstep'];exact Nat.le_refl _
    have hfinal:sourceAt (flagged H) x B B=statusCfg H c b:=
      (source_stays (flagged H) x B (t+1) B (by dsimp [B];omega) hterminal).trans hstep'
    have hflag:(sourceAt (flagged H) x B B).state=(flagged H).q:=
      congrArg Config.state hfinal
    have hout:(sourceAt (flagged H) x B B).output=c.output++[b]:=
      congrArg Config.output hfinal
    have hlast:sourceAt H x L L=sourceAt H x L t:=
      source_stays H x L t L ht ((firstTerminal_exact (step .search (some H) x) H.q
        (initial .search (some H) L) L t).mp he).2.1
    have hc:c=pad (sourceAt H x L t) (B-L):=source_pad H x B L t hH (by dsimp [B];omega) ht
    have hs:c.state=(sourceAt H x L L).state:=
      (congrArg Config.state hc).trans (congrArg Config.state hlast).symm
    have ho:c.output=(sourceAt H x L L).output:=
      (congrArg Config.output hc).trans (congrArg Config.output hlast).symm
    change (sourceResult (flagged H) x B).bind decodeStatus=_
    simp only [sourceResult,hflag,if_true,hout,Option.bind_some,decodeStatus_append]
    unfold b
    simp [hs,ho]


-- Actual source controls. The flag follows arbitrary output, not just a
-- literal marker, so an original final bit already true is not mistaken
-- for the flag. Both acceptance and rejection may have identical payload.
def taggedOut (q dest bit B:Nat):Option Bits:=
  sourceResult (flagged (simpleSearch q dest bit)) [false,true] B

#eval taggedOut 2 2 2 3
#eval taggedOut 2 3 2 3
#eval taggedOut 2 2 2 2
#eval taggedOut 2 3 2 2
#eval taggedOut 1 1 0 2
#eval taggedOut 1 2 0 2
#eval taggedOut 2 2 1 8
#eval taggedOut 2 3 1 8
#eval (taggedOut 2 2 2 3).bind decodeStatus
#eval (taggedOut 2 3 2 3).bind decodeStatus

example:taggedOut 2 2 2 3=some [true,true,true]:=by native_decide
example:taggedOut 2 3 2 3=some [true,true,false]:=by native_decide
example:taggedOut 2 2 2 2=none:=by native_decide
example:taggedOut 2 3 2 2=none:=by native_decide
example:taggedOut 1 1 0 2=some [true]:=by native_decide
example:taggedOut 1 2 0 2=some [false]:=by native_decide
example:taggedOut 2 2 1 8=some [false,false,true]:=by native_decide
example:taggedOut 2 3 1 8=some [false,false,false]:=by native_decide
example:(taggedOut 2 2 2 3).bind decodeStatus=some [true,true]:=by native_decide
example:(taggedOut 2 3 2 3).bind decodeStatus=none:=by native_decide


theorem flagged_parse (H:Code) (hH:Legal .search H):
    parseMarked .search (markedCode .search (flagged H))=some (flagged H):=
  serialize_exact _ _ (flagged_legal H hH)

theorem flagged_serialized_size (H:Code) (hH:Legal .search H):
    (markedCode .search (flagged H)).length=
      (H.q+2)+2+(H.q+2)*36*rowWidth .search (H.q+2):=by
  rw [serialize_length _ _ (flagged_legal H hH)]
  simp [flagged,search_scans]

#print axioms flagged_parse
#print axioms flagged_serialized_size

#print axioms flag_first
#print axioms decodeStatus_append
#print axioms flag_option_exact

#print axioms flagged_legal
#print axioms flagged_rule_old
#print axioms flag_prefix
#print axioms flag_rule_terminal
#print axioms flag_step_terminal
end ATG.PaperII.PhysicalSourceFlag1300
