import StatusStrip
import FlaggedWire
/-! Actual variable-width row re-emitter, with width supplied in an
explicit physical unary register. It copies all original body bits,
prefixing each row by one zero when requested. Native search output
is actual append-only output, not a mathematical returned stream. -/
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false
namespace ATG.PaperII.RowPadNative1333
open PaperI.Native ATG.PaperII.Loader
open ATG.PaperII.StatusStrip1308 (tab tab_get tab_set put_same blank iterate_add)
open ATG.PaperII.PositiveNativeRecord1276.Standalone (iterate)

def countCell (w j:Nat):Nat:=if j=0 then 2 else if j≤w then 1 else 0

def cfg (T w s h p:Nat) (out:Bits):Config:=
  ⟨s,h,[p,0],[tab T (countCell w),tab T blank],out⟩

def row (pad:Bool) (s u v:Nat):Row:=
  if s=0 then
    if u=3 then ⟨3,[v,0,1,1,1,0]⟩
    else if u=1 ∨ u=2 then ⟨1,[v,0,1,1,1,if pad then 1 else 0]⟩
    else ⟨4,[v,0,1,1,1,0]⟩
  else if s=1 then
    if v=0 then ⟨2,[v,0,1,0,1,0]⟩
    else if v=1 ∧ (u=1∨u=2) then ⟨1,[v,0,2,2,1,u]⟩
    else ⟨4,[v,0,1,1,1,0]⟩
  else if v=2 then ⟨0,[v,0,1,2,1,0]⟩
  else if v=1 then ⟨2,[v,0,1,0,1,0]⟩
  else ⟨4,[v,0,1,1,1,0]⟩

def code (pad:Bool):Code:=
  ⟨3,(List.range (3*36)).map (fun j=>row pad (j/36) (j%36/9) (j%9/3))⟩

theorem code_legal (pad:Bool):Legal .search (code pad):=by
  refine ⟨by change 0<3;decide,by simp [code,search_scans],?_⟩
  intro r hr
  obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hr
  have h:j<108:=List.mem_range.mp hj
  have hs:j/36=0∨j/36=1∨j/36=2:=by omega
  have hu:j%36/9=0∨j%36/9=1∨j%36/9=2∨j%36/9=3:=by omega
  have hv:j%9/3=0∨j%9/3=1∨j%9/3=2:=by omega
  rcases hs with hs|hs|hs <;> rcases hu with hu|hu|hu|hu <;>
    rcases hv with hv|hv|hv <;> rw [hs,hu,hv] <;> cases pad <;> decide

theorem count_lt (w j:Nat):countCell w j<3:=by
  by_cases h:j=0
  · simp [countCell,h]
  · by_cases h':j≤w <;> simp [countCell,h,h']

theorem scanned (T w s h p:Nat) (o:Bits) (hp:p≤T):
    scannedWork .search (cfg T w s h p o)=[countCell w p,0]:=by
  have hc:=tab_get T (countCell w) p hp
  have hb:=tab_get T blank 0 (Nat.zero_le _)
  simp only [List.getD_eq_getElem?_getD] at hc hb
  simpa [cfg,scannedWork,tapes,List.range_succ,blank,hc] using hb

theorem rule_exact (pad:Bool) (F:Bits) (T w s h p:Nat) (o:Bits) (hp:p≤T)
    (hs:s<3):
    actualRule .search (code pad) F (cfg T w s h p o)=
      row pad s (inputSymbol F h) (countCell w p):=by
  unfold actualRule
  rw [scanned _ _ _ _ _ _ hp]
  have hi:=inputSymbol_bound F h
  have hc:=count_lt w p
  have he:rowIndex .search (cfg T w s h p o).state
      (inputSymbol F (cfg T w s h p o).inputHead) [countCell w p,0]=
      s*36+(inputSymbol F h*9+countCell w p*3):=by
    simp [cfg,rowIndex,search_scans,scanCode]
    omega
  rw [he]
  have hb:s*36+(inputSymbol F h*9+countCell w p*3)<3*36:=by omega
  have hdiv:(s*36+(inputSymbol F h*9+countCell w p*3))/36=s:=by omega
  have hu:(s*36+(inputSymbol F h*9+countCell w p*3))%36/9=inputSymbol F h:=by omega
  have hv:(s*36+(inputSymbol F h*9+countCell w p*3))%9/3=countCell w p:=by omega
  have hu':(inputSymbol F h*9+countCell w p*3)%36/9=inputSymbol F h:=by omega
  simp [code,List.getD_eq_getElem?_getD,List.getElem?_range hb,hdiv,hu',hv]

theorem apply_preserving (F:Bits) (T w s h p d mi mw ap:Nat) (out:Bits) (hp:p≤T):
    applyRow .search F (cfg T w s h p out)
      ⟨d,[countCell w p,0,mi,mw,1,ap]⟩=
      cfg T w d (moveInput F.length h mi) (moveHead p mw) (out++appendAction .search ap):=by
  have h0:(tab T (countCell w)).set p (countCell w p)=tab T (countCell w):=by
    rw [tab_set _ _ _ _ hp,put_same]
  have h1:(tab T blank).set 0 0=tab T blank:=by
    rw [tab_set _ _ _ _ (Nat.zero_le _)]
    congr 1
    exact put_same blank 0
  simp [applyRow,cfg,tapes,List.range_succ,moveHead,h0,h1]

theorem step_exact (pad:Bool) (F:Bits) (T w s h p:Nat) (out:Bits)
    (hp:p≤T) (hs:s<3):
    step .search (some (code pad)) F (cfg T w s h p out)=
      applyRow .search F (cfg T w s h p out) (row pad s (inputSymbol F h) (countCell w p)):=by
  rw [step]
  change (if s<3 then _ else _) = _
  rw [if_pos hs,rule_exact _ _ _ _ _ _ _ _ hp hs]

theorem input_bit (p r z:Bits) (i:Nat) (hi:i<r.length):
    inputSymbol (p++r++z) (p.length+i+1)=trit (r.getD i false):=by
  have hlt:p.length+i<(p++r++z).length:=by simp;omega
  unfold inputSymbol
  rw [if_neg (by omega),if_pos (by omega),show p.length+i+1-1=p.length+i by omega]
  have hm:p.length+i<(p++r).length:=by simp;omega
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_left hm,List.getElem?_append_right (by omega),
    show p.length+i-p.length=i by omega]
  rfl

theorem input_end (F:Bits):inputSymbol F (F.length+1)=3:=by
  unfold inputSymbol
  rw [if_neg (by omega),if_neg (by omega)]

theorem count_mark (w i:Nat) (hi:0<i) (hw:i≤w):countCell w i=1:=by
  simp [countCell,show i≠0 by omega,hw]
theorem count_end (w:Nat):countCell w (w+1)=0:=by simp [countCell]

def padBit (pad:Bool):Bits:=if pad then [false] else []

theorem row_start (pad:Bool) (p r z out:Bits) (T w:Nat)
    (hr:0<r.length) (hw:1≤w) (hT:w+1≤T):
    step .search (some (code pad)) (p++r++z) (cfg T w 0 (p.length+1) 1 out)=
      cfg T w 1 (p.length+1) 1 (out++padBit pad):=by
  rw [step_exact _ _ _ _ _ _ _ _ (by omega) (by decide)]
  have hb:=input_bit p r z 0 hr
  rw [Nat.add_zero] at hb
  have hrow:row pad 0 (inputSymbol (p++r++z) (p.length+1)) (countCell w 1)=
    ⟨1,[countCell w 1,0,1,1,1,if pad then 1 else 0]⟩:=by
    rw [hb]
    cases h:r.getD 0 false <;> simp [row,trit,bitNat,h]
  rw [hrow,apply_preserving _ _ _ _ _ _ _ _ _ _ _ (by omega)]
  have hh:p.length+1≤(p++r++z).length+1:=by simp
  cases pad <;> simp [moveInput,moveHead,appendAction,padBit,Nat.min_eq_right hh]

theorem row_copy (pad:Bool) (p r z out:Bits) (T w i:Nat)
    (hr:r.length=w) (hi:i<w) (hT:w+1≤T):
    step .search (some (code pad)) (p++r++z)
      (cfg T w 1 (p.length+i+1) (i+1) (out++r.take i))=
      cfg T w 1 (p.length+(i+1)+1) (i+2) (out++r.take (i+1)):=by
  have hri:i<r.length:=by omega
  rw [step_exact _ _ _ _ _ _ _ _ (by omega) (by decide)]
  have hrow:row pad 1 (inputSymbol (p++r++z) (p.length+i+1)) (countCell w (i+1))=
    ⟨1,[countCell w (i+1),0,2,2,1,trit (r.getD i false)]⟩:=by
    rw [input_bit p r z i hri,count_mark w (i+1) (by omega) (by omega)]
    cases h:r.getD i false <;> simp [row,trit,bitNat,h]
  rw [hrow,apply_preserving _ _ _ _ _ _ _ _ _ _ _ (by omega)]
  have hd:r.getD i false=r[i]'hri:=by simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hri]
  have hh:p.length+i+1+2-1≤(p++r++z).length+1:=by simp;omega
  have hm:i+2≤r.length+(z.length+1):=by omega
  cases h:r.getD i false
  · have h':r[i]?.getD false=false:=h
    simp [moveInput,moveHead,appendAction,Nat.min_eq_right hh,Nat.min_eq_right hm,
      List.take_succ_eq_append_getElem hri,←hd,h,h',List.append_assoc,trit,bitNat,Nat.add_assoc]
  · have h':r[i]?.getD false=true:=h
    simp [moveInput,moveHead,appendAction,Nat.min_eq_right hh,Nat.min_eq_right hm,
      List.take_succ_eq_append_getElem hri,←hd,h,h',List.append_assoc,trit,bitNat,Nat.add_assoc]

theorem row_copy_all (pad:Bool) (p r z out:Bits) (T w n:Nat)
    (hr:r.length=w) (hn:n≤w) (hT:w+1≤T):
    iterate (step .search (some (code pad)) (p++r++z))
      (cfg T w 1 (p.length+1) 1 out) n=
      cfg T w 1 (p.length+n+1) (n+1) (out++r.take n):=by
  induction n with
  | zero=>simp [iterate]
  | succ n ih=>
    rw [iterate,ih (by omega)]
    exact row_copy pad p r z out T w n hr (by omega) hT

theorem row_boundary (pad:Bool) (F out:Bits) (T w h:Nat) (hT:w+1≤T) (hh:h≤F.length+1):
    step .search (some (code pad)) F (cfg T w 1 h (w+1) out)=
      cfg T w 2 h w out:=by
  rw [step_exact _ _ _ _ _ _ _ _ hT (by decide)]
  have hrow:row pad 1 (inputSymbol F h) (countCell w (w+1))=
    ⟨2,[countCell w (w+1),0,1,0,1,0]⟩:=by simp [row,count_end]
  rw [hrow,apply_preserving _ _ _ _ _ _ _ _ _ _ _ hT]
  simp [moveInput,moveHead,appendAction,Nat.min_eq_right hh]

theorem rewind_step (pad:Bool) (F out:Bits) (T w h i:Nat)
    (hi:0<i) (hw:i≤w) (hT:w+1≤T) (hh:h≤F.length+1):
    step .search (some (code pad)) F (cfg T w 2 h i out)=cfg T w 2 h (i-1) out:=by
  rw [step_exact _ _ _ _ _ _ _ _ (by omega) (by decide)]
  have hrow:row pad 2 (inputSymbol F h) (countCell w i)=
    ⟨2,[countCell w i,0,1,0,1,0]⟩:=by simp [row,count_mark w i hi hw]
  rw [hrow,apply_preserving _ _ _ _ _ _ _ _ _ _ _ (by omega)]
  simp [moveInput,moveHead,appendAction,Nat.min_eq_right hh]

theorem rewind_all (pad:Bool) (F out:Bits) (T w h i n:Nat)
    (hi:i≤w) (hn:n≤i) (hT:w+1≤T) (hh:h≤F.length+1):
    iterate (step .search (some (code pad)) F) (cfg T w 2 h i out) n=
      cfg T w 2 h (i-n) out:=by
  induction n with
  | zero=>rfl
  | succ n ih=>
    rw [iterate,ih (by omega),rewind_step _ _ _ _ _ _ _ (by omega) (by omega) hT hh]
    congr 1

theorem rewind_done (pad:Bool) (F out:Bits) (T w h:Nat) (hh:h≤F.length+1):
    step .search (some (code pad)) F (cfg T w 2 h 0 out)=cfg T w 0 h 1 out:=by
  rw [step_exact _ _ _ _ _ _ _ _ (Nat.zero_le _) (by decide)]
  change applyRow .search F _ (row pad 2 (inputSymbol F h) 2)=_
  simp [row]
  change applyRow .search F (cfg T w 2 h 0 out)
    ⟨0,[countCell w 0,0,1,2,1,0]⟩=_
  rw [apply_preserving _ _ _ _ _ _ _ _ _ _ _ (Nat.zero_le _)]
  simp [moveInput,moveHead,appendAction,Nat.min_eq_right hh]

/-- One complete physical old row, including zero prefix (if requested)
and actual reset of the variable unary row counter. -/
theorem row_run (pad:Bool) (p r z out:Bits) (T w:Nat)
    (hr:r.length=w) (hw:0<w) (hT:w+1≤T):
    iterate (step .search (some (code pad)) (p++r++z)) (cfg T w 0 (p.length+1) 1 out)
      (2*w+3)=cfg T w 0 (p.length+w+1) 1 (out++padBit pad++r):=by
  let F:=p++r++z
  let G:=step .search (some (code pad)) F
  let c:=cfg T w 0 (p.length+1) 1 out
  let h:=p.length+w+1
  let o:=out++padBit pad
  have h0:iterate G c 1=cfg T w 1 (p.length+1) 1 o:=
    row_start pad p r z out T w (by omega) hw hT
  have h1:iterate G (cfg T w 1 (p.length+1) 1 o) w=cfg T w 1 h (w+1) (o++r):=by
    simpa [h,G,F,List.take_of_length_le (by omega:r.length≤w)] using row_copy_all pad p r z o T w w hr (Nat.le_refl _) hT
  have hh:h≤F.length+1:=by simp [h,F,hr]
  have h2:iterate G (cfg T w 1 h (w+1) (o++r)) 1=cfg T w 2 h w (o++r):=
    row_boundary pad F (o++r) T w h hT hh
  have h3:iterate G (cfg T w 2 h w (o++r)) w=cfg T w 2 h 0 (o++r):=by
    simpa using rewind_all pad F (o++r) T w h w w (Nat.le_refl _) (Nat.le_refl _) hT hh
  have h4:iterate G (cfg T w 2 h 0 (o++r)) 1=cfg T w 0 h 1 (o++r):=
    rewind_done pad F (o++r) T w h hh
  change iterate G c (2*w+3)=_
  rw [show 2*w+3=(((1+w)+1)+w)+1 by omega,
    iterate_add,iterate_add,iterate_add,iterate_add,h0,h1,h2,h3,h4]


def padRows (pad:Bool) (rs:List Bits):Bits:=
  (rs.map (fun r=>padBit pad++r)).flatten

theorem rows_run (pad:Bool) (p z out:Bits) (rs:List Bits) (T w:Nat)
    (hr:∀ r∈rs,r.length=w) (hw:0<w) (hT:w+1≤T):
    iterate (step .search (some (code pad)) (p++rs.flatten++z))
      (cfg T w 0 (p.length+1) 1 out) (rs.length*(2*w+3))=
        cfg T w 0 (p.length+rs.flatten.length+1) 1 (out++padRows pad rs):=by
  induction rs generalizing p out with
  | nil=>simp [iterate,padRows]
  | cons r rs ih=>
    have hR:r.length=w:=hr _ (by simp)
    have hRs:∀ x∈rs,x.length=w:=fun x hx=>hr _ (by simp [hx])
    have h0:=row_run pad p r (rs.flatten++z) out T w hR hw hT
    have h1:=ih (p++r) (out++padBit pad++r) hRs
    change iterate (step .search (some (code pad)) (p++(r++rs.flatten)++z))
      (cfg T w 0 (p.length+1) 1 out) ((rs.length+1)*(2*w+3))=_
    rw [show (rs.length+1)*(2*w+3)=(2*w+3)+rs.length*(2*w+3) by rw [Nat.add_mul,Nat.one_mul];omega,
      iterate_add]
    have hF:p++(r++rs.flatten)++z=p++r++(rs.flatten++z):=by simp [List.append_assoc]
    rw [hF,h0]
    have hh:p++r++(rs.flatten++z)=(p++r)++rs.flatten++z:=by simp [List.append_assoc]
    rw [hh]
    have hc:cfg T w 0 (p.length+w+1) 1 (out++padBit pad++r)=
        cfg T w 0 ((p++r).length+1) 1 (out++padBit pad++r):=by simp [hR]
    rw [hc,h1]
    simp [padRows,hR,List.append_assoc,Nat.add_assoc]

/-- Real final search acceptance at EOF after complete physical rows. -/
theorem accept_eof (pad:Bool) (F out:Bits) (T w:Nat) (hw:0<w) (hT:w+1≤T):
    step .search (some (code pad)) F (cfg T w 0 (F.length+1) 1 out)=
      cfg T w 3 (F.length+1) 1 out:=by
  rw [step_exact _ _ _ _ _ _ _ _ (by omega) (by decide),input_end]
  have hrow:row pad 0 3 (countCell w 1)=⟨3,[countCell w 1,0,1,1,1,0]⟩:=rfl
  rw [hrow,apply_preserving _ _ _ _ _ _ _ _ _ _ _ (by omega)]
  simp [moveInput,moveHead,appendAction]

theorem body_run (pad:Bool) (rs:List Bits) (T w:Nat)
    (hr:∀ r∈rs,r.length=w) (hw:0<w) (hT:w+1≤T):
    iterate (step .search (some (code pad)) rs.flatten)
      (cfg T w 0 1 1 []) (rs.length*(2*w+3)+1)=
        cfg T w 3 (rs.flatten.length+1) 1 (padRows pad rs):=by
  have h:=rows_run pad [] [] [] rs T w hr hw hT
  simp only [List.nil_append,List.append_nil,List.length_nil,Nat.zero_add] at h
  rw [iterate_add,h]
  exact accept_eof pad rs.flatten (padRows pad rs) T w hw hT


/-- Legal old state count is positive, so q+2 increases the native
serialized binary destination width by at most one. -/
theorem width_delta (q:Nat) (hq:0<q):
    width (q+2)=width q ∨ width (q+2)=width q+1:=by
  let l:=(q+1).log2
  let L:=(q+3).log2
  have hOld:2^l≤q+1 ∧ q+1<2^(l+1):=
    (Nat.log2_eq_iff (by omega:q+1≠0)).mp rfl
  have h0:l≤L:=(Nat.le_log2 (by omega:q+3≠0)).mpr (by omega)
  have h1:L≤l+1:=by
    by_cases h:L≤l+1
    · exact h
    · have hh:2^(l+2)≤q+3:=(Nat.le_log2 (by omega:q+3≠0)).mp (by omega)
      rw [Nat.pow_succ] at hh
      omega
  unfold width
  change L+1=l+1 ∨ L+1=l+1+1
  omega

def widenPad (q:Nat):Bool:=decide (width (q+2)=width q+1)

theorem reemit_row (q:Nat) (r:Row) (hq:0<q) (hr:rowOK .search q r=true):
    padBit (widenPad q)++rowBits .search q r=rowBits .search (q+2) r:=by
  have hd:r.dest≤q+1:=((rowOK_iff _ _ _).mp hr).1
  have hlt:r.dest<2^(width q):=Nat.lt_of_le_of_lt hd (width_bound q)
  rcases width_delta q hq with h|h
  · have hn:width (q+2)≠width q+1:=by omega
    simp [widenPad,padBit,rowBits,h,hn]
  · have he:beBits (width (q+2)) r.dest=false::beBits (width q) r.dest:=by
      rw [h,beBits]
      simp [show ¬2^(width q)≤r.dest by omega]
    rw [h] at he
    simp [widenPad,padBit,rowBits,h,he]

theorem reemit_body (H:Code) (hH:Legal .search H):
    padRows (widenPad H.q) (H.rows.map (rowBits .search H.q))=
      FlaggedWire1325.widenBody H.q (bodyBits .search H.q H.rows):=by
  rw [FlaggedWire1325.widenBody_exact _ hH]
  unfold padRows bodyBits blocks
  simp only [List.map_map,Function.comp_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro r hr
  exact reemit_row H.q r hH.1 (hH.2.2 _ hr)

/-- Exact actual original-row body emitted by native preloaded unary
counter controller for an arbitrary legal old search table, including
the correct variable destination-width change, without decoding and
rewriting the destination's numerical value at runtime. -/
theorem native_old_body (H:Code) (T:Nat) (hH:Legal .search H)
    (hT:rowWidth .search H.q+1≤T):
    let w:=rowWidth .search H.q
    let D:=bodyBits .search H.q H.rows
    iterate (step .search (some (code (widenPad H.q))) D)
      (cfg T w 0 1 1 []) (H.rows.length*(2*w+3)+1)=
      cfg T w 3 (D.length+1) 1 (FlaggedWire1325.widenBody H.q D):=by
  intro w D
  let rs:=H.rows.map (rowBits .search H.q)
  have hR:∀ r∈rs,r.length=w:=by
    intro r hr
    obtain ⟨R,hR,rfl⟩:=List.mem_map.mp hr
    exact rowBits_length _ _ _ (hH.2.2 _ hR)
  have hw:0<w:=by unfold w rowWidth; simp [fields]
  have he:=body_run (widenPad H.q) rs T w hR hw hT
  have hs:rs.length=H.rows.length:=by simp [rs]
  have hD:rs.flatten=D:=rfl
  rw [hs,hD,reemit_body H hH] at he
  exact he


def control (pad:Bool) (rs:List Bits) (w T:Nat):Bool:=
  decide (iterate (step .search (some (code pad)) rs.flatten)
    (cfg T w 0 1 1 []) (rs.length*(2*w+3)+1)=
      cfg T w 3 (rs.flatten.length+1) 1 (padRows pad rs))

def oldControl (q dest bit:Nat):Bool:=
  let H:=CappedSourceResult1292.simpleSearch q dest bit
  let w:=rowWidth .search q
  let D:=bodyBits .search q H.rows
  let T:=w+1
  decide (iterate (step .search (some (code (widenPad q))) D)
    (cfg T w 0 1 1 []) (H.rows.length*(2*w+3)+1)=
      cfg T w 3 (D.length+1) 1 (FlaggedWire1325.widenBody q D))

#eval control true [[true,false],[false,true]] 2 3
#eval control false [[true,false],[false,true]] 2 3
#eval control true [[true],[false],[true]] 1 2
#eval control false [] 3 4
#eval oldControl 1 2 2
#eval oldControl 3 4 1

example:control true [[true,false],[false,true]] 2 3=true:=by native_decide
example:control false [[true,false],[false,true]] 2 3=true:=by native_decide
example:control true [[true],[false],[true]] 1 2=true:=by native_decide
example:control false [] 3 4=true:=by native_decide
example:oldControl 1 2 2=true:=by native_decide
example:oldControl 3 4 1=true:=by native_decide

#print axioms width_delta
#print axioms reemit_row
#print axioms native_old_body

#print axioms rows_run
#print axioms body_run

#print axioms code_legal
#print axioms rule_exact
#print axioms row_run
end ATG.PaperII.RowPadNative1333
