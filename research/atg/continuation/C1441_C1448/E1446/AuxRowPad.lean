import ExtendWidth
/-! Actual row body re-emitter preserving occupied auxiliary mode tape and
supporting either physical register orientation. Existing E1333 row
trajectory proofs transported to this explicit physical layout. -/
namespace ATG.PaperII.AuxRowPad1446
open PaperI.Native ATG.PaperII.Loader
open ATG.PaperII.RowPadNative1333 (countCell count_lt count_mark count_end input_bit input_end padBit padRows widenPad reemit_body)
open ATG.PaperII.StatusStrip1308 (tab tab_set put_same iterate_add)
open ATG.PaperII.UnaryHalve1349 (flipRow flip_cfg scanned)
open ATG.PaperII.ThresholdNative1365 (orient)
open ATG.PaperII.CountedCycle1381 (out)
open ATG.PaperII.PositiveNativeRecord1276.Standalone (iterate)
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000

def cfg (mir pad:Bool) (T w s h p:Nat) (o:Bits):Config:=out (orient mir (ATG.PaperII.UnaryHalve1349.cfg T s h p 0 (countCell w) (ModeCleanup1422.aux pad))) o

def row0 (pad:Bool) (s u v:Nat):Row:=
  if s=0 then
    if u=3 then ⟨3,[v,2,1,1,1,0]⟩
    else if u=1 ∨ u=2 then ⟨1,[v,2,1,1,1,if pad then 1 else 0]⟩
    else ⟨4,[v,2,1,1,1,0]⟩
  else if s=1 then
    if v=0 then ⟨2,[v,2,1,0,1,0]⟩
    else if v=1 ∧ (u=1∨u=2) then ⟨1,[v,2,2,2,1,u]⟩
    else ⟨4,[v,2,1,1,1,0]⟩
  else if v=2 then ⟨0,[v,2,1,2,1,0]⟩
  else if v=1 then ⟨2,[v,2,1,0,1,0]⟩
  else ⟨4,[v,2,1,1,1,0]⟩

def row (mir pad:Bool) (s a u v:Nat):Row:=if mir then flipRow (row0 pad s a v) else row0 pad s a u

def code (mir pad:Bool):Code:=⟨3,(List.range 108).map (fun j=>row mir pad (j/36) (j%36/9) (j%9/3) (j%3))⟩

theorem legal (mir pad:Bool):Legal .search (code mir pad):=by
  refine ⟨by change 0<3;decide,by simp [code,search_scans],?_⟩
  intro r hr
  obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hr
  have h:j<108:=List.mem_range.mp hj
  have hs:j/36=0∨j/36=1∨j/36=2:=by omega
  have ha:j%36/9=0∨j%36/9=1∨j%36/9=2∨j%36/9=3:=by omega
  have hu:j%9/3=0∨j%9/3=1∨j%9/3=2:=by omega
  have hv:j%3=0∨j%3=1∨j%3=2:=by omega
  cases mir <;> cases pad <;> rcases hs with hs|hs|hs <;> rcases ha with ha|ha|ha|ha <;>
    rcases hu with hu|hu|hu <;> rcases hv with hv|hv|hv <;> rw [hs,ha,hu,hv] <;> decide

theorem rule_general (mir pad:Bool) (F:Bits) (T s h i j:Nat) (f g:Nat→Nat) (o:Bits)
    (hi:i≤T) (hj:j≤T) (hs:s<3) (hf:f i<3) (hg:g j<3):
    actualRule .search (code mir pad) F (out (ATG.PaperII.UnaryHalve1349.cfg T s h i j f g) o)=row mir pad s (inputSymbol F h) (f i) (g j):=by
  unfold actualRule
  have he:scannedWork .search (out (ATG.PaperII.UnaryHalve1349.cfg T s h i j f g) o)=[f i,g j]:=by
    change scannedWork .search (ATG.PaperII.UnaryHalve1349.cfg T s h i j f g)=[f i,g j]
    exact scanned T s h i j f g hi hj
  rw [he]
  have hInput:=inputSymbol_bound F h
  have he:rowIndex .search (out (ATG.PaperII.UnaryHalve1349.cfg T s h i j f g) o).state (inputSymbol F (out (ATG.PaperII.UnaryHalve1349.cfg T s h i j f g) o).inputHead) [f i,g j]=s*36+(inputSymbol F h*9+f i*3+g j):=by
    simp [ATG.PaperII.UnaryHalve1349.cfg,out,rowIndex,search_scans,scanCode];omega
  rw [he]
  have hb:s*36+(inputSymbol F h*9+f i*3+g j)<108:=by omega
  have hdiv:(s*36+(inputSymbol F h*9+f i*3+g j))/36=s:=by omega
  have ha:(inputSymbol F h*9+f i*3+g j)%36/9=inputSymbol F h:=by omega
  have hu:(s*36+(inputSymbol F h*9+f i*3+g j))%9/3=f i:=by omega
  have hv:(s*36+(inputSymbol F h*9+f i*3+g j))%3=g j:=by omega
  simp [code,List.getD_eq_getElem?_getD,List.getElem?_range hb,hdiv,ha,hu,hv]

theorem rule_exact (mir pad:Bool) (F:Bits) (T w s h p:Nat) (o:Bits) (hp:p≤T) (hs:s<3):
    actualRule .search (code mir pad) F (cfg mir pad T w s h p o)=
      if mir then flipRow (row0 pad s (inputSymbol F h) (countCell w p)) else row0 pad s (inputSymbol F h) (countCell w p):=by
  cases mir
  · change actualRule .search (code false pad) F (out (ATG.PaperII.UnaryHalve1349.cfg T s h p 0 (countCell w) (ModeCleanup1422.aux pad)) o)=_
    rw [rule_general _ _ _ _ _ _ _ _ _ _ _ hp (Nat.zero_le _) hs (count_lt _ _) (WidenHeaderLink1438.aux_lt _ _)];rfl
  · change actualRule .search (code true pad) F (out (ATG.PaperII.UnaryHalve1349.cfg T s h 0 p (ModeCleanup1422.aux pad) (countCell w)) o)=_
    rw [rule_general _ _ _ _ _ _ _ _ _ _ _ (Nat.zero_le _) hp hs (WidenHeaderLink1438.aux_lt _ _) (count_lt _ _)];rfl

theorem apply_preserving (mir pad:Bool) (F:Bits) (T w s h p d mi mw ap:Nat) (o:Bits) (hp:p≤T):
    applyRow .search F (cfg mir pad T w s h p o)
      (if mir then flipRow ⟨d,[countCell w p,2,mi,mw,1,ap]⟩ else ⟨d,[countCell w p,2,mi,mw,1,ap]⟩)=
      cfg mir pad T w d (moveInput F.length h mi) (moveHead p mw) (o++appendAction .search ap):=by
  have hc:ModeCleanup1422.aux pad 0=2:=ModeCleanup1422.aux_origin pad
  have h0:(tab T (countCell w)).set p (countCell w p)=tab T (countCell w):=by rw [tab_set _ _ _ _ hp,put_same]
  have h1:(tab T (ModeCleanup1422.aux pad)).set 0 2=tab T (ModeCleanup1422.aux pad):=by rw [←hc,tab_set _ _ _ _ (Nat.zero_le _),put_same]
  cases mir <;> simp [applyRow,cfg,orient,ATG.PaperII.UnaryHalve1349.cfg,ATG.PaperII.UnaryHalve1349.flipCfg,flipRow,out,tapes,List.range_succ,moveHead,h0,h1]

theorem step_exact (mir pad:Bool) (F:Bits) (T w s h p:Nat) (o:Bits) (hp:p≤T) (hs:s<3):
    step .search (some (code mir pad)) F (cfg mir pad T w s h p o)=
      applyRow .search F (cfg mir pad T w s h p o) (if mir then flipRow (row0 pad s (inputSymbol F h) (countCell w p)) else row0 pad s (inputSymbol F h) (countCell w p)):=by
  rw [step]
  have hstate:(cfg mir pad T w s h p o).state=s:=by cases mir <;> rfl
  rw [hstate]
  change (if s<3 then _ else _)=_
  rw [if_pos hs,rule_exact _ _ _ _ _ _ _ _ _ hp hs]

theorem row_start (mir pad:Bool) (p r z out:Bits) (T w:Nat)
    (hr:0<r.length) (hw:1≤w) (hT:w+1≤T):
    step .search (some (code mir pad)) (p++r++z) (cfg mir pad T w 0 (p.length+1) 1 out)=
      cfg mir pad T w 1 (p.length+1) 1 (out++padBit pad):=by
  rw [step_exact _ _ _ _ _ _ _ _ _ (by omega) (by decide)]
  have hb:=input_bit p r z 0 hr
  rw [Nat.add_zero] at hb
  have hrow:row0 pad 0 (inputSymbol (p++r++z) (p.length+1)) (countCell w 1)=
    ⟨1,[countCell w 1,2,1,1,1,if pad then 1 else 0]⟩:=by
    rw [hb]
    cases h:r.getD 0 false <;> simp [row0,trit,bitNat,h]
  rw [hrow,apply_preserving _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega)]
  have hh:p.length+1≤(p++r++z).length+1:=by simp
  cases pad <;> simp [moveInput,moveHead,appendAction,padBit,Nat.min_eq_right hh]

theorem row_copy (mir pad:Bool) (p r z out:Bits) (T w i:Nat)
    (hr:r.length=w) (hi:i<w) (hT:w+1≤T):
    step .search (some (code mir pad)) (p++r++z)
      (cfg mir pad T w 1 (p.length+i+1) (i+1) (out++r.take i))=
      cfg mir pad T w 1 (p.length+(i+1)+1) (i+2) (out++r.take (i+1)):=by
  have hri:i<r.length:=by omega
  rw [step_exact _ _ _ _ _ _ _ _ _ (by omega) (by decide)]
  have hrow:row0 pad 1 (inputSymbol (p++r++z) (p.length+i+1)) (countCell w (i+1))=
    ⟨1,[countCell w (i+1),2,2,2,1,trit (r.getD i false)]⟩:=by
    rw [input_bit p r z i hri,count_mark w (i+1) (by omega) (by omega)]
    cases h:r.getD i false <;> simp [row0,trit,bitNat,h]
  rw [hrow,apply_preserving _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega)]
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

theorem row_copy_all (mir pad:Bool) (p r z out:Bits) (T w n:Nat)
    (hr:r.length=w) (hn:n≤w) (hT:w+1≤T):
    iterate (step .search (some (code mir pad)) (p++r++z))
      (cfg mir pad T w 1 (p.length+1) 1 out) n=
      cfg mir pad T w 1 (p.length+n+1) (n+1) (out++r.take n):=by
  induction n with
  | zero=>simp [iterate]
  | succ n ih=>
    rw [iterate,ih (by omega)]
    exact row_copy mir pad p r z out T w n hr (by omega) hT

theorem row_boundary (mir pad:Bool) (F out:Bits) (T w h:Nat) (hT:w+1≤T) (hh:h≤F.length+1):
    step .search (some (code mir pad)) F (cfg mir pad T w 1 h (w+1) out)=
      cfg mir pad T w 2 h w out:=by
  rw [step_exact _ _ _ _ _ _ _ _ _ hT (by decide)]
  have hrow:row0 pad 1 (inputSymbol F h) (countCell w (w+1))=
    ⟨2,[countCell w (w+1),2,1,0,1,0]⟩:=by simp [row0,count_end]
  rw [hrow,apply_preserving _ _ _ _ _ _ _ _ _ _ _ _ _ hT]
  simp [moveInput,moveHead,appendAction,Nat.min_eq_right hh]

theorem rewind_step (mir pad:Bool) (F out:Bits) (T w h i:Nat)
    (hi:0<i) (hw:i≤w) (hT:w+1≤T) (hh:h≤F.length+1):
    step .search (some (code mir pad)) F (cfg mir pad T w 2 h i out)=cfg mir pad T w 2 h (i-1) out:=by
  rw [step_exact _ _ _ _ _ _ _ _ _ (by omega) (by decide)]
  have hrow:row0 pad 2 (inputSymbol F h) (countCell w i)=
    ⟨2,[countCell w i,2,1,0,1,0]⟩:=by simp [row0,count_mark w i hi hw]
  rw [hrow,apply_preserving _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega)]
  simp [moveInput,moveHead,appendAction,Nat.min_eq_right hh]

theorem rewind_all (mir pad:Bool) (F out:Bits) (T w h i n:Nat)
    (hi:i≤w) (hn:n≤i) (hT:w+1≤T) (hh:h≤F.length+1):
    iterate (step .search (some (code mir pad)) F) (cfg mir pad T w 2 h i out) n=
      cfg mir pad T w 2 h (i-n) out:=by
  induction n with
  | zero=>rfl
  | succ n ih=>
    rw [iterate,ih (by omega),rewind_step _ _ _ _ _ _ _ _ (by omega) (by omega) hT hh]
    congr 1

theorem rewind_done (mir pad:Bool) (F out:Bits) (T w h:Nat) (hh:h≤F.length+1):
    step .search (some (code mir pad)) F (cfg mir pad T w 2 h 0 out)=cfg mir pad T w 0 h 1 out:=by
  rw [step_exact _ _ _ _ _ _ _ _ _ (Nat.zero_le _) (by decide)]
  rw [show row0 pad 2 (inputSymbol F h) (countCell w 0)=⟨0,[countCell w 0,2,1,2,1,0]⟩ by rfl,apply_preserving _ _ _ _ _ _ _ _ _ _ _ _ _ (Nat.zero_le _)]
  simp [moveInput,moveHead,appendAction,Nat.min_eq_right hh]

/-- One complete physical old row, including zero prefix (if requested)
and actual reset of the variable unary row counter. -/
theorem row_run (mir pad:Bool) (p r z out:Bits) (T w:Nat)
    (hr:r.length=w) (hw:0<w) (hT:w+1≤T):
    iterate (step .search (some (code mir pad)) (p++r++z)) (cfg mir pad T w 0 (p.length+1) 1 out)
      (2*w+3)=cfg mir pad T w 0 (p.length+w+1) 1 (out++padBit pad++r):=by
  let F:=p++r++z
  let G:=step .search (some (code mir pad)) F
  let c:=cfg mir pad T w 0 (p.length+1) 1 out
  let h:=p.length+w+1
  let o:=out++padBit pad
  have h0:iterate G c 1=cfg mir pad T w 1 (p.length+1) 1 o:=
    row_start mir pad p r z out T w (by omega) hw hT
  have h1:iterate G (cfg mir pad T w 1 (p.length+1) 1 o) w=cfg mir pad T w 1 h (w+1) (o++r):=by
    simpa [h,G,F,List.take_of_length_le (by omega:r.length≤w)] using row_copy_all mir pad p r z o T w w hr (Nat.le_refl _) hT
  have hh:h≤F.length+1:=by simp [h,F,hr]
  have h2:iterate G (cfg mir pad T w 1 h (w+1) (o++r)) 1=cfg mir pad T w 2 h w (o++r):=
    row_boundary mir pad F (o++r) T w h hT hh
  have h3:iterate G (cfg mir pad T w 2 h w (o++r)) w=cfg mir pad T w 2 h 0 (o++r):=by
    simpa using rewind_all mir pad F (o++r) T w h w w (Nat.le_refl _) (Nat.le_refl _) hT hh
  have h4:iterate G (cfg mir pad T w 2 h 0 (o++r)) 1=cfg mir pad T w 0 h 1 (o++r):=
    rewind_done mir pad F (o++r) T w h hh
  change iterate G c (2*w+3)=_
  rw [show 2*w+3=(((1+w)+1)+w)+1 by omega,
    iterate_add,iterate_add,iterate_add,iterate_add,h0,h1,h2,h3,h4]


theorem rows_run (mir pad:Bool) (p z out:Bits) (rs:List Bits) (T w:Nat)
    (hr:∀ r∈rs,r.length=w) (hw:0<w) (hT:w+1≤T):
    iterate (step .search (some (code mir pad)) (p++rs.flatten++z))
      (cfg mir pad T w 0 (p.length+1) 1 out) (rs.length*(2*w+3))=
        cfg mir pad T w 0 (p.length+rs.flatten.length+1) 1 (out++padRows pad rs):=by
  induction rs generalizing p out with
  | nil=>simp [iterate,padRows]
  | cons r rs ih=>
    have hR:r.length=w:=hr _ (by simp)
    have hRs:∀ x∈rs,x.length=w:=fun x hx=>hr _ (by simp [hx])
    have h0:=row_run mir pad p r (rs.flatten++z) out T w hR hw hT
    have h1:=ih (p++r) (out++padBit pad++r) hRs
    change iterate (step .search (some (code mir pad)) (p++(r++rs.flatten)++z))
      (cfg mir pad T w 0 (p.length+1) 1 out) ((rs.length+1)*(2*w+3))=_
    rw [show (rs.length+1)*(2*w+3)=(2*w+3)+rs.length*(2*w+3) by rw [Nat.add_mul,Nat.one_mul];omega,
      iterate_add]
    have hF:p++(r++rs.flatten)++z=p++r++(rs.flatten++z):=by simp [List.append_assoc]
    rw [hF,h0]
    have hh:p++r++(rs.flatten++z)=(p++r)++rs.flatten++z:=by simp [List.append_assoc]
    rw [hh]
    have hc:cfg mir pad T w 0 (p.length+w+1) 1 (out++padBit pad++r)=
        cfg mir pad T w 0 ((p++r).length+1) 1 (out++padBit pad++r):=by simp [hR]
    rw [hc,h1]
    simp [padRows,hR,List.append_assoc,Nat.add_assoc]

/-- Real final search acceptance at EOF after complete physical rows. -/
theorem accept_eof (mir pad:Bool) (F out:Bits) (T w:Nat) (hw:0<w) (hT:w+1≤T):
    step .search (some (code mir pad)) F (cfg mir pad T w 0 (F.length+1) 1 out)=
      cfg mir pad T w 3 (F.length+1) 1 out:=by
  rw [step_exact _ _ _ _ _ _ _ _ _ (by omega) (by decide),input_end]
  have hrow:row0 pad 0 3 (countCell w 1)=⟨3,[countCell w 1,2,1,1,1,0]⟩:=rfl
  rw [hrow,apply_preserving _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega)]
  simp [moveInput,moveHead,appendAction]

theorem body_run (mir pad:Bool) (rs:List Bits) (T w:Nat)
    (hr:∀ r∈rs,r.length=w) (hw:0<w) (hT:w+1≤T):
    iterate (step .search (some (code mir pad)) rs.flatten)
      (cfg mir pad T w 0 1 1 []) (rs.length*(2*w+3)+1)=
        cfg mir pad T w 3 (rs.flatten.length+1) 1 (padRows pad rs):=by
  have h:=rows_run mir pad [] [] [] rs T w hr hw hT
  simp only [List.nil_append,List.append_nil,List.length_nil,Nat.zero_add] at h
  rw [iterate_add,h]
  exact accept_eof mir pad rs.flatten (padRows pad rs) T w hw hT



/-- Actual old descriptor rows, with original unary header still in the
input and already emitted expanded unary header in the output. -/
theorem native_old_body (mir:Bool) (H:Code) (T:Nat) (hH:Legal .search H)
    (hT:rowWidth .search H.q+1≤T):
    let w:=rowWidth .search H.q
    let D:=bodyBits .search H.q H.rows
    iterate (step .search (some (code mir (widenPad H.q))) (ATG.PaperII.WidthRegister1341.widthHeader H.q++D))
      (cfg mir (widenPad H.q) T w 0 (H.q+2) 1 (ATG.PaperII.WidthRegister1341.widthHeader (H.q+2))) (H.rows.length*(2*w+3)+1)=
      cfg mir (widenPad H.q) T w 3 ((ATG.PaperII.WidthRegister1341.widthHeader H.q++D).length+1) 1
        (ATG.PaperII.WidthRegister1341.widthHeader (H.q+2)++FlaggedWire1325.widenBody H.q D):=by
  intro w D
  let rs:=H.rows.map (rowBits .search H.q)
  let p:=ATG.PaperII.WidthRegister1341.widthHeader H.q
  let o:=ATG.PaperII.WidthRegister1341.widthHeader (H.q+2)
  have hp:p.length=H.q+1:=by simp [p,ATG.PaperII.WidthRegister1341.widthHeader]
  have hR:∀ r∈rs,r.length=w:=by
    intro r hr
    obtain ⟨R,hR,rfl⟩:=List.mem_map.mp hr
    exact rowBits_length _ _ _ (hH.2.2 _ hR)
  have hw:0<w:=by unfold w rowWidth;simp [fields]
  have he:=rows_run mir (widenPad H.q) p [] o rs T w hR hw hT
  have hs:rs.length=H.rows.length:=by simp [rs]
  have hD:rs.flatten=D:=rfl
  rw [hp,hs,hD,reemit_body H hH] at he
  simp only [List.append_nil] at he
  have he':iterate (step .search (some (code mir (widenPad H.q))) (p++D))
      (cfg mir (widenPad H.q) T w 0 (H.q+2) 1 o) (H.rows.length*(2*w+3))=
      cfg mir (widenPad H.q) T w 0 ((p++D).length+1) 1 (o++FlaggedWire1325.widenBody H.q D):=by
    simpa [hp,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using he
  change iterate (step .search (some (code mir (widenPad H.q))) (p++D)) (cfg mir (widenPad H.q) T w 0 (H.q+2) 1 o) (H.rows.length*(2*w+3)+1)=_
  rw [iterate_add,he']
  exact accept_eof mir (widenPad H.q) _ _ T w hw hT

#print axioms native_old_body
#print axioms legal
#print axioms rows_run
#print axioms body_run
end ATG.PaperII.AuxRowPad1446
