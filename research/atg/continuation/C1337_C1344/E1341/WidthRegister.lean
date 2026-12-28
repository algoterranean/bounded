import RowPadNative
import PaperIIComparator
/-! Actual native unary row-width register loader. It reads a leading
unary 1^w0 header from the physical input, constructs the exact
counter on tape zero, rewinds to first cell and leaves the input
head at the first old-body bit. A separate actual row-pad continuation
then consumes the raw body. -/
namespace ATG.PaperII.WidthRegister1341
open PaperI.Native ATG.PaperII.Loader
open ATG.PaperII.StatusStrip1308 (tab tab_get tab_set put put_same blank iterate_add)
open ATG.PaperII.RowPadNative1333 (countCell cfg)
open ATG.PaperII.PositiveNativeRecord1276.Standalone (iterate iterate_chain)

set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

def widthHeader (w:Nat):Bits:=List.replicate w true++[false]

def row (s u v:Nat):Row:=
  if s=0 then ⟨1,[2,0,2,2,1,0]⟩
  else if s=1 then
    if u=2 then ⟨1,[1,0,2,2,1,0]⟩
    else if u=1 then ⟨2,[v,0,2,0,1,0]⟩
    else ⟨4,[v,0,1,1,1,0]⟩
  else if v=2 then ⟨3,[v,0,1,2,1,0]⟩
  else if v=1 then ⟨2,[v,0,1,0,1,0]⟩
  else ⟨4,[v,0,1,1,1,0]⟩

def code:Code:=⟨3,(List.range (3*36)).map (fun j=>row (j/36) (j%36/9) (j%9/3))⟩

theorem code_legal:Legal .search code:=by
  refine ⟨by decide,by simp [code,search_scans],?_⟩
  intro r hr
  obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hr
  have h:j<108:=List.mem_range.mp hj
  have hs:j/36=0∨j/36=1∨j/36=2:=by omega
  have hu:j%36/9=0∨j%36/9=1∨j%36/9=2∨j%36/9=3:=by omega
  have hv:j%9/3=0∨j%9/3=1∨j%9/3=2:=by omega
  rcases hs with hs|hs|hs <;> rcases hu with hu|hu|hu|hu <;>
    rcases hv with hv|hv|hv <;> rw [hs,hu,hv] <;> decide

theorem count_add (k:Nat):put (countCell k) (k+1) 1=countCell (k+1):=by
  funext j
  by_cases he:j=k+1
  · subst j;simp [put,countCell]
  · by_cases h:j=0
    · subst j;simp [put,countCell]
    · by_cases hj:j≤k
      · simp [put,countCell,he,h,hj,show j≤k+1 by omega]
      · simp [put,countCell,he,h,hj,show ¬j≤k+1 by omega]

theorem count_start:put blank 0 2=countCell 0:=by
  funext j
  by_cases h:j=0 <;> simp [put,blank,countCell,h]

theorem tab_blank (T:Nat):tab T blank=List.replicate (T+1) 0:=by
  change (List.range (T+1)).map (fun _=>0)=_
  simp [List.map_const']

theorem init_true (T:Nat):initial .search (some code) T=
  ⟨0,0,[0,0],[tab T blank,tab T blank],[]⟩:=by
  simp [initial,code,tapes,tab_blank,List.replicate_succ]

theorem initial_rule (F:Bits) (T:Nat):
    actualRule .search code F (initial .search (some code) T)=row 0 0 0:=by
  rw [init_true]
  have hb:=tab_get T blank 0 (Nat.zero_le _)
  have hscan:scannedWork .search
      ⟨0,0,[0,0],[tab T blank,tab T blank],[]⟩=[0,0]:=by
    simp only [List.getD_eq_getElem?_getD] at hb
    simp [scannedWork,tapes,List.range_succ,hb,blank] at *
  unfold actualRule
  rw [hscan]
  rfl

theorem start (D:Bits) (w T:Nat):
    step .search (some code) (widthHeader w++D) (initial .search (some code) T)=
      cfg T 0 1 1 1 []:=by
  rw [step]
  have h0:(initial .search (some code) T).state<code.q:=by rw [init_true];change 0<3;decide
  rw [if_pos h0,initial_rule,init_true]
  have hBlank:(tab T blank).set 0 0=tab T blank:=by
    rw [tab_set _ _ _ _ (Nat.zero_le _)]
    congr 1
    exact put_same blank 0
  rw [show row 0 0 0=⟨1,[2,0,2,2,1,0]⟩ by rfl]
  simp [applyRow,cfg,tapes,List.range_succ,moveHead,moveInput,appendAction,
    tab_set _ _ _ _ (Nat.zero_le _),count_start,hBlank,widthHeader,show put blank 0 0=blank from put_same blank 0]

theorem rule_exact (F:Bits) (T w s h p:Nat) (o:Bits) (hp:p≤T)
    (hs:s<3):
    actualRule .search code F (cfg T w s h p o)=
      row s (inputSymbol F h) (countCell w p):=by
  unfold actualRule
  rw [RowPadNative1333.scanned _ _ _ _ _ _ hp]
  have hi:=inputSymbol_bound F h
  have hc:=RowPadNative1333.count_lt w p
  have he:rowIndex .search (cfg T w s h p o).state
      (inputSymbol F (cfg T w s h p o).inputHead) [countCell w p,0]=
      s*36+(inputSymbol F h*9+countCell w p*3):=by
    simp [cfg,rowIndex,search_scans,scanCode]
    omega
  rw [he]
  have hb:s*36+(inputSymbol F h*9+countCell w p*3)<3*36:=by omega
  have hdiv:(s*36+(inputSymbol F h*9+countCell w p*3))/36=s:=by omega
  have hu:(inputSymbol F h*9+countCell w p*3)%36/9=inputSymbol F h:=by omega
  have hv:(s*36+(inputSymbol F h*9+countCell w p*3))%9/3=countCell w p:=by omega
  simp [code,List.getD_eq_getElem?_getD,List.getElem?_range hb,hdiv,hu,hv]

theorem actual_step (F:Bits) (T w s h p:Nat) (o:Bits)
    (hp:p≤T) (hs:s<3):
    step .search (some code) F (cfg T w s h p o)=
      applyRow .search F (cfg T w s h p o) (row s (inputSymbol F h) (countCell w p)):=by
  rw [step]
  change (if s<3 then _ else _) = _
  rw [if_pos hs,rule_exact _ _ _ _ _ _ _ hp hs]

theorem header_true (D:Bits) (w k:Nat) (hk:k<w):
    inputSymbol (widthHeader w++D) (k+1)=2:=by
  have h:=RowPadNative1333.input_bit [] (List.replicate w true) ([false]++D) k (by simp;omega)
  simp [widthHeader,List.getD_eq_getElem?_getD,List.getElem?_replicate,hk,trit,bitNat,List.append_assoc] at h ⊢
  exact h

theorem header_false (D:Bits) (w:Nat):
    inputSymbol (widthHeader w++D) (w+1)=1:=by
  have h:=RowPadNative1333.input_bit (List.replicate w true) [false] D 0 (by decide)
  simpa [widthHeader,trit,bitNat] using h

theorem load_step (D:Bits) (w k T:Nat) (hk:k<w) (hT:w+1≤T):
    step .search (some code) (widthHeader w++D) (cfg T k 1 (k+1) (k+1) [])=
      cfg T (k+1) 1 (k+2) (k+2) []:=by
  have hp:k+1≤T:=by omega
  rw [actual_step _ _ _ _ _ _ _ hp (by decide),header_true D w k hk]
  have hRow:row 1 2 (countCell k (k+1))=⟨1,[1,0,2,2,1,0]⟩:=rfl
  rw [hRow]
  have hc:(tab T (countCell k)).set (k+1) 1=tab T (countCell (k+1)):=by
    rw [tab_set _ _ _ _ hp,count_add]
  have hb:(tab T blank).set 0 0=tab T blank:=by
    rw [tab_set _ _ _ _ (Nat.zero_le _)]
    congr 1
    exact put_same blank 0
  have hh:k+2<=(widthHeader w++D).length+1:=by simp [widthHeader];omega
  have hm:k+1≤(widthHeader w).length+D.length:=by simp [widthHeader];omega
  simp [applyRow,cfg,tapes,List.range_succ,moveHead,moveInput,appendAction,hc,hb,Nat.min_eq_right hh,Nat.min_eq_right hm]

theorem load_all (D:Bits) (w k T:Nat) (hk:k≤w) (hT:w+1≤T):
    iterate (step .search (some code) (widthHeader w++D)) (cfg T 0 1 1 1 []) k=
      cfg T k 1 (k+1) (k+1) []:=by
  induction k with
  | zero=>rfl
  | succ k ih=>
    rw [iterate,ih (by omega)]
    exact load_step D w k T (by omega) hT

theorem delimiter_step (D:Bits) (w T:Nat) (hT:w+1≤T):
    step .search (some code) (widthHeader w++D) (cfg T w 1 (w+1) (w+1) [])=
      cfg T w 2 (w+2) w []:=by
  rw [actual_step _ _ _ _ _ _ _ hT (by decide),header_false D w]
  have hrow:row 1 1 (countCell w (w+1))=⟨2,[countCell w (w+1),0,2,0,1,0]⟩:=rfl
  rw [hrow,RowPadNative1333.apply_preserving _ _ _ _ _ _ _ _ _ _ _ hT]
  have hh:w+2≤(widthHeader w++D).length+1:=by simp [widthHeader]
  have hm:w+1≤(widthHeader w).length+D.length:=by simp [widthHeader]
  simp [moveInput,moveHead,appendAction,Nat.min_eq_right hh,Nat.min_eq_right hm]

theorem rewind_step (D:Bits) (w i T:Nat) (hi:0<i) (hw:i≤w) (hT:w+1≤T):
    step .search (some code) (widthHeader w++D) (cfg T w 2 (w+2) i [])=
      cfg T w 2 (w+2) (i-1) []:=by
  rw [actual_step _ _ _ _ _ _ _ (by omega) (by decide)]
  have hrow:row 2 (inputSymbol (widthHeader w++D) (w+2)) (countCell w i)=
      ⟨2,[countCell w i,0,1,0,1,0]⟩:=by
    simp [row,RowPadNative1333.count_mark w i hi hw]
  rw [hrow,RowPadNative1333.apply_preserving _ _ _ _ _ _ _ _ _ _ _ (by omega)]
  have hh:w+2≤(widthHeader w++D).length+1:=by simp [widthHeader]
  have hm:w+1≤(widthHeader w).length+D.length:=by simp [widthHeader]
  simp [moveInput,moveHead,appendAction,Nat.min_eq_right hh,Nat.min_eq_right hm]

theorem rewind_all (D:Bits) (w i k T:Nat) (hi:i≤w) (hk:k≤i) (hT:w+1≤T):
    iterate (step .search (some code) (widthHeader w++D)) (cfg T w 2 (w+2) i []) k=
      cfg T w 2 (w+2) (i-k) []:=by
  induction k with
  | zero=>rfl
  | succ k ih=>
    rw [iterate,ih (by omega),rewind_step D w (i-k) T (by omega) (by omega) hT]
    congr 1

theorem finish (D:Bits) (w T:Nat):
    step .search (some code) (widthHeader w++D) (cfg T w 2 (w+2) 0 [])=
      cfg T w 3 (w+2) 1 []:=by
  rw [actual_step _ _ _ _ _ _ _ (Nat.zero_le _) (by decide)]
  have hrow:row 2 (inputSymbol (widthHeader w++D) (w+2)) (countCell w 0)=
      ⟨3,[countCell w 0,0,1,2,1,0]⟩:=rfl
  rw [hrow,RowPadNative1333.apply_preserving _ _ _ _ _ _ _ _ _ _ _ (Nat.zero_le _)]
  have hh:w+2≤(widthHeader w++D).length+1:=by simp [widthHeader]
  have hm:w+1≤(widthHeader w).length+D.length:=by simp [widthHeader]
  simp [moveInput,moveHead,appendAction,Nat.min_eq_right hh,Nat.min_eq_right hm]

def loadTime (w:Nat):Nat:=2*w+3

theorem loader_run (D:Bits) (w T:Nat) (hT:w+1≤T):
    iterate (step .search (some code) (widthHeader w++D)) (initial .search (some code) T)
      (loadTime w)=cfg T w 3 (w+2) 1 []:=by
  let G:=step .search (some code) (widthHeader w++D)
  have h0:iterate G (initial .search (some code) T) 1=cfg T 0 1 1 1 []:=start D w T
  have h1:iterate G (cfg T 0 1 1 1 []) w=cfg T w 1 (w+1) (w+1) []:=
    load_all D w w T (Nat.le_refl _) hT
  have h2:iterate G (cfg T w 1 (w+1) (w+1) []) 1=cfg T w 2 (w+2) w []:=
    delimiter_step D w T hT
  have h3:iterate G (cfg T w 2 (w+2) w []) w=cfg T w 2 (w+2) 0 []:=by
    simpa using rewind_all D w w w T (Nat.le_refl _) (Nat.le_refl _) hT
  have h4:iterate G (cfg T w 2 (w+2) 0 []) 1=cfg T w 3 (w+2) 1 []:=finish D w T
  change iterate G _ (loadTime w)=_
  rw [show loadTime w=(((1+w)+1)+w)+1 by unfold loadTime;omega,iterate_add,
    iterate_add,iterate_add,iterate_add,h0,h1,h2,h3,h4]


theorem loader_live (D:Bits) (w T j:Nat) (hT:w+1≤T) (hj:j<loadTime w):
    (iterate (step .search (some code) (widthHeader w++D)) (initial .search (some code) T) j).state<code.q:=by
  let G:=step .search (some code) (widthHeader w++D)
  have h0:iterate G (initial .search (some code) T) 1=cfg T 0 1 1 1 []:=start D w T
  have h1:iterate G (cfg T 0 1 1 1 []) w=cfg T w 1 (w+1) (w+1) []:=
    load_all D w w T (Nat.le_refl _) hT
  have h2:iterate G (cfg T w 1 (w+1) (w+1) []) 1=cfg T w 2 (w+2) w []:=
    delimiter_step D w T hT
  have hj':j<2*w+3:=hj
  change (iterate G (initial .search (some code) T) j).state<code.q
  by_cases h:j=0
  · subst j
    rw [iterate,init_true]
    change 0<3
    decide
  · by_cases h':j≤w+1
    · rw [show j=1+(j-1) by omega,iterate_add,h0,load_all D w _ T (by omega) hT]
      change 1<3
      decide
    · let k:=j-(1+w+1)
      have hk:k≤w:=by dsimp [k];omega
      rw [show j=(1+w+1)+k by dsimp [k];omega,
        iterate_add,iterate_add,iterate_add,h0,h1,h2,rewind_all D w w k T (Nat.le_refl _) hk hT]
      change 2<3
      decide

#print axioms loader_live

#print axioms code_legal
#print axioms loader_run
end ATG.PaperII.WidthRegister1341
