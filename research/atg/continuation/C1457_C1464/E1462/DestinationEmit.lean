import PulseArithmetic
import FlaggedWire
/-! Actual native destination bit serializer; reads little-endian physical register in reverse, preserving both tapes. -/
namespace ATG.PaperII.DestinationEmit1462
open PaperI.Native ATG.PaperII.Loader
open ATG.PaperII.UnaryHalve1349 (cfg scanned flipCfg flipRow flip_cfg marker_iff)
open ATG.PaperII.RowPadNative1333 (countCell count_lt)
open ATG.PaperII.StatusStrip1308 (put put_same iterate_add)
open ATG.PaperII.ThresholdNative1365 (orient)
open ATG.PaperII.CountedCycle1381 (out)
open ATG.PaperII.PositiveNativeRecord1276.Standalone (iterate)
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

def row0 (s u v:Nat):Row:=
  if s=0 then ⟨1,[u,v,1,2,2,0]⟩
  else if s=1 then
    if u=0 then ⟨2,[u,v,1,0,0,0]⟩ else ⟨1,[u,v,1,2,2,0]⟩
  else if v=2 then ⟨4,[u,v,1,1,1,0]⟩
  else ⟨2,[u,v,1,0,0,u]⟩
def row (mir:Bool) (s u v:Nat):Row:=if mir then flipRow (row0 s v u) else row0 s u v

def code (mir:Bool):Code:=⟨4,(List.range 144).map (fun j=>row mir (j/36) (j%9/3) (j%3))⟩

theorem legal (mir:Bool):Legal .search (code mir):=by
  cases mir <;> refine ⟨by decide,by decide,?_⟩
  · have h:(code false).rows.all (rowOK .search 4)=true:=by decide
    exact List.all_eq_true.mp h
  · have h:(code true).rows.all (rowOK .search 4)=true:=by decide
    exact List.all_eq_true.mp h

def C (mir:Bool) (T s h p:Nat) (f:Nat→Nat) (o:Bits):Config:=out (orient mir (cfg T s h p p f (countCell 1))) o

theorem rule_exact (mir:Bool) (F:Bits) (T s h i j:Nat) (f g:Nat→Nat) (o:Bits)
    (hi:i≤T) (hj:j≤T) (hs:s<4) (hf:f i<3) (hg:g j<3):
    actualRule .search (code mir) F (out (cfg T s h i j f g) o)=row mir s (f i) (g j):=by
  unfold actualRule
  have he:scannedWork .search (out (cfg T s h i j f g) o)=[f i,g j]:=by
    change scannedWork .search (cfg T s h i j f g)=[f i,g j]
    exact scanned T s h i j f g hi hj
  rw [he]
  have hInput:=inputSymbol_bound F h
  have he:rowIndex .search (out (cfg T s h i j f g) o).state (inputSymbol F (out (cfg T s h i j f g) o).inputHead) [f i,g j]=s*36+(inputSymbol F h*9+f i*3+g j):=by
    simp [cfg,out,rowIndex,search_scans,scanCode];omega
  rw [he]
  have hb:s*36+(inputSymbol F h*9+f i*3+g j)<144:=by omega
  have hdiv:(s*36+(inputSymbol F h*9+f i*3+g j))/36=s:=by omega
  have hu:(s*36+(inputSymbol F h*9+f i*3+g j))%9/3=f i:=by omega
  have hv:(s*36+(inputSymbol F h*9+f i*3+g j))%3=g j:=by omega
  simp [code,List.getD_eq_getElem?_getD,List.getElem?_range hb,hdiv,hu,hv]

theorem orient_step (mir:Bool) (F:Bits) (T s h i j:Nat) (f g:Nat→Nat) (o:Bits)
    (hi:i≤T) (hj:j≤T) (hs:s<4) (hf:f i<3) (hg:g j<3):
    step .search (some (code mir)) F (out (orient mir (cfg T s h i j f g)) o)=
      applyRow .search F (out (orient mir (cfg T s h i j f g)) o) (if mir then flipRow (row0 s (f i) (g j)) else row0 s (f i) (g j)):=by
  cases mir
  · simp only [orient,if_false,Bool.false_eq_true]
    rw [step]
    change (if s<4 then _ else _)=_
    rw [if_pos hs,rule_exact _ _ _ _ _ _ _ _ _ _ hi hj hs hf hg];rfl
  · simp only [orient,if_true,flip_cfg]
    rw [step]
    change (if s<4 then _ else _)=_
    rw [if_pos hs,rule_exact _ _ _ _ _ _ _ _ _ _ hj hi hs hg hf];rfl

theorem apply_preserving (mir:Bool) (F:Bits) (T s h p d mw ap:Nat) (f:Nat→Nat) (o:Bits) (hp:p≤T):
    applyRow .search F (C mir T s h p f o)
      (if mir then flipRow ⟨d,[f p,countCell 1 p,1,mw,mw,ap]⟩ else ⟨d,[f p,countCell 1 p,1,mw,mw,ap]⟩)=
    C mir T d (moveInput F.length h 1) (moveHead p mw) f (o++appendAction .search ap):=by
  have h0:(ATG.PaperII.StatusStrip1308.tab T f).set p (f p)=ATG.PaperII.StatusStrip1308.tab T f:=by
    rw [ATG.PaperII.StatusStrip1308.tab_set _ _ _ _ hp,put_same]
  have h1:(ATG.PaperII.StatusStrip1308.tab T (countCell 1)).set p (countCell 1 p)=ATG.PaperII.StatusStrip1308.tab T (countCell 1):=by
    rw [ATG.PaperII.StatusStrip1308.tab_set _ _ _ _ hp,put_same]
  cases mir <;> simp [applyRow,C,orient,cfg,flipCfg,flipRow,out,tapes,List.range_succ,moveHead,h0,h1]

theorem start (mir:Bool) (F:Bits) (T h:Nat) (f:Nat→Nat) (o:Bits) (hf:∀ j,f j<3) (hh:h≤F.length+1):
    step .search (some (code mir)) F (C mir T 0 h 0 f o)=C mir T 1 h 1 f o:=by
  rw [show C mir T 0 h 0 f o=out (orient mir (cfg T 0 h 0 0 f (countCell 1))) o by rfl,
      orient_step _ _ _ _ _ _ _ _ _ _ (Nat.zero_le _) (Nat.zero_le _) (by decide) (hf _) (count_lt _ _)]
  change applyRow .search F (C mir T 0 h 0 f o) _=_
  rw [show row0 0 (f 0) (countCell 1 0)=⟨1,[f 0,countCell 1 0,1,2,2,0]⟩ by rfl,
      apply_preserving _ _ _ _ _ _ _ _ _ _ _ (Nat.zero_le _)]
  simp [C,moveInput,moveHead,appendAction,Nat.min_eq_right hh]

theorem advance (mir:Bool) (F:Bits) (T h p:Nat) (f:Nat→Nat) (o:Bits) (hf:∀ j,f j<3) (hn:f p≠0) (hp:p≤T) (hh:h≤F.length+1):
    step .search (some (code mir)) F (C mir T 1 h p f o)=C mir T 1 h (p+1) f o:=by
  unfold C
  rw [orient_step _ _ _ _ _ _ _ _ _ _ hp hp (by decide) (hf _) (count_lt _ _)]
  change applyRow .search F (C mir T 1 h p f o) _=_
  rw [show row0 1 (f p) (countCell 1 p)=⟨1,[f p,countCell 1 p,1,2,2,0]⟩ by simp [row0,hn],
      apply_preserving _ _ _ _ _ _ _ _ _ _ _ hp]
  simp [C,moveInput,moveHead,appendAction,Nat.min_eq_right hh]

theorem advances (mir:Bool) (F:Bits) (T h n:Nat) (f:Nat→Nat) (o:Bits) (hf:∀ j,f j<3)
    (hn:∀ j,0<j→j≤n→f j≠0) (hT:n+1≤T) (hh:h≤F.length+1):
    iterate (step .search (some (code mir)) F) (C mir T 1 h 1 f o) n=C mir T 1 h (n+1) f o:=by
  induction n with
  | zero=>rfl
  | succ n ih=>rw [iterate,ih (fun j h1 h2=>hn j h1 (by omega)) (by omega),advance _ _ _ _ _ _ _ hf (hn _ (by omega) (by omega)) (by omega) hh]

theorem turn (mir:Bool) (F:Bits) (T h n:Nat) (f:Nat→Nat) (o:Bits) (hf:∀ j,f j<3) (hn:f (n+1)=0) (hT:n+1≤T) (hh:h≤F.length+1):
    step .search (some (code mir)) F (C mir T 1 h (n+1) f o)=C mir T 2 h n f o:=by
  unfold C
  rw [orient_step _ _ _ _ _ _ _ _ _ _ hT hT (by decide) (hf _) (count_lt _ _)]
  change applyRow .search F (C mir T 1 h (n+1) f o) _=_
  rw [show row0 1 (f (n+1)) (countCell 1 (n+1))=⟨2,[f (n+1),countCell 1 (n+1),1,0,0,0]⟩ by simp [row0,hn],
      apply_preserving _ _ _ _ _ _ _ _ _ _ _ hT]
  simp [C,moveInput,moveHead,appendAction,Nat.min_eq_right hh]

def reverseRead (f:Nat→Nat):Nat→Bits
  | 0=>[]
  | n+1=>(f (n+1)==2)::reverseRead f n

theorem emit (mir:Bool) (F:Bits) (T h n:Nat) (f:Nat→Nat) (o:Bits) (hf:∀ j,f j<3) (hn:f (n+1)≠0) (hT:n+1≤T) (hh:h≤F.length+1):
    step .search (some (code mir)) F (C mir T 2 h (n+1) f o)=C mir T 2 h n f (o++[f (n+1)==2]):=by
  unfold C
  rw [orient_step _ _ _ _ _ _ _ _ _ _ hT hT (by decide) (hf _) (count_lt _ _)]
  change applyRow .search F (C mir T 2 h (n+1) f o) _=_
  have hv:countCell 1 (n+1)≠2:=by rw [ne_eq,marker_iff];omega
  rw [show row0 2 (f (n+1)) (countCell 1 (n+1))=⟨2,[f (n+1),countCell 1 (n+1),1,0,0,f (n+1)]⟩ by simp [row0,hv],
      apply_preserving _ _ _ _ _ _ _ _ _ _ _ hT]
  have hu:f (n+1)=1∨f (n+1)=2:=by have :=hf (n+1);omega
  rcases hu with hu|hu <;> simp [C,moveInput,moveHead,appendAction,Nat.min_eq_right hh,hu]

theorem emits (mir:Bool) (F:Bits) (T h n:Nat) (f:Nat→Nat) (o:Bits) (hf:∀ j,f j<3)
    (hn:∀ j,0<j→j≤n→f j≠0) (hT:n≤T) (hh:h≤F.length+1):
    iterate (step .search (some (code mir)) F) (C mir T 2 h n f o) n=C mir T 2 h 0 f (o++reverseRead f n):=by
  induction n generalizing o with
  | zero=>simp [iterate,reverseRead]
  | succ n ih=>
    rw [show n+1=1+n by omega,iterate_add]
    simp only [iterate, Nat.add_comm 1 n]
    rw [emit _ _ _ _ _ _ _ hf (hn _ (by omega) (by omega)) hT hh,ih _ (fun j h1 h2=>hn j h1 (by omega)) (by omega)]
    simp [reverseRead,List.append_assoc]

theorem finish (mir:Bool) (F:Bits) (T h:Nat) (f:Nat→Nat) (o:Bits) (hf:∀ j,f j<3) (hh:h≤F.length+1):
    step .search (some (code mir)) F (C mir T 2 h 0 f o)=C mir T 4 h 0 f o:=by
  unfold C
  rw [orient_step _ _ _ _ _ _ _ _ _ _ (Nat.zero_le _) (Nat.zero_le _) (by decide) (hf _) (count_lt _ _)]
  change applyRow .search F (C mir T 2 h 0 f o) _=_
  rw [show row0 2 (f 0) (countCell 1 0)=⟨4,[f 0,countCell 1 0,1,1,1,0]⟩ by rfl,
      apply_preserving _ _ _ _ _ _ _ _ _ _ _ (Nat.zero_le _)]
  simp [C,moveInput,moveHead,appendAction,Nat.min_eq_right hh]

theorem run (mir:Bool) (F:Bits) (T h n:Nat) (f:Nat→Nat) (o:Bits) (hf:∀ j,f j<3)
    (hn:∀ j,0<j→j≤n→f j≠0) (hz:f (n+1)=0) (hT:n+1≤T) (hh:h≤F.length+1):
    iterate (step .search (some (code mir)) F) (C mir T 0 h 0 f o) (2*n+3)=C mir T 4 h 0 f (o++reverseRead f n):=by
  rw [show 2*n+3=(((1+n)+1)+n)+1 by omega,iterate_add,iterate_add,iterate_add,iterate_add]
  change step _ _ _ (iterate _ (step _ _ _ (iterate _ (step _ _ _ (C mir T 0 h 0 f o)) n)) n)=_
  rw [start _ _ _ _ _ _ hf hh,advances _ _ _ _ _ _ _ hf hn hT hh,turn _ _ _ _ _ _ _ hf hz hT hh,
    emits _ _ _ _ _ _ _ hf hn (by omega) hh,finish _ _ _ _ _ _ hf hh]

open ATG.PaperII.PulseArithmetic1405 (cell cell_lt)

theorem reverseRead_cell (bs:Bits) (n:Nat) (hn:n≤bs.length):
    reverseRead (cell bs) n=(bs.take n).reverse:=by
  induction n with
  | zero=>rfl
  | succ n ih=>
    have hidx:n<bs.length:=by omega
    rw [reverseRead,List.take_succ_eq_append_getElem hidx,List.reverse_append,ih (by omega)]
    have hb:(cell bs (n+1)==2)=bs[n]:=by
      simp [cell,List.getElem?_eq_getElem hidx]
      cases bs[n] <;> decide
    rw [hb]
    rfl

theorem cell_nonblank (bs:Bits) (j:Nat) (hj:0<j) (h:j≤bs.length):cell bs j≠0:=by
  have hi:j-1<bs.length:=by omega
  simp [cell,show j≠0 by omega,List.getElem?_eq_getElem hi]
  cases bs[j-1] <;> decide

theorem cell_blank (bs:Bits):cell bs (bs.length+1)=0:=by simp [cell,List.getElem?_eq_none]

theorem run_word (mir:Bool) (F:Bits) (T h:Nat) (bs o:Bits) (hT:bs.length+1≤T) (hh:h≤F.length+1):
    iterate (step .search (some (code mir)) F) (C mir T 0 h 0 (cell bs) o) (2*bs.length+3)=
    C mir T 4 h 0 (cell bs) (o++bs.reverse):=by
  rw [run _ _ _ _ _ _ _ (cell_lt bs) (cell_nonblank bs) (cell_blank bs) hT hh,
      reverseRead_cell bs bs.length (Nat.le_refl _)]
  simp

theorem beValue_snoc (bs:Bits) (b:Bool):beValue (bs++[b])=2*beValue bs+bitNat b:=by
  induction bs with
  | nil=>simp [beValue]
  | cons a bs ih=>
    change bitNat a * 2^(bs++[b]).length + beValue (bs++[b])=2*(bitNat a*2^bs.length+beValue bs)+bitNat b
    rw [ih]
    simp only [List.length_append,List.length_cons,List.length_nil,Nat.zero_add,Nat.pow_succ]
    cases a <;> simp [bitNat,Nat.mul_comm,Nat.mul_left_comm] <;> omega

theorem reverse_value (bs:Bits):beValue bs.reverse=ATG.PaperII.PulseArithmetic1405.value bs:=by
  induction bs with
  | nil=>rfl
  | cons b bs ih=>rw [List.reverse_cons,beValue_snoc,ih];cases b <;> simp [bitNat,ATG.PaperII.PulseArithmetic1405.value,Nat.add_comm]

theorem native_beBits (mir:Bool) (F:Bits) (T h:Nat) (bs o:Bits) (hT:bs.length+1≤T) (hh:h≤F.length+1):
    iterate (step .search (some (code mir)) F) (C mir T 0 h 0 (cell bs) o) (2*bs.length+3)=
    C mir T 4 h 0 (cell bs) (o++beBits bs.length (ATG.PaperII.PulseArithmetic1405.value bs)):=by
  rw [run_word _ _ _ _ _ _ hT hh]
  have he:bs.reverse=beBits bs.length (ATG.PaperII.PulseArithmetic1405.value bs):=by
    apply ATG.PaperII.FlaggedWire1325.beValue_inj_width
    · simp [beBits_length]
    · rw [reverse_value,beBits_value _ _ (ATG.PaperII.PulseArithmetic1405.value_bound bs)]
  rw [he]

#print axioms native_beBits
#print axioms run
#print axioms run_word
end ATG.PaperII.DestinationEmit1462
