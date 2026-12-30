import WidthRegister
import CanonicalDeadline
/-! Actual native search branch composition. The foundational branch
row/trajectory lemmas are adapted literally from the already checked
decision counterpart; search append-output actions are retained exactly.
Then the width loader and the variable row body loader are linked. -/
namespace ATG.PaperII.WidthBodyLink1341
open PaperI.Native ATG.PaperII.Loader
open ATG.PaperII.Comparator (branchCode branchCfg branchDest branchRow branch_live_id)
open ATG.PaperII.CanonicalDeadline1284 (iterate_inv)
open ATG.PaperII.StatusStrip1308 (iterate_add)
open ATG.PaperII.PositiveNativeRecord1276.Standalone (iterate iterate_chain)
set_option maxRecDepth 10000

theorem branch_legal (C D:Code) (yes no:Nat)
    (hc:Legal .search C) (hd:Legal .search D) (hy:yes≤D.q+1) (hn:no≤D.q+1):
    Legal .search (branchCode C D yes no):=by
  refine ⟨by have := hc.1; simp [branchCode]; omega,?_,?_⟩
  · simp [branchCode,hc.2.1,hd.2.1,Nat.add_mul]
  · intro r hr
    simp only [branchCode,List.mem_append,List.mem_map] at hr
    rcases hr with ⟨r,hr,rfl⟩ | ⟨r,hr,rfl⟩
    · rcases (rowOK_iff _ _ _).mp (hc.2.2 _ hr) with ⟨he,hl,ha⟩
      refine (rowOK_iff _ _ _).mpr ⟨?_,hl,ha⟩
      simp only [branchCode,branchRow,branchDest]
      by_cases h0:r.dest=C.q
      · rw [if_pos h0];omega
      · rw [if_neg h0]
        by_cases h1:r.dest=C.q+1
        · rw [if_pos h1];omega
        · rw [if_neg h1];omega
    · obtain ⟨he,hl,ha⟩:=(rowOK_iff _ _ _).mp (hd.2.2 _ hr)
      refine (rowOK_iff _ _ _).mpr ⟨?_,hl,ha⟩
      change C.q+r.dest≤C.q+D.q+1
      omega

theorem branch_rule (C D : Code) (F : Bits) (c : Config) (yes no : Nat)
    (hc : Legal .search C) (hs : c.state<C.q)
    (hw : ∀ a∈scannedWork .search c,a<3) :
    actualRule .search (branchCode C D yes no) F c=
      branchRow C.q (C.q+yes) (C.q+no) (actualRule .search C F c) := by
  let j:=rowIndex .search c.state (inputSymbol F c.inputHead) (scannedWork .search c)
  have hj : j<C.rows.length := by
    rw [hc.2.1]
    exact rowIndex_bound _ _ _ _ _ hs (inputSymbol_bound _ _) (by simp [scannedWork]) hw
  unfold actualRule branchCode
  change (C.rows.map (branchRow C.q (C.q+yes) (C.q+no)) ++ D.rows.map (shiftRow C.q)).getD j _ =
    branchRow C.q (C.q+yes) (C.q+no) (C.rows.getD j _)
  rw [List.getD_eq_getElem?_getD,List.getElem?_append_left (by simpa using hj)]
  simp [List.getElem?_eq_getElem hj,List.getD_eq_getElem?_getD]

theorem branch_step (C D : Code) (F : Bits) (c : Config) (yes no : Nat)
    (hc : Legal .search C) (hs : c.state<C.q)
    (hw : ∀ a∈scannedWork .search c,a<3) :
    step .search (some (branchCode C D yes no)) F c=
      branchCfg C.q (C.q+yes) (C.q+no) (step .search (some C) F c) := by
  have hs' : c.state<(branchCode C D yes no).q := by simp [branchCode]; omega
  simp only [step,hs,hs',if_pos]
  rw [branch_rule C D F c yes no hc hs hw]
  rfl

/-- Preserve the actual trajectory through the unique first exit, with
only the last state redirected to the appropriate live continuation. -/
theorem branch_chain (C D : Code) (F : Bits) (c : Config) (yes no T i t : Nat)
    (hc : Legal .search C)
    (hi : PaperI.Native.Inv .search (some C) F T i c)
    (hl : ∀ j<t, ((makeChain (step .search (some C) F) c t).getD j c).state<C.q)
    (hzero : c.state<C.q) :
    makeChain (step .search (some (branchCode C D yes no)) F) c t =
      (makeChain (step .search (some C) F) c t).map
        (branchCfg C.q (C.q+yes) (C.q+no)) := by
  induction t generalizing i c with
  | zero =>
    simp [makeChain,branch_live_id C.q (C.q+yes) (C.q+no) c hzero]
  | succ t ih =>
    rw [makeChain,makeChain,List.map_cons]
    rw [branch_live_id C.q (C.q+yes) (C.q+no) c hzero,branch_step C D F c yes no hc hzero (inv_scanned hi)]
    cases t with
    | zero => rfl
    | succ t =>
      have hn : (step .search (some C) F c).state<C.q := by
        exact hl 1 (by omega)
      rw [branch_live_id C.q (C.q+yes) (C.q+no) _ hn]
      apply congrArg (List.cons c)
      apply ih _ (i+1) (inv_step (serialize_exact .search C hc) hi) _ hn
      intro j hj
      have hh := hl (j+1) (by omega)
      change ((makeChain _ _ (t+1)).getD j c).state<C.q at hh
      rw [makeChain_getD_at _ _ c _ _ (by omega)] at hh
      rw [makeChain_getD_at _ _ _ _ _ (by omega)]
      exact hh

theorem branch_suffix_row (C D : Code) (yes no j : Nat) (hc : Legal .search C)
    (hj : j<D.rows.length) :
    (branchCode C D yes no).rows.getD (C.q*scans .search+j) (defaultRow (branchCode C D yes no).q)=
      shiftRow C.q (D.rows.getD j (defaultRow D.q)) := by
  unfold branchCode
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by simp [hc.2.1]),List.length_map,hc.2.1,
    Nat.add_sub_cancel_left]
  simp [List.getElem?_eq_getElem hj]

theorem branch_suffix_rule (C D : Code) (F : Bits) (c : Config) (yes no : Nat)
    (hc : Legal .search C) (hd : Legal .search D) (hs : c.state<D.q)
    (hw : ∀ a∈scannedWork .search c,a<3) :
    actualRule .search (branchCode C D yes no) F (shiftConfig C.q c)=
      shiftRow C.q (actualRule .search D F c) := by
  let j:=rowIndex .search c.state (inputSymbol F c.inputHead) (scannedWork .search c)
  have hj : j<D.rows.length := by
    rw [hd.2.1]
    exact rowIndex_bound _ _ _ _ _ hs (inputSymbol_bound _ _) (by simp [scannedWork]) hw
  have hr : rowIndex .search (shiftConfig C.q c).state
      (inputSymbol F (shiftConfig C.q c).inputHead)
      (scannedWork .search (shiftConfig C.q c))=C.q*scans .search+j := by
    simp [shiftConfig,scannedWork,rowIndex,j,Nat.add_mul,Nat.add_assoc]
  unfold actualRule
  rw [hr,branch_suffix_row C D yes no j hc hj]

theorem branch_suffix_step (C D : Code) (F : Bits) (c : Config) (yes no : Nat)
    (hc : Legal .search C) (hd : Legal .search D)
    (hw : ∀ a∈scannedWork .search c,a<3) :
    step .search (some (branchCode C D yes no)) F (shiftConfig C.q c)=
      shiftConfig C.q (step .search (some D) F c) := by
  by_cases hs : c.state<D.q
  · have hs' : (shiftConfig C.q c).state<(branchCode C D yes no).q := by
      simp [shiftConfig,branchCode,hs]
    simp only [step,hs,hs',if_pos]
    rw [branch_suffix_rule C D F c yes no hc hd hs hw]
    rfl
  · have hs' : (branchCode C D yes no).q≤(shiftConfig C.q c).state := by
      simp [shiftConfig,branchCode]; omega
    rw [terminal_frozen hs',terminal_frozen (Nat.le_of_not_gt hs)]

theorem branch_suffix_chain (C D : Code) (F : Bits) (c : Config) (yes no T i n : Nat)
    (hc : Legal .search C) (hd : Legal .search D)
    (hi : PaperI.Native.Inv .search (some D) F T i c) :
    makeChain (step .search (some (branchCode C D yes no)) F) (shiftConfig C.q c) n =
      (makeChain (step .search (some D) F) c n).map (shiftConfig C.q) := by
  induction n generalizing c i with
  | zero => rfl
  | succ n ih =>
    rw [makeChain,makeChain,List.map_cons,branch_suffix_step C D F c yes no hc hd (inv_scanned hi)]
    rw [ih _ (i+1) (inv_step (serialize_exact .search D hd) hi)]


def linked (pad:Bool):Code:=branchCode WidthRegister1341.code (RowPadNative1333.code pad) 0 4

theorem linked_legal (pad:Bool):Legal .search (linked pad):=
  branch_legal _ _ _ _ WidthRegister1341.code_legal (RowPadNative1333.code_legal pad)
    (by decide +revert) (by decide +revert)

theorem linked_parse (pad:Bool):parseMarked .search (markedCode .search (linked pad))=some (linked pad):=
  serialize_exact _ _ (linked_legal pad)

/-- Actual prefix trace of the combined source table. The old accepting
terminal is relocated to the first live row-body state; same native
configuration, input cursor, register cells and empty output. -/
theorem linked_prefix (pad:Bool) (D:Bits) (w T:Nat) (hT:w+1≤T):
    iterate (step .search (some (linked pad)) (WidthRegister1341.widthHeader w++D))
      (initial .search (some (linked pad)) T) (WidthRegister1341.loadTime w)=
        shiftConfig 3 (RowPadNative1333.cfg T w 0 (w+2) 1 []):=by
  let C:=WidthRegister1341.code
  let F:=WidthRegister1341.widthHeader w++D
  let t:=WidthRegister1341.loadTime w
  let c:=initial .search (some C) T
  have hc:initial .search (some (linked pad)) T=c:=by
    simp [c,C,initial,linked,branchCode,WidthRegister1341.code,RowPadNative1333.code]
  have hi:Inv .search (some C) F T 0 c:=initial_inv _ _ _ _
  have hl:∀ j<t,((makeChain (step .search (some C) F) c t).getD j c).state<C.q:=by
    intro j hj
    rw [makeChain_getD_at _ _ _ _ _ (by omega),←iterate_chain]
    exact WidthRegister1341.loader_live D w T j hT hj
  have hz:c.state<C.q:=by
    have h:=WidthRegister1341.loader_live D w T 0 hT (by unfold WidthRegister1341.loadTime;omega)
    exact h
  have hchain:=branch_chain C (RowPadNative1333.code pad) F c 0 4 T 0 t
    WidthRegister1341.code_legal hi hl hz
  have hlen:t<(makeChain (step .search (some C) F) c t).length:=by simp [makeChain_length]
  have hlast:(makeChain (step .search (some C) F) c t).getD t c=
      RowPadNative1333.cfg T w 3 (w+2) 1 []:=by
    rw [←iterate_chain]
    exact WidthRegister1341.loader_run D w T hT
  rw [hc]
  change iterate (step .search (some (branchCode C (RowPadNative1333.code pad) 0 4)) F) c t=_
  rw [iterate_chain,hchain,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hlen]
  have hlast':(makeChain (step .search (some C) F) c t)[t]=
      RowPadNative1333.cfg T w 3 (w+2) 1 []:=by
    simpa [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hlen] using hlast
  simp only [Option.map_some,Option.getD_some,hlast']
  rfl

/-- Exact initial preloaded invariant for the row-body stage from the
actual completed loader. No separately postulated contents. -/
theorem linked_body_inv (pad:Bool) (D:Bits) (w T:Nat) (hT:w+1≤T):
    Inv .search (some (RowPadNative1333.code pad)) (WidthRegister1341.widthHeader w++D)
      T (WidthRegister1341.loadTime w) (RowPadNative1333.cfg T w 0 (w+2) 1 []):=by
  have hi:=iterate_inv .search WidthRegister1341.code (WidthRegister1341.widthHeader w++D)
    T (WidthRegister1341.loadTime w) (serialize_exact _ _ WidthRegister1341.code_legal)
  rw [WidthRegister1341.loader_run D w T hT] at hi
  obtain ⟨_,h1,h2,h3,h4,h5,h6⟩:=hi
  exact ⟨by change 0≤4;decide,h1,h2,h3,h4,h5,h6⟩

/-- Source suffix shift transport follows the actual original appended
machine, including actual append-output actions and frozen terminals. -/
theorem suffix_iteration (C D:Code) (F:Bits) (c:Config) (yes no T i n:Nat)
    (hc:Legal .search C) (hd:Legal .search D)
    (hi:Inv .search (some D) F T i c):
    iterate (step .search (some (branchCode C D yes no)) F) (shiftConfig C.q c) n=
      shiftConfig C.q (iterate (step .search (some D) F) c n):=by
  have h:=branch_suffix_chain C D F c yes no T i n hc hd hi
  have hlen:n<(makeChain (step .search (some D) F) c n).length:=by simp [makeChain_length]
  rw [iterate_chain,iterate_chain,h,List.getD_eq_getElem?_getD,List.getElem?_map,
    List.getElem?_eq_getElem hlen]
  simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hlen]

/-- Full true-origin source run on raw unary-width-header plus variable
old-row body. The actual input cursor is carried directly from loader
to row-body machine; no generated external word or reinitialization. -/
theorem linked_body (pad:Bool) (rs:List Bits) (w T:Nat)
    (hw:0<w) (hr:∀ r∈rs,r.length=w) (hT:w+1≤T):
    let F:=WidthRegister1341.widthHeader w++rs.flatten
    let t:=WidthRegister1341.loadTime w+rs.length*(2*w+3)+1
    iterate (step .search (some (linked pad)) F) (initial .search (some (linked pad)) T) t=
      shiftConfig 3 (RowPadNative1333.cfg T w 3 (F.length+1) 1 (RowPadNative1333.padRows pad rs)):=by
  intro F t
  let p:=WidthRegister1341.widthHeader w
  let G:=step .search (some (linked pad)) F
  let k:=rs.length*(2*w+3)
  let c:=RowPadNative1333.cfg T w 0 (w+2) 1 []
  have hp:p.length=w+1:=by simp [p,WidthRegister1341.widthHeader]
  have hpre:iterate G (initial .search (some (linked pad)) T) (WidthRegister1341.loadTime w)=
      shiftConfig 3 c:=linked_prefix pad rs.flatten w T hT
  have hInv:=linked_body_inv pad rs.flatten w T hT
  have hrows:=RowPadNative1333.rows_run pad p [] [] rs T w hr hw hT
  have he:iterate (step .search (some (RowPadNative1333.code pad)) F) c k=
      RowPadNative1333.cfg T w 0 (F.length+1) 1 (RowPadNative1333.padRows pad rs):=by
    simpa [F,p,hp,k,c,List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hrows
  have hlast:iterate (step .search (some (RowPadNative1333.code pad)) F) c (k+1)=
      RowPadNative1333.cfg T w 3 (F.length+1) 1 (RowPadNative1333.padRows pad rs):=by
    rw [iterate,he]
    exact RowPadNative1333.accept_eof pad F _ T w hw hT
  change iterate G _ (WidthRegister1341.loadTime w+k+1)=_
  rw [show WidthRegister1341.loadTime w+k+1=WidthRegister1341.loadTime w+(k+1) by omega,
    iterate_add,hpre]
  change iterate (step .search (some (branchCode WidthRegister1341.code (RowPadNative1333.code pad) 0 4)) F)
    (shiftConfig WidthRegister1341.code.q c) (k+1)=_
  rw [suffix_iteration _ _ _ _ _ _ T (WidthRegister1341.loadTime w) _
    WidthRegister1341.code_legal (RowPadNative1333.code_legal pad) hInv,hlast]
  rfl


/-- Original native legal old source table, when given the explicit
unary old-row width header, is physically re-emitted at exact new
destination width through the true origin of one combined native
source machine. No preloaded register and no row-by-row numerical
destination decoding. The padding mode is the E1333 exact width bit. -/
theorem linked_old_body (H:Code) (T:Nat) (hH:Legal .search H)
    (hT:rowWidth .search H.q+1≤T):
    let w:=rowWidth .search H.q
    let D:=bodyBits .search H.q H.rows
    let F:=WidthRegister1341.widthHeader w++D
    let pad:=RowPadNative1333.widenPad H.q
    iterate (step .search (some (linked pad)) F) (initial .search (some (linked pad)) T)
      (WidthRegister1341.loadTime w+H.rows.length*(2*w+3)+1)=
        shiftConfig 3 (RowPadNative1333.cfg T w 3 (F.length+1) 1
          (FlaggedWire1325.widenBody H.q D)):=by
  intro w D F pad
  let rs:=H.rows.map (rowBits .search H.q)
  have hR:∀ r∈rs,r.length=w:=by
    intro r hr
    obtain ⟨R,hR,rfl⟩:=List.mem_map.mp hr
    exact rowBits_length _ _ _ (hH.2.2 _ hR)
  have hw:0<w:=by unfold w rowWidth; simp [fields]
  have he:=linked_body pad rs w T hw hR hT
  have hs:rs.length=H.rows.length:=by simp [rs]
  have hD:rs.flatten=D:=rfl
  change iterate (step .search (some (linked pad)) (WidthRegister1341.widthHeader w++rs.flatten))
    (initial .search (some (linked pad)) T) (WidthRegister1341.loadTime w+rs.length*(2*w+3)+1)=_ at he
  rw [hs,hD,RowPadNative1333.reemit_body H hH] at he
  exact he


theorem equal_rows_length (rs:List Bits) (w:Nat) (hr:∀ r∈rs,r.length=w):
    rs.flatten.length=rs.length*w:=by
  induction rs with
  | nil=>simp
  | cons r rs ih=>
    have he:r.length=w:=hr _ (by simp)
    have hR:∀ x∈rs,x.length=w:=fun x hx=>hr _ (by simp [hx])
    simp [he,ih hR,Nat.add_mul,Nat.add_comm]

/-- Explicit width header plus original row body needs only linear
actual elapsed ticks in this primitive, independent of q's value. -/
theorem linked_elapsed_linear (rs:List Bits) (w:Nat) (hw:0<w)
    (hr:∀ r∈rs,r.length=w):
    WidthRegister1341.loadTime w+rs.length*(2*w+3)+1≤
      5*(WidthRegister1341.widthHeader w++rs.flatten).length:=by
  have hm:2*w+3≤5*w:=by omega
  rw [List.length_append,show (WidthRegister1341.widthHeader w).length=w+1 by simp [WidthRegister1341.widthHeader],
    equal_rows_length rs w hr]
  unfold WidthRegister1341.loadTime
  calc
    _=(rs.length+1)*(2*w+3)+1:=by rw [Nat.add_mul,Nat.one_mul];omega
    _≤(rs.length+1)*(5*w)+1:=Nat.add_le_add_right (Nat.mul_le_mul_left _ hm) _
    _=5*((rs.length+1)*w)+1:=by congr 1;ac_rfl
    _≤5*(w+1+rs.length*w):=by rw [Nat.add_mul,Nat.one_mul];omega

#print axioms linked_elapsed_linear

def control (pad:Bool) (rs:List Bits) (w T:Nat):Bool:=
  let F:=WidthRegister1341.widthHeader w++rs.flatten
  decide (iterate (step .search (some (linked pad)) F) (initial .search (some (linked pad)) T)
    (WidthRegister1341.loadTime w+rs.length*(2*w+3)+1)=
      shiftConfig 3 (RowPadNative1333.cfg T w 3 (F.length+1) 1 (RowPadNative1333.padRows pad rs)))

def oldControl (q dest bit:Nat):Bool:=
  let H:=CappedSourceResult1292.simpleSearch q dest bit
  let w:=rowWidth .search q
  let D:=bodyBits .search q H.rows
  let F:=WidthRegister1341.widthHeader w++D
  let pad:=RowPadNative1333.widenPad q
  let T:=w+1
  decide (iterate (step .search (some (linked pad)) F) (initial .search (some (linked pad)) T)
    (WidthRegister1341.loadTime w+H.rows.length*(2*w+3)+1)=
      shiftConfig 3 (RowPadNative1333.cfg T w 3 (F.length+1) 1 (FlaggedWire1325.widenBody q D)))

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

#print axioms linked_old_body

#print axioms linked_legal
#print axioms linked_prefix
#print axioms suffix_iteration
#print axioms linked_body
end ATG.PaperII.WidthBodyLink1341
