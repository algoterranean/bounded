import PaperIIFairProducer
/-! Native normalization of an arbitrary actual two-work-tape search
source with append-only output on a literal virtual input. The five
decision work tapes are: unused/old, real emitted bits, source work 0,
source work 1, unary elapsed timer. No source runtime evaluation occurs
during compilation. -/
set_option maxRecDepth 10000
namespace ATG.PaperII.NormalizedSearch
open PaperI.Native ATG.PaperII.Loader ATG.PaperII.FiniteList
abbrev Bits := PaperI.Native.Bits

def W (x : Bits) := x.length+2
def base (C : Code) (x : Bits) := 1+C.q*W x
def q (C : Code) (x : Bits) := base C x+5
def liveState (C : Code) (x : Bits) (s h : Nat) :=
  if s<C.q then 1+s*W x+h else base C x

def setup (_C : Code) (_x : Bits) : Row :=
  ⟨1,[0,0,0,0,2,1,1,1,1,1,2]⟩

def sourceRow (C : Code) (x : Bits) (s h off : Nat) : Row :=
  C.rows.getD (s*36+inputSymbol x h*9+off) (defaultRow C.q)

def outMove (r : Row) := if r.actions.getD 5 0=0 then 1 else 2

def translatedActions (r : Row) : List Nat :=
  [0,r.actions.getD 5 0,r.actions.getD 0 0,r.actions.getD 1 0,1,
   1,1,outMove r,r.actions.getD 3 1,r.actions.getD 4 1,2]

def translate (C : Code) (x : Bits) (h : Nat) (r : Row) : Row :=
  ⟨liveState C x r.dest (moveInput x.length h (r.actions.getD 2 1)),translatedActions r⟩

/-- Cleanup control. rOut,r0,r1,rTimer are real scanned trits.
c=base: enter timer rewind. c=base+1: move all heads left for each
timer one (preserve data); c=base+2: erase source work sweeping right;
c=base+3: turn; c=base+4: sweep left erasing counter, then erase marker. -/
def cleanRow (C : Code) (x : Bits) (s rOut r0 r1 rTimer : Nat) : Row :=
  let b:=base C x
  if s=b then ⟨b+1,[0,rOut,r0,r1,rTimer,1,1,1,1,1,0]⟩
  else if s=b+1 then
    if rTimer=1 then ⟨b+1,[0,rOut,r0,r1,1,1,1,0,0,0,0]⟩
    else ⟨b+2,[0,rOut,r0,r1,rTimer,1,1,1,1,1,1]⟩
  else if s=b+2 then
    if rTimer=0 then ⟨b+3,[0,rOut,0,0,0,1,1,1,1,1,1]⟩
    else ⟨b+2,[0,rOut,0,0,rTimer,1,1,1,2,2,2]⟩
  else if s=b+3 then ⟨b+4,[0,rOut,0,0,0,1,1,1,0,0,0]⟩
  else if rTimer=2 then ⟨q C x,[0,rOut,0,0,0,1,1,1,1,1,1]⟩
  else ⟨b+4,[0,rOut,0,0,0,1,1,1,0,0,0]⟩

def row (C : Code) (x : Bits) (p off : Nat) : Row :=
  if p=0 then setup C x
  else if p<base C x then
    translate C x ((p-1)%W x) (sourceRow C x ((p-1)/W x) ((p-1)%W x) ((off%27)/3))
  else cleanRow C x p (off%81/27) (off%27/9) (off%9/3) (off%3)

def code (C : Code) (x : Bits) : Code :=
  ⟨q C x,(List.range (q C x*972)).map (fun j=>row C x (j/972) (j%243))⟩

theorem W_pos (x : Bits) : 0<W x := by simp [W]

theorem live_bound (C : Code) (x : Bits) (s h : Nat) (hs:s<C.q) (hh:h<W x) :
    0<liveState C x s h ∧ liveState C x s h<base C x := by
  rw [liveState,if_pos hs]
  have hm:=Nat.mul_le_mul_right (W x) (show s+1≤C.q by omega)
  rw [Nat.add_mul,Nat.one_mul] at hm
  unfold base
  omega

theorem dest_bound (C : Code) (x : Bits) (s h : Nat) (hh:h<W x) :
    liveState C x s h≤base C x := by
  by_cases hs:s<C.q
  · have h:=live_bound C x s h hs hh; omega
  · simp [liveState,hs]

theorem live_decode (C : Code) (x : Bits) (s h : Nat) (hs:s<C.q) (hh:h<W x) :
    (liveState C x s h-1)/W x=s ∧ (liveState C x s h-1)%W x=h := by
  rw [liveState,if_pos hs,show 1+s*W x+h-1=s*W x+h by omega,Nat.mul_comm s (W x),
    Nat.mul_add_div (W_pos x),Nat.div_eq_of_lt hh,Nat.add_zero,Nat.mul_add_mod,Nat.mod_eq_of_lt hh]
  exact ⟨rfl,rfl⟩

theorem sourceRow_mem (C : Code) (x : Bits) (s h off : Nat)
    (hc:Legal .search C) (hs:s<C.q) (ho:off<9) :
    sourceRow C x s h off∈C.rows := by
  have hi:=inputSymbol_bound x h
  have hl:=hc.2.1
  rw [search_scans] at hl
  unfold sourceRow
  exact getD_mem (by omega : s*36+inputSymbol x h*9+off<C.rows.length)

theorem translate_legal (C : Code) (x : Bits) (h : Nat) (r : Row)
    (hr:rowOK .search C.q r=true) :
    rowOK .decision (q C x) (translate C x h r)=true := by
  obtain ⟨hd,hl,ha⟩ := (rowOK_iff _ _ _).mp hr
  have hi:moveInput x.length h (r.actions.getD 2 1)<W x := by
    have hh:=moveInput_bound x.length h (r.actions.getD 2 1)
    unfold W; omega
  have hD:=dest_bound C x r.dest _ hi
  refine (rowOK_iff _ _ _).mpr ⟨by change liveState C x r.dest _≤q C x+1; unfold q; omega,rfl,?_⟩
  intro a hm
  simp only [translate,translatedActions,List.mem_cons,List.not_mem_nil,or_false] at hm
  have h0 (j : Nat) : r.actions.getD j 0<3 := valid_getD ha j 0 (by decide)
  have h1 (j : Nat) : r.actions.getD j 1<3 := valid_getD ha j 1 (by decide)
  have hmove:outMove r<3:=by unfold outMove; split <;> decide
  rcases hm with h|h|h|h|h|h|h|h|h|h|h <;> subst a <;> first | exact h0 _ | exact h1 _ | exact hmove | decide

theorem clean_legal (C : Code) (x : Bits) (s a b c d : Nat)
    (ha:a<3) (hb:b<3) (hc:c<3) (hd:d<3) :
    rowOK .decision (q C x) (cleanRow C x s a b c d)=true := by
  unfold cleanRow
  dsimp only
  split
  · apply (rowOK_iff _ _ _).mpr; simp [q,fields]; omega
  · split
    · split <;> apply (rowOK_iff _ _ _).mpr <;> simp [q,fields] <;> omega
    · split
      · split <;> apply (rowOK_iff _ _ _).mpr <;> simp [q,fields] <;> omega
      · split
        · apply (rowOK_iff _ _ _).mpr; simp [q,fields]; omega
        · split <;> apply (rowOK_iff _ _ _).mpr <;> simp [q,fields] <;> omega

theorem row_legal (C : Code) (x : Bits) (p off : Nat) (hc:Legal .search C)
    (_hp:p<q C x) :
    rowOK .decision (q C x) (row C x p off)=true := by
  unfold row
  split
  · apply (rowOK_iff _ _ _).mpr; simp [setup,q,fields]
  · rename_i h0
    split
    · rename_i hb
      apply translate_legal
      apply hc.2.2
      apply sourceRow_mem _ _ _ _ _ hc
      · apply (Nat.div_lt_iff_lt_mul (W_pos x)).mpr
        unfold base at hb; omega
      · have := Nat.mod_lt off (by decide : 0<27); omega
    · apply clean_legal <;>
        first | exact Nat.mod_lt _ (by decide) | (have := Nat.mod_lt off (by decide : 0<81); omega) |
        (have := Nat.mod_lt off (by decide : 0<27); omega) | (have := Nat.mod_lt off (by decide : 0<9); omega)

theorem code_legal (C : Code) (x : Bits) (hc:Legal .search C) :
    Legal .decision (code C x) := by
  refine ⟨by simp [code,q],by simp [code,decision_scans],?_⟩
  intro r hr
  obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hr
  exact row_legal C x _ _ hc ((Nat.div_lt_iff_lt_mul (by decide : 0<972)).mpr (List.mem_range.mp hj))

def timer (T t : Nat) : List Nat :=
  [2]++List.replicate t 1++List.replicate (T-t) 0
def embed (C : Code) (x : Bits) (T t : Nat) (c : Config) : Config :=
  ⟨liveState C x c.state c.inputHead,0,
    [0,c.output.length,c.workHeads.getD 0 0,c.workHeads.getD 1 0,t+1],
    [List.replicate (T+1) 0,ATG.PaperII.Comparator.tape c.output T,
      c.workCells.getD 0 [],c.workCells.getD 1 [],timer T t],[]⟩

theorem source_scans (c : Config) :
    scannedWork .search c=[
      (c.workCells.getD 0 []).getD (c.workHeads.getD 0 0) 0,
      (c.workCells.getD 1 []).getD (c.workHeads.getD 1 0) 0] := by
  simp [scannedWork,tapes,List.range_succ]

theorem embed_scans (C : Code) (x : Bits) (T t : Nat) (c : Config) :
    scannedWork .decision (embed C x T t c)=
      [0,(ATG.PaperII.Comparator.tape c.output T).getD c.output.length 0,
      (c.workCells.getD 0 []).getD (c.workHeads.getD 0 0) 0,
      (c.workCells.getD 1 []).getD (c.workHeads.getD 1 0) 0,
      (timer T t).getD (t+1) 0] := by
  simp [scannedWork,tapes,List.range_succ,embed]

theorem timer_zero (T t : Nat) : (timer T t).getD (t+1) 0=0 := by
  unfold timer
  simp [List.getD_eq_getElem?_getD,List.getElem?_append_right]
  cases T-t <;> rfl

theorem timer_next (T t : Nat) (ht:t<T) :
    (timer T t).set (t+1) 1=timer T (t+1) := by
  unfold timer
  rw [List.set_append_right _ _ (by simp),List.length_append,List.length_singleton,
    List.length_replicate,show t+1-(1+t)=0 by omega]
  have he:T-t=(T-(t+1))+1:=by omega
  rw [he,List.replicate_succ,List.set_cons_zero,List.replicate_succ']
  simp [List.append_assoc]

theorem output_zero (a : Bits) (T : Nat) (h:a.length≤T) :
    (ATG.PaperII.Comparator.tape a T).getD a.length 0=0 := by
  rw [ATG.PaperII.Comparator.tape_getD _ _ _ h]
  simp [ATG.PaperII.Comparator.symbol]

theorem output_append (a : Bits) (T : Nat) (v : Nat) (ha:a.length<T) (hv:v<3) :
    (ATG.PaperII.Comparator.tape a T).set a.length v=
      ATG.PaperII.Comparator.tape (a++appendAction .search v) T := by
  cases v with
  | zero =>
    simp [appendAction]
    simpa [ATG.PaperII.Comparator.symbol] using (ATG.PaperII.Comparator.tape_preserve a T a.length (by omega) (by omega))
  | succ v =>
    have hv':v=0∨v=1:=by omega
    rcases hv' with rfl|rfl
    all_goals
      unfold ATG.PaperII.Comparator.tape appendAction
      simp only [show (0+1:Nat)≠0 by decide,show (1+1:Nat)≠0 by decide,
        if_false,List.map_append,List.length_append]
      rw [List.set_append_right _ _ (by simp),List.length_map,Nat.sub_self]
      have he:T+1-a.length=(T+1-(a.length+1))+1:=by omega
      rw [he,List.replicate_succ,List.set_cons_zero]
      simp [trit,bitNat,List.append_assoc]

theorem source_actual (C : Code) (x : Bits) (c : Config) :
    actualRule .search C x c=sourceRow C x c.state c.inputHead
      (3*((c.workCells.getD 0 []).getD (c.workHeads.getD 0 0) 0)+
        (c.workCells.getD 1 []).getD (c.workHeads.getD 1 0) 0) := by
  unfold actualRule sourceRow rowIndex
  rw [source_scans]
  simp [scanCode,search_scans]
  congr 2
  omega

theorem actual_row (C : Code) (x F : Bits) (c : Config)
    (hs:c.state<q C x) (hw:∀ a∈scannedWork .decision c,a<3) :
    actualRule .decision (code C x) F c=
      row C x c.state (rowIndex .decision c.state (inputSymbol F c.inputHead) (scannedWork .decision c)%243) := by
  have hidx:=rowIndex_bound .decision (q C x) c.state (inputSymbol F c.inputHead)
    (scannedWork .decision c) hs (inputSymbol_bound _ _) (by simp [scannedWork]) hw
  let j:=rowIndex .decision c.state (inputSymbol F c.inputHead) (scannedWork .decision c)
  have hj:j<q C x*972:=by simpa [j,decision_scans] using hidx
  have hb:scanCode (inputSymbol F c.inputHead) (scannedWork .decision c)<972 := by
    have hh:=scanCode_bound (inputSymbol F c.inputHead) (scannedWork .decision c) hw
    have hl:(scannedWork .decision c).length=5:=by simp [scannedWork,tapes]
    rw [hl] at hh
    have hu:=inputSymbol_bound F c.inputHead
    omega
  have hd:j/972=c.state:=by dsimp [j,rowIndex]; rw [decision_scans]; omega
  unfold actualRule code
  change ((List.range (q C x*972)).map (fun j=>row C x (j/972) (j%243))).getD j _=_
  simp [List.getD_eq_getElem?_getD,List.getElem?_range hj,hd,j]

theorem actual_translate (C : Code) (x F : Bits) (T t : Nat) (c : Config)
    (hs:c.state<C.q) (hi:PaperI.Native.Inv .search (some C) x T t c) (ht:t<T) :
    actualRule .decision (code C x) F (embed C x T t c)=
      translate C x c.inputHead (actualRule .search C x c) := by
  have hh:c.inputHead<W x:=by have h:=hi.2.1; unfold W; omega
  have hS:=live_bound C x c.state c.inputHead hs hh
  have hD:=live_decode C x c.state c.inputHead hs hh
  have hlen:c.output.length≤t:=hi.2.2.2.2.2.2
  let v0 := (c.workCells.getD 0 []).getD (c.workHeads.getD 0 0) 0
  let v1 := (c.workCells.getD 1 []).getD (c.workHeads.getD 1 0) 0
  have hv:=inv_scanned hi
  rw [source_scans] at hv
  have hv0:v0<3:=hv _ (by simp [v0])
  have hv1:v1<3:=hv _ (by simp [v1])
  have hsc:scannedWork .decision (embed C x T t c)=[0,0,v0,v1,0] := by
    rw [embed_scans,output_zero c.output T (by omega),timer_zero]
  have hidx:rowIndex .decision (embed C x T t c).state
      (inputSymbol F (embed C x T t c).inputHead) (scannedWork .decision (embed C x T t c))=
      liveState C x c.state c.inputHead*972+v0*9+v1*3 := by
    rw [hsc]
    simp [embed,rowIndex,inputSymbol,scanCode,decision_scans]
    omega
  have hoff:(liveState C x c.state c.inputHead*972+v0*9+v1*3)%243=v0*9+v1*3:=by omega
  have hdiv:((v0*9+v1*3)%27)/3=v0*3+v1:=by omega
  rw [actual_row C x F _ (by change liveState C x c.state c.inputHead<q C x; unfold q; omega)
    (by rw [hsc]; intro a ha; simp only [List.mem_cons,List.not_mem_nil,or_false] at ha; rcases ha with rfl|rfl|rfl|rfl|rfl <;> omega),hidx,hoff]
  change row C x (liveState C x c.state c.inputHead) (v0*9+v1*3)=_
  rw [row,if_neg (by omega),if_pos hS.2,hD.1,hD.2,hdiv,source_actual]
  simp [v0,v1,Nat.mul_comm]

theorem out_len (r : Row) (n : Nat) :
    moveHead n (outMove r)=n+(appendAction .search (r.actions.getD 5 0)).length := by
  unfold outMove appendAction
  by_cases h:r.actions.getD 5 0=0 <;> simp only [h,if_true,if_false,List.length_nil,List.length_singleton,moveHead] <;> omega

theorem apply_translate (C : Code) (x F : Bits) (T t : Nat) (c : Config) (r : Row)
    (hi:PaperI.Native.Inv .search (some C) x T t c) (ht:t<T)
    (hv:r.actions.getD 5 0<3) :
    applyRow .decision F (embed C x T t c) (translate C x c.inputHead r)=
      embed C x T (t+1) (applyRow .search x c r) := by
  have hlen:c.output.length≤t:=hi.2.2.2.2.2.2
  have hout:=output_append c.output T (r.actions.getD 5 0) (by omega) hv
  have htimer:=timer_next T t ht
  simp [applyRow,embed,translate,translatedActions,tapes,List.range_succ,
    moveInput,moveHead,appendAction,outMove]
  exact ⟨out_len r c.output.length,hout,htimer⟩


theorem step_sim (C : Code) (x F : Bits) (T t : Nat) (c : Config)
    (hc:Legal .search C) (hs:c.state<C.q)
    (hi:PaperI.Native.Inv .search (some C) x T t c) (ht:t<T) :
    step .decision (some (code C x)) F (embed C x T t c)=
      embed C x T (t+1) (step .search (some C) x c) := by
  have hh:c.inputHead<W x:=by have h:=hi.2.1; unfold W; omega
  have hS:=live_bound C x c.state c.inputHead hs hh
  have hL:(embed C x T t c).state<(code C x).q:=by
    change liveState C x c.state c.inputHead<q C x; unfold q; omega
  have hr:=actualRule_legal (F:=x) (serialize_exact _ _ hc) hs (inv_scanned hi)
  have hv:=valid_getD hr.2.2 5 0 (by decide)
  simp only [step,hs,hL,if_pos,actual_translate C x F T t c hs hi ht,apply_translate C x F T t c _ hi ht hv]

theorem initial_cfg (k : Kind) (C : Code) (T : Nat) (hc:Legal k C) :
    initial k (some C) T=⟨0,0,List.replicate (tapes k) 0,
      List.replicate (tapes k) (List.replicate (T+1) 0),[]⟩ := by
  have hn:C.rows.isEmpty=false := by
    apply List.isEmpty_eq_false_iff.mpr
    intro h
    have hl:=hc.2.1
    rw [h] at hl
    cases k <;> simp [search_scans,decision_scans] at hl <;> have := hc.1 <;> omega
  simp [initial,hn]

theorem setup_step (C : Code) (x F : Bits) (T : Nat) (hc:Legal .search C) :
    step .decision (some (code C x)) F (initial .decision (some (code C x)) T)=
      embed C x T 0 (initial .search (some C) T) := by
  have hi:initial .decision (some (code C x)) T=ATG.PaperII.LiteralVerifier.cfg T 0 0 := by
    rw [initial_cfg _ _ _ (code_legal C x hc)]
    rfl
  rw [hi,initial_cfg _ _ _ hc]
  have hs:0<q C x:=by simp [q]
  have hw:∀ a∈scannedWork .decision (ATG.PaperII.LiteralVerifier.cfg T 0 0),a<3 := by
    rw [ATG.PaperII.LiteralVerifier.scanned_blank]
    simp
  change (if 0<q C x then applyRow .decision F _ (actualRule .decision (code C x) F _) else ATG.PaperII.LiteralVerifier.cfg T 0 0)=_
  rw [if_pos hs,actual_row C x F _ hs hw]
  change applyRow .decision F _ (row C x 0 _)=_
  rw [row,if_pos rfl]
  simp [applyRow,ATG.PaperII.LiteralVerifier.cfg,setup,embed,liveState,hc.1,tapes,
    List.range_succ,List.replicate_succ,ATG.PaperII.Comparator.tape,timer,moveHead,moveInput,appendAction]

/-- Exact native simulation prefix, up to and including the source's
first terminal, but strictly before the normalization cleanup terminal. -/
def sourceRun (C : Code) (x : Bits) (c : Config) (t : Nat) (z : Config) : Prop :=
  (makeChain (step .search (some C) x) c t).getD t c=z ∧
  ∀ j<t,((makeChain (step .search (some C) x) c t).getD j c).state<C.q

theorem source_tail (C : Code) (x : Bits) (c z : Config) (t : Nat)
    (h:sourceRun C x c (t+1) z) :
    sourceRun C x (step .search (some C) x c) t z := by
  constructor
  · change ((makeChain (step .search (some C) x) (step .search (some C) x c) t).getD t
      (step .search (some C) x c))=z
    have hh:=h.1
    change ((makeChain (step .search (some C) x) (step .search (some C) x c) t).getD t c)=z at hh
    rw [makeChain_getD_at _ _ _ _ _ (Nat.le_refl _)] at hh
    exact hh
  · intro j hj
    have hh:=h.2 (j+1) (by omega)
    change ((makeChain (step .search (some C) x) (step .search (some C) x c) t).getD j c).state<C.q at hh
    rw [makeChain_getD_at _ _ _ _ _ (by omega : j≤t)] at hh
    rw [makeChain_getD_at _ _ _ _ _ (by omega : j≤t)]
    exact hh

theorem sim_runs (C : Code) (x F : Bits) (T i t : Nat) (c z : Config)
    (hc:Legal .search C) (hi:PaperI.Native.Inv .search (some C) x T i c)
    (ht:i+t≤T) (hr:sourceRun C x c t z) :
    Runs (code C x) F (embed C x T i c) t (embed C x T (i+t) z) := by
  induction t generalizing i c with
  | zero =>
    have h:c=z:=hr.1
    subst z
    simp [Runs,endAt,tr,makeChain]
  | succ t ih =>
    have hs:c.state<C.q:=hr.2 0 (by omega)
    have hh:c.inputHead<W x:=by have h:=hi.2.1; unfold W; omega
    have hS:=live_bound C x c.state c.inputHead hs hh
    apply ATG.PaperII.LiteralVerifier.prepend _ _ _ (embed C x T (i+1) (step .search (some C) x c)) _ t
    · change liveState C x c.state c.inputHead<q C x; unfold q; omega
    · exact step_sim C x F T i c hc hs hi (by omega)
    · have hn:=ih (i+1) (step .search (some C) x c) (inv_step (serialize_exact _ _ hc) hi)
        (by omega) (source_tail C x c z t hr)
      simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hn

theorem origin_sim (C : Code) (x F : Bits) (T t : Nat) (z : Config)
    (hc:Legal .search C) (ht:t≤T)
    (hr:sourceRun C x (initial .search (some C) T) t z) :
    Runs (code C x) F (initial .decision (some (code C x)) T) (t+1) (embed C x T t z) := by
  apply ATG.PaperII.LiteralVerifier.prepend _ _ _ (embed C x T 0 (initial .search (some C) T)) _ t
  · rw [initial_cfg _ _ _ (code_legal C x hc)]
    change 0<q C x
    simp [q]
  · exact setup_step C x F T hc
  · simpa using sim_runs C x F T 0 t _ z hc (initial_inv _ _ _ _) (by omega) hr

theorem code_word_size (C : Code) (x : Bits) (hc:Legal .search C) :
    (markedCode .decision (code C x)).length≤q C x+2+972*q C x*(q C x+24) :=
  ATG.PaperII.FairProducer.legal_word_bound _ (code_legal C x hc)

#print axioms initial_cfg
#print axioms setup_step
#print axioms source_tail
#print axioms sim_runs
#print axioms origin_sim
#print axioms code_word_size

#print axioms source_actual
#print axioms actual_row
#print axioms actual_translate
#print axioms out_len
#print axioms apply_translate
#print axioms step_sim

#print axioms W_pos
#print axioms live_bound
#print axioms dest_bound
#print axioms live_decode
#print axioms sourceRow_mem
#print axioms translate_legal
#print axioms clean_legal
#print axioms row_legal
#print axioms code_legal
#print axioms source_scans
#print axioms embed_scans
#print axioms timer_zero
#print axioms timer_next
#print axioms output_zero
#print axioms output_append

end ATG.PaperII.NormalizedSearch
