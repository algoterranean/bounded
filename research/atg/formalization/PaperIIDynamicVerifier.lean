import PaperIINormalizedFair
/-! A constant-size native positive verifier on an actual generated
assignment on work tape one. The unary name index is the physical
paired head on tapes one and two; only the last scanned trit is stored
in finite control. -/
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000
namespace ATG.PaperII.DynamicVerifier
open PaperI.Native ATG.PaperII.Loader ATG.PaperII.LiteralVerifier
abbrev Bits := PaperI.Native.Bits

def dummy : Bits := [false,false]
def last (a : Bits) (n : Nat) := if n=0 then 0 else ATG.PaperII.Comparator.symbol a (n-1)
def ctrl (a : Bits) (b : B) : B := {b with s:={b.s with n:=last a b.s.n}}

theorem ctrl_bound (a : Bits) (b : B) (hb:bb a b) :
    bb dummy (ctrl a b) := by
  have hh:=ATG.PaperII.Comparator.symbol_lt a (b.s.n-1)
  obtain ⟨⟨hn,hm⟩,hp⟩:=hb
  unfold ctrl bb bounded
  simp [dummy,last]
  split <;> omega

/-- Motion flag 0: preserve paired head; 1: advance both one position;
2: reset the head to origin through an actual rewind state. -/
structure Cmd where
  next : B
  motion : Nat
  deriving DecidableEq, Repr

def tokenCmd (s : S) (v cur : Nat) : Cmd :=
  if s.mode=0 ∧ v=0 then ⟨⟨⟨0,1,false,s.wide⟩,0⟩,2⟩
  else if s.mode=1 ∧ v=1 ∧ s.hit then ⟨⟨⟨0,0,false,s.wide⟩,0⟩,2⟩
  else if s.mode=1 ∧ (v=2 ∨ v=3) then ⟨⟨⟨0,v,s.hit,s.wide⟩,0⟩,2⟩
  else if (s.mode=2 ∨ s.mode=3) ∧ v=4 ∧ cur≠0 then
    ⟨⟨⟨cur,s.mode,s.hit,s.wide⟩,0⟩,1⟩
  else if (s.mode=2 ∨ s.mode=3) ∧ v=5 ∧ s.n≠0 then
    ⟨⟨⟨0,1,s.hit || ((s.n==2) == (s.mode=2)),s.wide || (cur==0)⟩,0⟩,2⟩
  else ⟨⟨bad,0⟩,2⟩

def command (b : B) (x : Bool) (cur : Nat) : Cmd :=
  if b.phase=0 then ⟨⟨b.s,1+bitNat x⟩,0⟩
  else if b.phase<3 then ⟨⟨b.s,3+2*(b.phase-1)+bitNat x⟩,0⟩
  else tokenCmd b.s (2*(b.phase-3)+bitNat x) cur

theorem last_nonzero (a : Bits) (n : Nat) (hn:n≤a.length) :
    last a n≠0 ↔ 0<n := by
  by_cases h:n=0
  · simp [last,h]
  · have hs:=ATG.PaperII.KeyMove.symbol_some a (n-1) (by omega)
    simp [last,h,hs]; omega

theorem symbol_nonzero (a : Bits) (n : Nat) (hn:n≤a.length) :
    ATG.PaperII.Comparator.symbol a n≠0 ↔ n<a.length := by
  by_cases h:n<a.length
  · exact ⟨fun _=>h,fun _=>ATG.PaperII.KeyMove.symbol_some a n h⟩
  · simp [ATG.PaperII.KeyMove.symbol_none a n (by omega),h]

theorem symbol_zero_eq (a : Bits) (n : Nat) (hn:n≤a.length) :
    (ATG.PaperII.Comparator.symbol a n==0)=(n==a.length) := by
  apply Bool.eq_iff_iff.mpr
  simp
  have h:=symbol_nonzero a n hn
  omega

theorem last_bit (a : Bits) (n : Nat) (hn:0<n) (ha:n≤a.length) :
    (last a n==2)=a.getD (n-1) false := by
  have hi:n-1<a.length:=by omega
  rw [last,if_neg (by omega)]
  simp [ATG.PaperII.Comparator.symbol,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]
  cases a[n-1] <;> rfl

def motionOK (old new : Nat) (motion : Nat) : Prop :=
  (motion=0 ∧ new=old) ∨ (motion=1 ∧ new=old+1) ∨ (motion=2 ∧ new=0)

/-- Token-level physical-index/control relation for every (bounded)
semantic state, including malformed-input rejection. -/
theorem token_sim (a : Bits) (s : S) (v : Nat) (hs:bounded a s) :
    let cmd:=tokenCmd {s with n:=last a s.n} v (ATG.PaperII.Comparator.symbol a s.n)
    cmd.next=ctrl a ⟨tok a s v,0⟩ ∧ motionOK s.n (tok a s v).n cmd.motion := by
  intro cmd
  have hn:=hs.1
  have hlast:=last_nonzero a s.n hn
  have hcur:=symbol_nonzero a s.n hn
  have hwide:=symbol_zero_eq a s.n hn
  unfold cmd tokenCmd tok ctrl motionOK
  by_cases h1:s.mode=0 ∧ v=0
  · simp [h1,last]
  · rw [if_neg h1,if_neg h1]
    by_cases h2:s.mode=1 ∧ v=1 ∧ s.hit=true
    · simp [h2,last]
    · rw [if_neg h2,if_neg h2]
      by_cases h3:s.mode=1 ∧ (v=2∨v=3)
      · simp [h3,last]
      · rw [if_neg h3,if_neg h3]
        by_cases h4:(s.mode=2∨s.mode=3)∧v=4∧s.n<a.length
        · have h4':(s.mode=2∨s.mode=3)∧v=4∧ATG.PaperII.Comparator.symbol a s.n≠0 :=
            ⟨h4.1,h4.2.1,hcur.mpr h4.2.2⟩
          simp [h4,h4',last]
        · have h4':¬((s.mode=2∨s.mode=3)∧v=4∧ATG.PaperII.Comparator.symbol a s.n≠0):=
            fun h=>h4 ⟨h.1,h.2.1,hcur.mp h.2.2⟩
          rw [if_neg h4',if_neg h4]
          by_cases h5:(s.mode=2∨s.mode=3)∧v=5∧0<s.n∧s.n≤a.length
          · have h5':(s.mode=2∨s.mode=3)∧v=5∧last a s.n≠0:=
              ⟨h5.1,h5.2.1,hlast.mpr h5.2.2.1⟩
            rw [if_pos h5',if_pos h5,last_bit a s.n h5.2.2.1 hn,hwide]
            simp [last]
          · have h5':¬((s.mode=2∨s.mode=3)∧v=5∧last a s.n≠0):=
              fun h=>h5 ⟨h.1,h.2.1,hlast.mp h.2.2,hn⟩
            rw [if_neg h5',if_neg h5]
            simp [last,bad]

theorem command_sim (a : Bits) (b : B) (x : Bool) (hb:bb a b) :
    let cmd:=command (ctrl a b) x (ATG.PaperII.Comparator.symbol a b.s.n)
    cmd.next=ctrl a (readBit a b x) ∧ motionOK b.s.n (readBit a b x).s.n cmd.motion := by
  intro cmd
  unfold cmd command readBit ctrl motionOK
  by_cases h:b.phase=0
  · simp [h]
  · rw [if_neg h,if_neg h]
    by_cases h':b.phase<3
    · simp [h']
    · rw [if_neg h',if_neg h']
      exact token_sim a b.s (2*(b.phase-3)+bitNat x) hb.1

theorem cmd_bound (a : Bits) (b : B) (x : Bool) (hb:bb a b) :
    bb dummy (command (ctrl a b) x (ATG.PaperII.Comparator.symbol a b.s.n)).next := by
  rw [(command_sim a b x hb).1]
  exact ctrl_bound a _ (read_bound a b x hb)

theorem token_bound (s : S) (v cur : Nat) (_hs:bounded dummy s) (hc:cur<3) :
    bb dummy (tokenCmd s v cur).next := by
  unfold tokenCmd
  split
  · simp [bb,bounded,dummy]
  · split
    · simp [bb,bounded,dummy]
    · split
      · simp [bb,bounded,dummy]; omega
      · split
        · simp [bb,bounded,dummy]; omega
        · split <;> simp [bb,bounded,dummy,bad]

theorem command_bound (b : B) (x : Bool) (cur : Nat) (hb:bb dummy b) (hc:cur<3) :
    bb dummy (command b x cur).next := by
  have hp:=hb.2
  unfold command
  split
  · exact ⟨hb.1,by cases x <;> simp [bitNat]⟩
  · split
    · exact ⟨hb.1,by cases x <;> simp [bitNat] <;> omega⟩
    · exact token_bound _ _ _ hb.1 hc

def M := N dummy
def Q := 2*M+5
def scanState (b : B) := 1+index b
def rewindState (b : B) := M+scanState b
def finRewind (b : Bool) := if b then 2*M+1 else 2*M+2
def inputRewind (b : Bool) := if b then 2*M+3 else 2*M+4
def terminal (b : Bool) := if b then Q else Q+1

def initialCtrl (cur : Nat) : B := ⟨⟨0,0,false,cur==0⟩,0⟩
def acceptControl (b : B) : Bool := (b.phase==0) && accepted b.s

def actions (cur mk mi mp : Nat) : List Nat := [0,cur,mk,0,0,mi,1,mp,mp,1,1]
def row (s inp cur mk : Nat) : Row :=
  if s=0 then ⟨scanState (initialCtrl cur),actions cur 2 2 1⟩
  else if s≤M then
    if inp=1∨inp=2 then
      let c:=command (decode (s-1)) (inp==2) cur
      ⟨if c.motion=2 then rewindState c.next else scanState c.next,
        actions cur mk 2 (if c.motion=1 then 2 else 1)⟩
    else ⟨finRewind (inp==3 && acceptControl (decode (s-1))),actions cur mk 1 1⟩
  else if s≤2*M then
    if mk=2 then ⟨s-M,actions cur mk 1 1⟩
    else ⟨s,actions cur mk 1 0⟩
  else if s=finRewind true∨s=finRewind false then
    if mk=2 then ⟨inputRewind (s==finRewind true),actions cur 0 1 1⟩
    else ⟨s,actions cur mk 1 0⟩
  else
    if inp=0 then ⟨terminal (s==inputRewind true),actions cur mk 1 1⟩
    else ⟨s,actions cur mk 0 1⟩

@[irreducible] def tableRows (q : Nat) : List Row := (List.range (q*972)).map (fun j=>
  row (j/972) ((j%972)/243) ((j%81)/27) ((j%27)/9))
@[irreducible] def code : Code := ⟨Q,tableRows Q⟩
theorem code_q : code.q=Q := by unfold code; rfl
theorem code_rows : code.rows=tableRows Q := by unfold code; rfl
theorem table_length (q : Nat) : (tableRows q).length=q*972 := by
  unfold tableRows; rw [List.length_map,List.length_range]
theorem table_mem (q : Nat) (r : Row) (h:r∈tableRows q) :
    ∃ j<q*972,r=row (j/972) ((j%972)/243) ((j%81)/27) ((j%27)/9) := by
  unfold tableRows at h
  obtain ⟨j,hj,rfl⟩:=List.mem_map.mp h
  exact ⟨j,List.mem_range.mp hj,rfl⟩
theorem table_get (q j : Nat) (d : Row) (hj:j<q*972) :
    (tableRows q).getD j d=row (j/972) ((j%972)/243) ((j%81)/27) ((j%27)/9) := by
  unfold tableRows
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range hj,Option.map_some,Option.getD_some]

theorem scan_bounds (b : B) (h:bb dummy b) : 0<scanState b ∧ scanState b≤M := by
  have hh:=index_bound dummy b h
  unfold scanState M
  omega

theorem initial_ctrl_bound (cur : Nat) : bb dummy (initialCtrl cur) := by
  simp [bb,bounded,initialCtrl,dummy]

theorem row_legal (s inp cur mk : Nat) (hs:s<Q) (hc:cur<3) (hm:mk<3) :
    rowOK .decision Q (row s inp cur mk)=true := by
  unfold row
  split
  · have h:=scan_bounds (initialCtrl cur) (initial_ctrl_bound cur)
    apply (rowOK_iff _ _ _).mpr
    simp [actions,fields,Q]; omega
  · rename_i hs0
    split
    · rename_i hM
      split
      · dsimp only
        have hb:=decode_bound dummy (s-1) (by unfold M at hM; omega)
        have hh:=scan_bounds _ (command_bound _ (inp==2) cur hb hc)
        apply (rowOK_iff _ _ _).mpr
        split <;> split <;> simp [actions,fields,rewindState,Q] <;> omega
      · apply (rowOK_iff _ _ _).mpr
        simp only [actions,fields,List.length_cons,List.length_nil,List.mem_cons,List.not_mem_nil,or_false]
        refine ⟨?_,by decide,?_⟩
        · cases (inp==3 && acceptControl (decode (s-1))) <;> simp [finRewind,Q]
        · intro a ha; omega
    · split
      · split <;> apply (rowOK_iff _ _ _).mpr <;> simp [actions,fields,Q] <;> omega
      · split
        · split
          · apply (rowOK_iff _ _ _).mpr; simp [actions,fields,inputRewind,Q]; split <;> omega
          · apply (rowOK_iff _ _ _).mpr; simp [actions,fields,Q] at *; omega
        · split
          · apply (rowOK_iff _ _ _).mpr; simp [actions,fields,terminal,Q]; split <;> omega
          · apply (rowOK_iff _ _ _).mpr; simp [actions,fields,Q] at *; omega

theorem code_legal : Legal .decision code := by
  refine ⟨by rw [code_q]; decide,?_,?_⟩
  · rw [code_rows,code_q,table_length,decision_scans]
  · intro r hr
    rw [code_rows] at hr
    obtain ⟨j,hj,rfl⟩:=table_mem Q r hr
    rw [code_q]
    exact row_legal _ _ _ _ ((Nat.div_lt_iff_lt_mul (by decide : 0<972)).mpr hj)
      (by have := Nat.mod_lt j (by decide : 0<81); omega)
      (by have := Nat.mod_lt j (by decide : 0<27); omega)

def marker (j : Nat) := if j=0 then 2 else 0
def cfg (a : Bits) (T s ih n : Nat) (marked : Bool) : Config :=
  ⟨s,ih,[0,n,n,0,0],
    [List.replicate (T+1) 0,ATG.PaperII.KeyMove.tab T (ATG.PaperII.Comparator.symbol a),
      ATG.PaperII.KeyMove.tab T (if marked then marker else fun _=>0),
      List.replicate (T+1) 0,List.replicate (T+1) 0],[]⟩

def semanticCfg (a : Bits) (T ih : Nat) (b : B) : Config :=
  cfg a T (scanState (ctrl a b)) ih b.s.n true

theorem scan_cfg (a : Bits) (T s ih n : Nat) (m : Bool) (h:n≤T) :
    scannedWork .decision (cfg a T s ih n m)=
      [0,ATG.PaperII.Comparator.symbol a n,(if m then marker n else 0),0,0] := by
  have ha:=ATG.PaperII.KeyMove.tab_get T (ATG.PaperII.Comparator.symbol a) n h
  have hm:=ATG.PaperII.KeyMove.tab_get T (if m then marker else fun _=>0) n h
  simp only [List.getD_eq_getElem?_getD] at ha hm
  cases m <;> simp [cfg,scannedWork,tapes,List.range_succ,List.replicate_succ,ha] <;> simpa using hm

theorem actual_row (a F : Bits) (T s ih n : Nat) (m : Bool) (hn:n≤T) (hs:s<Q) :
    actualRule .decision code F (cfg a T s ih n m)=
      row s (inputSymbol F ih) (ATG.PaperII.Comparator.symbol a n) (if m then marker n else 0) := by
  let v:=ATG.PaperII.Comparator.symbol a n
  let u:=if m then marker n else 0
  have hv:v<3:=ATG.PaperII.Comparator.symbol_lt a n
  have hu:u<3:=by dsimp [u]; cases m <;> simp [marker] <;> split <;> decide
  have hi:=inputSymbol_bound F ih
  have hidx:rowIndex .decision (cfg a T s ih n m).state
      (inputSymbol F (cfg a T s ih n m).inputHead) (scannedWork .decision (cfg a T s ih n m))=
      s*972+inputSymbol F ih*243+v*27+u*9 := by
    rw [scan_cfg a T s ih n m hn]
    simp [cfg,rowIndex,scanCode,decision_scans,v,u]
    omega
  let j:=s*972+inputSymbol F ih*243+v*27+u*9
  have hj:j<Q*972:=by dsimp [j]; omega
  have hq:j/972=s:=by dsimp [j]; omega
  have hin:j%972/243=inputSymbol F ih:=by dsimp [j]; omega
  have hcur:j%81/27=v:=by dsimp [j]; omega
  have hmk:j%27/9=u:=by dsimp [j]; omega
  unfold actualRule
  rw [code_rows,code_q,hidx]
  rw [table_get Q j _ hj,hq,hin,hcur,hmk]

theorem apply_preserve (a F : Bits) (T s ih n d mi mp : Nat) (m : Bool) (hn:n≤T) :
    applyRow .decision F (cfg a T s ih n m)
      ⟨d,actions (ATG.PaperII.Comparator.symbol a n) (if m then marker n else 0) mi mp⟩ =
      cfg a T d (moveInput F.length ih mi) (moveHead n mp) m := by
  have ha:=ATG.PaperII.KeyMove.tab_same T (ATG.PaperII.Comparator.symbol a) n hn
  have hm:=ATG.PaperII.KeyMove.tab_same T (if m then marker else fun _=>0) n hn
  cases m <;> simp [applyRow,cfg,actions,tapes,List.range_succ,List.replicate_succ,moveHead,
    appendAction,ha,marker] <;> simpa [marker] using hm

theorem apply_marked (a F : Bits) (T s ih n d mi mp : Nat) (hn:n≤T) :
    applyRow .decision F (cfg a T s ih n true)
      ⟨d,actions (ATG.PaperII.Comparator.symbol a n) (marker n) mi mp⟩ =
      cfg a T d (moveInput F.length ih mi) (moveHead n mp) true :=
  apply_preserve a F T s ih n d mi mp true hn

theorem step_row (a F : Bits) (T s ih n : Nat) (m : Bool) (hn:n≤T) (hs:s<Q) :
    step .decision (some code) F (cfg a T s ih n m)=
      applyRow .decision F (cfg a T s ih n m)
        (row s (inputSymbol F ih) (ATG.PaperII.Comparator.symbol a n) (if m then marker n else 0)) := by
  have hL:s<code.q:=by rw [code_q]; exact hs
  change (if s<code.q then applyRow .decision F _ (actualRule .decision code F _) else cfg a T s ih n m)=_
  rw [if_pos hL,actual_row a F T s ih n m hn hs]

theorem row_scan (b : B) (x : Bool) (cur mk : Nat) (hb:bb dummy b) :
    let c:=command b x cur
    row (scanState b) (trit x) cur mk=
      ⟨if c.motion=2 then rewindState c.next else scanState c.next,
        actions cur mk 2 (if c.motion=1 then 2 else 1)⟩ := by
  have hs:=scan_bounds b hb
  unfold row
  rw [if_neg (by omega),if_pos hs.2]
  have hdec:decode (scanState b-1)=b:=by
    rw [show scanState b-1=index b by unfold scanState; omega,decode_index dummy b hb]
  rw [hdec]
  cases x <;> rfl

theorem scan_bit_step (a F : Bits) (T i : Nat) (b : B) (x : Bool)
    (hb:bb a b) (ha:a.length≤T) (hi:i<F.length) (hx:F[i]?=some x) :
    let c:=command (ctrl a b) x (ATG.PaperII.Comparator.symbol a b.s.n)
    step .decision (some code) F (semanticCfg a T (i+1) b)=
      cfg a T (if c.motion=2 then rewindState c.next else scanState c.next) (i+2)
        (if c.motion=1 then b.s.n+1 else b.s.n) true := by
  intro c
  have hn:b.s.n≤T:=Nat.le_trans hb.1.1 ha
  have hs:=scan_bounds _ (ctrl_bound a b hb)
  unfold semanticCfg
  rw [step_row a F T _ _ _ true hn (by unfold Q; omega),
    ATG.PaperII.Comparator.input_at F i (by omega),hx]
  change applyRow .decision F (cfg a T (scanState (ctrl a b)) (i+1) b.s.n true)
    (row (scanState (ctrl a b)) (trit x) (ATG.PaperII.Comparator.symbol a b.s.n) (marker b.s.n))=_
  rw [row_scan _ x _ _ (ctrl_bound a b hb),apply_marked a F T _ _ _ _ _ _ hn]
  change cfg a T (if c.motion=2 then rewindState c.next else scanState c.next) (moveInput F.length (i+1) 2) (moveHead b.s.n (if c.motion=1 then 2 else 1)) true=_
  by_cases h:c.motion=1 <;> simp [h,moveInput,moveHead,Nat.min_eq_right (by omega : i+2≤F.length+1)]

theorem row_rewind (b : B) (n inp cur : Nat) (hb:bb dummy b) :
    row (rewindState b) inp cur (marker n)=
      if n=0 then ⟨scanState b,actions cur (marker n) 1 1⟩
      else ⟨rewindState b,actions cur (marker n) 1 0⟩ := by
  have hs:=scan_bounds b hb
  unfold row rewindState
  rw [if_neg (by omega),if_neg (by omega),if_pos (by omega)]
  by_cases h:n=0 <;> simp [marker,h]

theorem rewind_step (a F : Bits) (T ih n : Nat) (b : B) (hb:bb dummy b)
    (hn:n≤T) (hi:ih≤F.length+1) :
    step .decision (some code) F (cfg a T (rewindState b) ih n true)=
      cfg a T (if n=0 then scanState b else rewindState b) ih (n-1) true := by
  have hs:=scan_bounds b hb
  have hr:rewindState b<Q:=by unfold rewindState Q; omega
  rw [step_row a F T _ _ _ true hn hr]
  change applyRow .decision F _ (row (rewindState b) (inputSymbol F ih) (ATG.PaperII.Comparator.symbol a n) (marker n))=_
  rw [row_rewind b n _ _ hb]
  by_cases h:n=0
  · subst n
    rw [if_pos rfl,apply_marked _ _ _ _ _ _ _ _ _ (by omega),if_pos rfl]
    simp [moveInput,moveHead,Nat.min_eq_right hi]
  · rw [if_neg h,apply_marked _ _ _ _ _ _ _ _ _ hn,if_neg h]
    simp [moveInput,moveHead,Nat.min_eq_right hi]

/-- Genuine reset of the paired runtime assignment heads.
A continuation starts from the same physical input coordinate. -/
theorem rewind_then (a F : Bits) (T ih n : Nat) (b : B) (u : Nat) (z : Config)
    (hb:bb dummy b) (hn:n≤T) (hi:ih≤F.length+1)
    (hr:ATG.PaperII.FiniteList.Runs code F (cfg a T (scanState b) ih 0 true) u z) :
    ATG.PaperII.FiniteList.Runs code F (cfg a T (rewindState b) ih n true) (n+1+u) z := by
  have hs:=scan_bounds b hb
  have hl:rewindState b<code.q:=by rw [code_q]; unfold rewindState Q; omega
  induction n with
  | zero =>
    rw [show 0+1+u=u+1 by omega]
    apply ATG.PaperII.LiteralVerifier.prepend _ _ _ (cfg a T (scanState b) ih 0 true) _ _
    · exact hl
    · simpa using rewind_step a F T ih 0 b hb hn hi
    · exact hr
  | succ n hind =>
    rw [show n+1+1+u=(n+1+u)+1 by omega]
    apply ATG.PaperII.LiteralVerifier.prepend _ _ _ (cfg a T (rewindState b) ih n true) _ _
    · exact hl
    · simpa using rewind_step a F T ih (n+1) b hb hn hi
    · exact hind (by omega)

def stepCost (a : Bits) (b : B) (x : Bool) :=
  if (command (ctrl a b) x (ATG.PaperII.Comparator.symbol a b.s.n)).motion=2 then b.s.n+2 else 1

theorem bit_then (a F : Bits) (T i : Nat) (b : B) (x : Bool) (u : Nat) (z : Config)
    (hb:bb a b) (ha:a.length≤T) (hi:i<F.length) (hx:F[i]?=some x)
    (hr:ATG.PaperII.FiniteList.Runs code F (semanticCfg a T (i+2) (readBit a b x)) u z) :
    ATG.PaperII.FiniteList.Runs code F (semanticCfg a T (i+1) b) (stepCost a b x+u) z := by
  let c:=command (ctrl a b) x (ATG.PaperII.Comparator.symbol a b.s.n)
  have hs:=scan_bounds _ (ctrl_bound a b hb)
  have hl:(semanticCfg a T (i+1) b).state<code.q:=by
    rw [code_q]; unfold semanticCfg cfg Q; simp only; omega
  have hstep:=scan_bit_step a F T i b x hb ha hi hx
  change step .decision (some code) F (semanticCfg a T (i+1) b)=
    cfg a T (if c.motion=2 then rewindState c.next else scanState c.next) (i+2)
      (if c.motion=1 then b.s.n+1 else b.s.n) true at hstep
  have hsim:=command_sim a b x hb
  change c.next=ctrl a (readBit a b x) ∧ motionOK b.s.n (readBit a b x).s.n c.motion at hsim
  have he:=hsim.1
  have hm:=hsim.2
  unfold motionOK at hm
  change ATG.PaperII.FiniteList.Runs code F _ ((if c.motion=2 then b.s.n+2 else 1)+u) _
  rcases hm with ⟨h,n⟩|⟨h,n⟩|⟨h,n⟩
  · simp only [h,show (0:Nat)≠2 by decide,show (0:Nat)≠1 by decide,if_false] at hstep ⊢
    rw [show 1+u=u+1 by omega]
    apply ATG.PaperII.LiteralVerifier.prepend _ _ _ (semanticCfg a T (i+2) (readBit a b x)) _ _ hl _ hr
    simpa only [semanticCfg,he,n] using hstep
  · simp only [h,show (1:Nat)≠2 by decide,if_false,if_true] at hstep ⊢
    rw [show 1+u=u+1 by omega]
    apply ATG.PaperII.LiteralVerifier.prepend _ _ _ (semanticCfg a T (i+2) (readBit a b x)) _ _ hl _ hr
    simpa only [semanticCfg,he,n] using hstep
  · simp only [h,show (2:Nat)≠1 by decide,if_false,if_true] at hstep ⊢
    rw [show b.s.n+2+u=(b.s.n+1+u)+1 by omega]
    apply ATG.PaperII.LiteralVerifier.prepend _ _ _
      (cfg a T (rewindState c.next) (i+2) b.s.n true) _ _ hl hstep
    apply rewind_then _ _ _ _ _ _ _ _ (cmd_bound a b x hb) (Nat.le_trans hb.1.1 ha) (by omega)
    change ATG.PaperII.FiniteList.Runs code F (cfg a T (scanState c.next) (i+2) 0 true) u z
    rw [he]
    simpa only [semanticCfg,n] using hr

theorem acceptance_control (a : Bits) (b : B) (hb:bb a b) :
    acceptControl (ctrl a b)=finish a b := by
  have hp:=hb.2
  unfold acceptControl ctrl finish readBit
  by_cases h:b.phase=0
  · simp [h,acceptBits,accepted,bitNat]
  · rw [if_neg h]
    by_cases h':b.phase<3
    · rw [if_pos h']
      have hh:3+2*(b.phase-1)+bitNat true≠2:=by simp [bitNat]; omega
      change (b.phase==0 && accepted b.s)=(3+2*(b.phase-1)+bitNat true==2 && accepted b.s)
      have hzero:(b.phase==0)=false:=by exact Bool.eq_false_iff.mpr (fun htrue=>h (beq_iff_eq.mp htrue))
      have htwo:(3+2*(b.phase-1)+bitNat true==2)=false:=by exact Bool.eq_false_iff.mpr (fun htrue=>hh (beq_iff_eq.mp htrue))
      rw [hzero,htwo]
    · rw [if_neg h']
      simp [h,acceptBits]

theorem row_end (b : B) (cur mk : Nat) (hb:bb dummy b) :
    row (scanState b) 3 cur mk=⟨finRewind (acceptControl b),actions cur mk 1 1⟩ := by
  have hs:=scan_bounds b hb
  have hd:decode (scanState b-1)=b:=by
    rw [show scanState b-1=index b by unfold scanState; omega,decode_index dummy b hb]
  simp [row,show scanState b≠0 by omega,hs.2,hd]

theorem end_step (a F : Bits) (T : Nat) (b : B) (hb:bb a b) (ha:a.length≤T) :
    step .decision (some code) F (semanticCfg a T (F.length+1) b)=
      cfg a T (finRewind (finish a b)) (F.length+1) b.s.n true := by
  have hn:=Nat.le_trans hb.1.1 ha
  have hs:=scan_bounds _ (ctrl_bound a b hb)
  have h:inputSymbol F (F.length+1)=3:=by simp [inputSymbol,show ¬F.length+1≤F.length by omega]
  unfold semanticCfg
  rw [step_row a F T _ _ _ true hn (by unfold Q; omega),h,row_end _ _ _ (ctrl_bound a b hb),
    acceptance_control a b hb]
  simp only [if_true]
  rw [apply_marked a F T _ _ _ _ _ _ hn]
  simp [moveInput,moveHead]

theorem row_fin (v : Bool) (n inp cur : Nat) :
    row (finRewind v) inp cur (marker n)=
      if n=0 then ⟨inputRewind v,actions cur 0 1 1⟩
      else ⟨finRewind v,actions cur (marker n) 1 0⟩ := by
  cases v <;> by_cases h:n=0 <;> simp [row,finRewind,inputRewind,marker,h,
    show ¬2*M+1≤M by omega,show ¬2*M+2≤M by omega,
    show ¬2*M+1≤2*M by omega,show ¬2*M+2≤2*M by omega]

theorem marker_erase : (fun j=>if j=0 then 0 else marker j)=(fun _=>0) := by
  funext j; simp [marker]

theorem apply_erase (a F : Bits) (T s ih d : Nat) :
    applyRow .decision F (cfg a T s ih 0 true)
      ⟨d,actions (ATG.PaperII.Comparator.symbol a 0) 0 1 1⟩=
      cfg a T d (moveInput F.length ih 1) 0 false := by
  have ha:=ATG.PaperII.KeyMove.tab_same T (ATG.PaperII.Comparator.symbol a) 0 (Nat.zero_le _)
  have hm:=ATG.PaperII.KeyMove.tab_set T marker 0 0 (Nat.zero_le _)
  simp [applyRow,cfg,actions,tapes,List.range_succ,List.replicate_succ,moveHead,appendAction,ha,hm,marker_erase]

theorem fin_step (a F : Bits) (T ih n : Nat) (v : Bool) (hn:n≤T) (hi:ih≤F.length+1) :
    step .decision (some code) F (cfg a T (finRewind v) ih n true)=
      cfg a T (if n=0 then inputRewind v else finRewind v) ih (n-1) (n≠0) := by
  have hs:finRewind v<Q:=by cases v <;> simp [finRewind,Q]
  rw [step_row a F T _ _ _ true hn hs]
  change applyRow .decision F _ (row (finRewind v) (inputSymbol F ih) (ATG.PaperII.Comparator.symbol a n) (marker n))=_
  rw [row_fin v n]
  by_cases h:n=0
  · subst n
    rw [if_pos rfl,apply_erase _ _ _ _ _ _]
    simp [moveInput,moveHead,Nat.min_eq_right hi]
  · rw [if_neg h,apply_marked _ _ _ _ _ _ _ _ _ hn,if_neg h]
    have hnz:decide (n≠0)=true:=by simp [h]
    simp [moveInput,moveHead,Nat.min_eq_right hi,h]

theorem row_input (v : Bool) (inp cur : Nat) :
    row (inputRewind v) inp cur 0 =
      if inp=0 then ⟨terminal v,actions cur 0 1 1⟩ else ⟨inputRewind v,actions cur 0 0 1⟩ := by
  cases v <;> by_cases h:inp=0 <;> simp [row,inputRewind,finRewind,terminal,h,
    show ¬2*M+3≤M by omega,show ¬2*M+4≤M by omega,
    show ¬2*M+3≤2*M by omega,show ¬2*M+4≤2*M by omega]

theorem input_step (a F : Bits) (T ih : Nat) (v : Bool) (hi:ih≤F.length+1) :
    step .decision (some code) F (cfg a T (inputRewind v) ih 0 false)=
      cfg a T (if ih=0 then terminal v else inputRewind v) (ih-1) 0 false := by
  have hs:inputRewind v<Q:=by cases v <;> simp [inputRewind,Q]
  rw [step_row a F T _ _ _ false (Nat.zero_le _) hs]
  change applyRow .decision F _ (row (inputRewind v) (inputSymbol F ih) (ATG.PaperII.Comparator.symbol a 0) 0)=_
  rw [row_input v]
  by_cases h:ih=0
  · subst ih
    simp only [inputSymbol]
    have hh:=apply_preserve a F T (inputRewind v) 0 0 (terminal v) 1 1 false (Nat.zero_le _)
    simpa [moveInput,moveHead] using hh
  · have hin:inputSymbol F ih≠0:=by simp [inputSymbol,h]; split <;> omega
    rw [if_neg hin,if_neg h]
    have hh:=apply_preserve a F T (inputRewind v) ih 0 (inputRewind v) 0 1 false (Nat.zero_le _)
    simpa [moveInput,moveHead,Nat.min_eq_right (by omega:ih-1≤F.length+1)] using hh

theorem input_runs (a F : Bits) (T ih : Nat) (v : Bool) (hi:ih≤F.length+1) :
    ATG.PaperII.FiniteList.Runs code F (cfg a T (inputRewind v) ih 0 false) (ih+1)
      (cfg a T (terminal v) 0 0 false) := by
  have hl:inputRewind v<code.q:=by rw [code_q]; cases v <;> simp [inputRewind,Q]
  induction ih with
  | zero =>
    apply ATG.PaperII.LiteralVerifier.prepend _ _ _ (cfg a T (terminal v) 0 0 false) _ 0
    · exact hl
    · simpa using input_step a F T 0 v hi
    · simp [ATG.PaperII.FiniteList.Runs,ATG.PaperII.FiniteList.endAt,ATG.PaperII.FiniteList.tr,makeChain]
  | succ i ih =>
    apply ATG.PaperII.LiteralVerifier.prepend _ _ _ (cfg a T (inputRewind v) i 0 false) _ (i+1)
    · exact hl
    · simpa using input_step a F T (i+1) v hi
    · exact ih (by omega)

theorem fin_runs (a F : Bits) (T ih n : Nat) (v : Bool) (hn:n≤T) (hi:ih≤F.length+1) :
    ATG.PaperII.FiniteList.Runs code F (cfg a T (finRewind v) ih n true) (n+1+(ih+1))
      (cfg a T (terminal v) 0 0 false) := by
  have hl:finRewind v<code.q:=by rw [code_q]; cases v <;> simp [finRewind,Q]
  induction n with
  | zero =>
    rw [show 0+1+(ih+1)=(ih+1)+1 by omega]
    apply ATG.PaperII.LiteralVerifier.prepend _ _ _ (cfg a T (inputRewind v) ih 0 false) _ (ih+1)
    · exact hl
    · simpa using fin_step a F T ih 0 v hn hi
    · exact input_runs a F T ih v hi
  | succ n hind =>
    rw [show n+1+1+(ih+1)=(n+1+(ih+1))+1 by omega]
    apply ATG.PaperII.LiteralVerifier.prepend _ _ _ (cfg a T (finRewind v) ih n true) _ _
    · exact hl
    · simpa using fin_step a F T ih (n+1) v hn hi
    · exact hind (by omega)

theorem eof_runs (a F : Bits) (T : Nat) (b : B) (hb:bb a b) (ha:a.length≤T) :
    ATG.PaperII.FiniteList.Runs code F (semanticCfg a T (F.length+1) b)
      (b.s.n+F.length+4) (cfg a T (terminal (finish a b)) 0 0 false) := by
  have hs:=scan_bounds _ (ctrl_bound a b hb)
  rw [show b.s.n+F.length+4=(b.s.n+1+((F.length+1)+1))+1 by omega]
  apply ATG.PaperII.LiteralVerifier.prepend _ _ _ (cfg a T (finRewind (finish a b)) (F.length+1) b.s.n true) _ _
  · rw [code_q]; change scanState (ctrl a b)<Q; unfold Q; omega
  · exact end_step a F T b hb ha
  · exact fin_runs a F T _ _ _ (Nat.le_trans hb.1.1 ha) (Nat.le_refl _)

def suffixTime (a : Bits) (flen : Nat) : B→Bits→Nat
  | b,[] => b.s.n+flen+4
  | b,x::r => stepCost a b x+suffixTime a flen (readBit a b x) r

theorem suffix_bound (a : Bits) (flen : Nat) (b : B) (r : Bits) (hb:bb a b) :
    suffixTime a flen b r≤r.length*(a.length+2)+a.length+flen+4 := by
  induction r generalizing b with
  | nil =>
    have hn:=hb.1.1
    simp [suffixTime]; omega
  | cons x r ih =>
    have hh:=ih (readBit a b x) (read_bound a b x hb)
    have hstep:stepCost a b x≤a.length+2:=by
      unfold stepCost; split <;> have hn:=hb.1.1 <;> omega
    simp only [suffixTime,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

/-- Actual complete suffix run on a physical raw formula. Each letter
is scanned once; all intermediate index reset steps are genuine. -/
theorem suffix_runs (a pre r : Bits) (T : Nat) (b : B) (hb:bb a b) (ha:a.length≤T) :
    ATG.PaperII.FiniteList.Runs code (pre++r) (semanticCfg a T (pre.length+1) b)
      (suffixTime a (pre++r).length b r)
      (cfg a T (terminal (finish a (bitRun a r b))) 0 0 false) := by
  induction r generalizing pre b with
  | nil =>
    simp only [List.append_nil,suffixTime,bitRun,List.foldl_nil]
    exact eof_runs a pre T b hb ha
  | cons x r ih =>
    have he:pre++x::r=(pre++[x])++r:=by simp
    have hx:(pre++x::r)[pre.length]?=some x:=by simp
    have hi:pre.length<(pre++x::r).length:=by simp
    have hnext:=ih (pre++[x]) (readBit a b x) (read_bound a b x hb)
    rw [←he] at hnext
    simp only [List.length_append,List.length_singleton] at hnext
    rw [suffixTime]
    apply bit_then a (pre++x::r) T pre.length b x _ _ hb ha hi hx
    simpa [bitRun,Nat.add_assoc] using hnext

theorem initial_ctrl_exact (a : Bits) :
    initialCtrl (ATG.PaperII.Comparator.symbol a 0)=ctrl a (initialB a) := by
  cases a with
  | nil => rfl
  | cons x a => cases x <;> rfl

theorem preloaded_cfg (a : Bits) (T : Nat) :
    cfg a T 0 0 0 false=ATG.PaperII.KeyMove.initialCfg a [] T := by
  simp [cfg,ATG.PaperII.KeyMove.initialCfg,ATG.PaperII.KeyMove.cfg,
    ATG.PaperII.KeyMove.blank_tab,ATG.PaperII.KeyMove.symbol_tab T [] (Nat.zero_le _),ATG.PaperII.Comparator.tape]

theorem setup_step (a F : Bits) (T : Nat) :
    step .decision (some code) F (cfg a T 0 0 0 false)=semanticCfg a T 1 (initialB a) := by
  rw [step_row a F T _ _ _ false (Nat.zero_le _) (by unfold Q; omega)]
  have ha:=ATG.PaperII.KeyMove.tab_same T (ATG.PaperII.Comparator.symbol a) 0 (Nat.zero_le _)
  have hm:=ATG.PaperII.KeyMove.tab_set T (fun _=>0) 0 2 (Nat.zero_le _)
  simp [row,initial_ctrl_exact,applyRow,cfg,semanticCfg,actions,tapes,List.range_succ,
    List.replicate_succ,moveHead,moveInput,appendAction,ha,hm,initialB,initialS]
  rfl

def verifyTime (a F : Bits) := 1+suffixTime a F.length (initialB a) F

theorem verifyTime_bound (a F : Bits) :
    verifyTime a F≤1+F.length*(a.length+2)+a.length+F.length+4 := by
  have h:=suffix_bound a F.length (initialB a) F (ATG.PaperII.LiteralVerifier.initial_bound a)
  unfold verifyTime
  omega

theorem runtime_verifies (a F : Bits) (T : Nat) (ha:a.length≤T) :
    ATG.PaperII.FiniteList.Runs code F (ATG.PaperII.KeyMove.initialCfg a [] T)
      (verifyTime a F) (cfg a T (terminal (ATG.PaperII.DynamicLCC.rawV F a)) 0 0 false) := by
  have hh:=suffix_runs a [] F T (initialB a) (ATG.PaperII.LiteralVerifier.initial_bound a) ha
  simp only [List.nil_append,List.length_nil,Nat.zero_add] at hh
  rw [finish_fold,tokens_verify] at hh
  rw [←preloaded_cfg]
  unfold verifyTime
  rw [Nat.add_comm 1]
  apply ATG.PaperII.LiteralVerifier.prepend _ _ _ (semanticCfg a T 1 (initialB a)) _ _
  · rw [code_q]; change 0<Q; decide
  · exact setup_step a F T
  · exact hh

theorem terminal_layout (a : Bits) (T : Nat) (v : Bool) :
    cfg a T (terminal v) 0 0 false =
      shiftConfig (if v then code.q else code.q+1) (ATG.PaperII.KeyMove.initialCfg a [] T) := by
  rw [←preloaded_cfg,code_q]
  simp [cfg,shiftConfig,terminal]

#print axioms suffix_bound
#print axioms suffix_runs
#print axioms initial_ctrl_exact
#print axioms preloaded_cfg
#print axioms setup_step
#print axioms verifyTime_bound
#print axioms runtime_verifies
#print axioms terminal_layout

#print axioms acceptance_control
#print axioms row_end
#print axioms end_step
#print axioms row_fin
#print axioms marker_erase
#print axioms apply_erase
#print axioms fin_step
#print axioms row_input
#print axioms input_step
#print axioms input_runs
#print axioms fin_runs
#print axioms eof_runs

#print axioms apply_marked
#print axioms step_row
#print axioms row_scan
#print axioms scan_bit_step
#print axioms row_rewind
#print axioms rewind_step
#print axioms rewind_then
#print axioms bit_then

#print axioms code_q
#print axioms code_rows
#print axioms table_length
#print axioms table_mem
#print axioms table_get
#print axioms token_bound
#print axioms command_bound
#print axioms scan_bounds
#print axioms initial_ctrl_bound
#print axioms row_legal
#print axioms code_legal
#print axioms scan_cfg
#print axioms actual_row
#print axioms apply_preserve

#print axioms ctrl_bound
#print axioms last_nonzero
#print axioms symbol_nonzero
#print axioms symbol_zero_eq
#print axioms last_bit
#print axioms token_sim
#print axioms command_sim
#print axioms cmd_bound
end ATG.PaperII.DynamicVerifier
