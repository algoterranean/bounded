import FirstTerminalNative
/-! Physical status-strip gate for the real normalized candidate tape
layout. The candidate tape is contiguous raw trits at origin, the
other work tapes blank. Scan to blank, retreat one, test/erase the
actual final flag, return paired heads to origin via scratch marker,
then enter separate YES/NO labels. -/
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false
namespace ATG.PaperII.StatusStrip1308
open PaperI.Native ATG.PaperII.Loader
open ATG.PaperII.PositiveNativeRecord1276.Standalone (iterate firstTerminal firstTerminal_exact)

def tab (T:Nat) (f:Nat→Nat):List Nat:=(List.range (T+1)).map f
def sym (a:Bits) (j:Nat):Nat:=if j<a.length then trit (a.getD j false) else 0
def blank (_j:Nat):Nat:=0
def origin (j:Nat):Nat:=if j=0 then 1 else 0
def put (f:Nat→Nat) (i v:Nat):Nat→Nat:=fun j=>if j=i then v else f j

def cfg (T s i:Nat) (f g:Nat→Nat):Config:=
  ⟨s,0,[0,i,i,0,0],[tab T blank,tab T f,tab T g,tab T blank,tab T blank],[]⟩

theorem tab_get (T:Nat) (f:Nat→Nat) (i:Nat) (hi:i≤T):
    (tab T f).getD i 0=f i:=by
  simp [tab,List.getD_eq_getElem?_getD,show i<T+1 by omega]

theorem tab_set (T:Nat) (f:Nat→Nat) (i v:Nat) (hi:i≤T):
    (tab T f).set i v=tab T (put f i v):=by
  apply List.ext_getElem?
  intro j
  by_cases hj:j≤T
  · by_cases he:j=i
    · subst j; simp [tab,put,show i<T+1 by omega]
    · simp [tab,put,he,Ne.symm he,show j<T+1 by omega]
  · by_cases he:j=i <;> simp_all [tab,put,show ¬j<T+1 by omega]

theorem put_same (f:Nat→Nat) (i:Nat):put f i (f i)=f:=by
  funext j
  by_cases h:j=i <;> simp [put,h]

theorem put_origin:put blank 0 1=origin:=by
  funext j; simp [put,blank,origin]
theorem clear_origin:put origin 0 0=blank:=by
  funext j; by_cases h:j=0 <;> simp [put,origin,blank,h]

theorem sym_lt (a:Bits) (i:Nat):sym a i<3:=by
  unfold sym
  split
  · cases a.getD i false <;> decide
  · decide

theorem origin_lt (i:Nat):origin i<3:=by
  unfold origin; split <;> decide

theorem sym_nonzero (a:Bits) (i:Nat) (hi:i<a.length):sym a i≠0:=by
  rw [sym,if_pos hi];cases a.getD i false <;> decide
theorem sym_end (a:Bits):sym a a.length=0:=by simp [sym]

theorem sym_append_tag (a:Bits) (b:Bool):
    sym (a++[b]) a.length=trit b:=by
  unfold sym
  rw [if_pos (by simp)]
  simp [List.getD_eq_getElem?_getD,List.getElem?_append_right (Nat.le_refl _)]

theorem erase_tag (a:Bits) (b:Bool):
    put (sym (a++[b])) a.length 0=sym a:=by
  funext j
  by_cases he:j=a.length
  · subst j; simp [put,sym]
  · by_cases hj:j<a.length
    · have hj':j<(a++[b]).length:=by simp;omega
      rw [put,if_neg he,sym,if_pos hj',sym,if_pos hj]
      simp [List.getD_eq_getElem?_getD,List.getElem?_append_left hj]
    · have hj':¬j<(a++[b]).length:=by simp;omega
      rw [put,if_neg he,sym,if_neg hj',sym,if_neg hj]

def row (s u v:Nat):Row:=
  if s=0 then ⟨1,[0,u,1,0,0,1,1,1,1,1,1]⟩
  else if s=1 then
    if u≠0 then ⟨1,[0,u,v,0,0,1,1,2,2,1,1]⟩
    else if v=1 then ⟨6,[0,0,0,0,0,1,1,1,1,1,1]⟩
    else ⟨2,[0,0,v,0,0,1,1,0,0,1,1]⟩
  else if s=2 then ⟨if u=2 then 3 else 4,[0,0,v,0,0,1,1,1,1,1,1]⟩
  else if v=1 then ⟨if s=3 then 5 else 6,[0,u,0,0,0,1,1,1,1,1,1]⟩
  else ⟨s,[0,u,v,0,0,1,1,0,0,1,1]⟩

def gate:Code:=⟨5,(List.range (5*972)).map (fun j=>row (j/972) (j%81/27) (j%27/9))⟩

theorem gate_legal:Legal .decision gate:=by
  refine ⟨by decide,by simp [gate,decision_scans],?_⟩
  intro r hr
  obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hr
  have hj':j<5*972:=List.mem_range.mp hj
  have hS:j/972<5:=by omega
  have hu:j%81/27<3:=by omega
  have hv:j%27/9<3:=by omega
  have hs:j/972=0∨j/972=1∨j/972=2∨j/972=3∨j/972=4:=by omega
  have hU:j%81/27=0∨j%81/27=1∨j%81/27=2:=by omega
  have hV:j%27/9=0∨j%27/9=1∨j%27/9=2:=by omega
  rcases hs with hs|hs|hs|hs|hs <;> rcases hU with hu|hu|hu <;>
    rcases hV with hv|hv|hv <;> rw [hs,hu,hv] <;> decide

theorem scan (T s i:Nat) (f g:Nat→Nat) (hi:i≤T):
    scannedWork .decision (cfg T s i f g)=[0,f i,g i,0,0]:=by
  have hf:=tab_get T f i hi
  have hg:=tab_get T g i hi
  have hb:=tab_get T blank 0 (Nat.zero_le _)
  simp [cfg,scannedWork,tapes,List.range_succ,List.getD_eq_getElem?_getD,blank] at hf hg hb ⊢
  exact ⟨hb,hf,hg,hb⟩

theorem gate_rule (F:Bits) (T s i:Nat) (f g:Nat→Nat)
    (hi:i≤T) (hs:s<5) (hf:f i<3) (hg:g i<3):
    actualRule .decision gate F (cfg T s i f g)=row s (f i) (g i):=by
  unfold actualRule
  rw [scan _ _ _ _ _ hi]
  have he:rowIndex .decision (cfg T s i f g).state
      (inputSymbol F (cfg T s i f g).inputHead) [0,f i,g i,0,0]=
      s*972+(27*f i+9*g i):=by
    simp [cfg,rowIndex,inputSymbol,scanCode,decision_scans]
    omega
  rw [he]
  have hidx:s*972+(27*f i+9*g i)<5*972:=by omega
  have hdiv:(s*972+(27*f i+9*g i))/972=s:=by omega
  have hmod0:(s*972+(27*f i+9*g i))%81/27=f i:=by omega
  have hmod1:(s*972+(27*f i+9*g i))%27/9=g i:=by omega
  simp [gate,List.getD_eq_getElem?_getD,List.getElem?_range hidx,hdiv,hmod0,hmod1]

/-- General exact apply of the fixed physical actions. -/
theorem apply_gate (F:Bits) (T s i dest u v mv:Nat) (f g:Nat→Nat) (hi:i≤T):
    applyRow .decision F (cfg T s i f g)
      ⟨dest,[0,u,v,0,0,1,1,mv,mv,1,1]⟩=
      cfg T dest (moveHead i mv) (put f i u) (put g i v):=by
  have hblank:(tab T blank).set 0 0=tab T blank:=by
    rw [tab_set _ _ _ _ (Nat.zero_le _)]
    congr 1
    exact put_same blank 0
  simp [applyRow,cfg,tapes,List.range_succ,moveHead,moveInput,appendAction,
    tab_set T f i u hi,tab_set T g i v hi,hblank]

theorem gate_step (F:Bits) (T s i:Nat) (f g:Nat→Nat)
    (hi:i≤T) (hs:s<5) (hf:f i<3) (hg:g i<3):
    step .decision (some gate) F (cfg T s i f g)=
      applyRow .decision F (cfg T s i f g) (row s (f i) (g i)):=by
  rw [step]
  change (if s<5 then _ else _) = _
  rw [if_pos hs,gate_rule _ _ _ _ _ _ hi hs hf hg]

theorem setup (F a:Bits) (T:Nat):
    step .decision (some gate) F (cfg T 0 0 (sym a) blank)=
      cfg T 1 0 (sym a) origin:=by
  rw [gate_step _ _ _ _ _ _ (Nat.zero_le _) (by decide) (sym_lt _ _) (by decide)]
  rw [show row 0 (sym a 0) (blank 0)=⟨1,[0,sym a 0,1,0,0,1,1,1,1,1,1]⟩ by rfl]
  rw [apply_gate _ _ _ _ _ _ _ _ _ _ (Nat.zero_le _),put_same,put_origin]
  rfl

theorem forward (F a:Bits) (T i:Nat) (hi:i<a.length) (hT:i≤T):
    step .decision (some gate) F (cfg T 1 i (sym a) origin)=
      cfg T 1 (i+1) (sym a) origin:=by
  rw [gate_step _ _ _ _ _ _ hT (by decide) (sym_lt _ _) (origin_lt _)]
  rw [show row 1 (sym a i) (origin i)=⟨1,[0,sym a i,origin i,0,0,1,1,2,2,1,1]⟩ by simp [row,sym_nonzero a i hi]]
  rw [apply_gate _ _ _ _ _ _ _ _ _ _ hT,put_same,put_same]
  simp [moveHead]

theorem at_end (F a:Bits) (T:Nat) (hn:0<a.length) (hT:a.length≤T):
    step .decision (some gate) F (cfg T 1 a.length (sym a) origin)=
      cfg T 2 (a.length-1) (sym a) origin:=by
  rw [gate_step _ _ _ _ _ _ hT (by decide) (sym_lt _ _) (origin_lt _)]
  rw [show row 1 (sym a a.length) (origin a.length)=⟨2,[0,0,0,0,0,1,1,0,0,1,1]⟩ by simp [row,sym_end,origin,show a.length≠0 by omega]]
  rw [apply_gate _ _ _ _ _ _ _ _ _ _ hT]
  have ha:sym a a.length=0:=sym_end _
  have hb:origin a.length=0:=by simp [origin,show a.length≠0 by omega]
  have hpa:put (sym a) a.length 0=sym a:=by
    exact (congrArg (put (sym a) a.length) ha.symm).trans (put_same _ _)
  have hpb:put origin a.length 0=origin:=by
    exact (congrArg (put origin a.length) hb.symm).trans (put_same _ _)
  rw [hpa,hpb]
  simp [moveHead]

def branch (b:Bool):Nat:=if b then 3 else 4
def terminal (b:Bool):Nat:=if b then 5 else 6

theorem strip_tag (F a:Bits) (b:Bool) (T:Nat) (hT:a.length+1≤T):
    step .decision (some gate) F (cfg T 2 a.length (sym (a++[b])) origin)=
      cfg T (branch b) a.length (sym a) origin:=by
  have hi:a.length≤T:=by omega
  rw [gate_step _ _ _ _ _ _ hi (by decide) (sym_lt _ _) (origin_lt _)]
  rw [show row 2 (sym (a++[b]) a.length) (origin a.length)=⟨branch b,[0,0,origin a.length,0,0,1,1,1,1,1,1]⟩ by rw [sym_append_tag]; cases b <;> rfl]
  rw [apply_gate _ _ _ _ _ _ _ _ _ _ hi,erase_tag,put_same]
  simp [moveHead]

theorem rewind (F a:Bits) (b:Bool) (T i:Nat) (hi:0<i) (hT:i≤T):
    step .decision (some gate) F (cfg T (branch b) i (sym a) origin)=
      cfg T (branch b) (i-1) (sym a) origin:=by
  have hs:branch b<5:=by cases b <;> decide
  rw [gate_step _ _ _ _ _ _ hT hs (sym_lt _ _) (origin_lt _)]
  have h0:branch b≠0:=by cases b <;> decide
  have h1:branch b≠1:=by cases b <;> decide
  have h2:branch b≠2:=by cases b <;> decide
  have hm:origin i≠1:=by simp [origin,show i≠0 by omega]
  simp only [row,if_neg h0,if_neg h1,if_neg h2,if_neg hm]
  rw [apply_gate _ _ _ _ _ _ _ _ _ _ hT,put_same,put_same]
  simp [moveHead]

theorem finish (F a:Bits) (b:Bool) (T:Nat):
    step .decision (some gate) F (cfg T (branch b) 0 (sym a) origin)=
      cfg T (terminal b) 0 (sym a) blank:=by
  have hs:branch b<5:=by cases b <;> decide
  rw [gate_step _ _ _ _ _ _ (Nat.zero_le _) hs (sym_lt _ _) (origin_lt _)]
  rw [show row (branch b) (sym a 0) (origin 0)=
    ⟨terminal b,[0,sym a 0,0,0,0,1,1,1,1,1,1]⟩ by cases b <;> rfl]
  rw [apply_gate _ _ _ _ _ _ _ _ _ _ (Nat.zero_le _),put_same,clear_origin]
  rfl


theorem iterate_add (f:Config→Config) (c:Config) (i j:Nat):
    iterate f c (i+j)=iterate f (iterate f c i) j:=by
  induction j with
  | zero=>rfl
  | succ j ih=>rw [Nat.add_succ,iterate,iterate,ih]

theorem forward_all (F a:Bits) (T n:Nat) (hn:n≤a.length) (hT:a.length≤T):
    iterate (step .decision (some gate) F) (cfg T 1 0 (sym a) origin) n=
      cfg T 1 n (sym a) origin:=by
  induction n with
  | zero=>rfl
  | succ n ih=>
    rw [iterate,ih (by omega)]
    exact forward F a T n (by omega) (by omega)

theorem rewind_all (F a:Bits) (b:Bool) (T i n:Nat) (hn:n≤i) (hT:i≤T):
    iterate (step .decision (some gate) F) (cfg T (branch b) i (sym a) origin) n=
      cfg T (branch b) (i-n) (sym a) origin:=by
  induction n with
  | zero=>rfl
  | succ n ih=>
    rw [iterate,ih (by omega),rewind F a b T (i-n) (by omega) (by omega)]
    congr 1

def sliceTime (a:Bits):Nat:=2*a.length+5

theorem exact_run (F a:Bits) (b:Bool) (T:Nat) (hT:a.length+1≤T):
    iterate (step .decision (some gate) F) (cfg T 0 0 (sym (a++[b])) blank) (sliceTime a)=
      cfg T (terminal b) 0 (sym a) blank:=by
  let G:=step .decision (some gate) F
  let w:=a++[b]
  have hw:w.length=a.length+1:=by simp [w]
  have hW:w.length≤T:=by omega
  have h0:iterate G (cfg T 0 0 (sym w) blank) 1=cfg T 1 0 (sym w) origin:=setup F w T
  have h1:iterate G (cfg T 1 0 (sym w) origin) w.length=cfg T 1 w.length (sym w) origin:=
    forward_all F w T w.length (Nat.le_refl _) hW
  have h2:iterate G (cfg T 1 w.length (sym w) origin) 1=cfg T 2 a.length (sym w) origin:=by
    have hh:=at_end F w T (by omega) hW
    change iterate G (cfg T 1 w.length (sym w) origin) 1=cfg T 2 a.length (sym w) origin
    rw [show a.length=w.length-1 by omega]
    exact hh
  have h3:iterate G (cfg T 2 a.length (sym w) origin) 1=cfg T (branch b) a.length (sym a) origin:=
    strip_tag F a b T hT
  have h4:iterate G (cfg T (branch b) a.length (sym a) origin) a.length=
      cfg T (branch b) 0 (sym a) origin:=by
    simpa using rewind_all F a b T a.length a.length (Nat.le_refl _) (by omega)
  have h5:iterate G (cfg T (branch b) 0 (sym a) origin) 1=cfg T (terminal b) 0 (sym a) blank:=
    finish F a b T
  change iterate G (cfg T 0 0 (sym w) blank) (sliceTime a)=_
  rw [show sliceTime a=((((1+w.length)+1)+1)+a.length)+1 by unfold sliceTime;omega,
    iterate_add,iterate_add,iterate_add,iterate_add,iterate_add,h0,h1,h2,h3,h4,h5]

/-- Every earlier state of the physical strip gate is live. In particular
the false flag is not confused with timeout or an unchecked terminal. -/
theorem exact_live (F a:Bits) (b:Bool) (T j:Nat) (hT:a.length+1≤T) (hj:j<sliceTime a):
    (iterate (step .decision (some gate) F) (cfg T 0 0 (sym (a++[b])) blank) j).state<gate.q:=by
  let G:=step .decision (some gate) F
  let w:=a++[b]
  have hw:w.length=a.length+1:=by simp [w]
  have hW:w.length≤T:=by omega
  have h0:iterate G (cfg T 0 0 (sym w) blank) 1=cfg T 1 0 (sym w) origin:=setup F w T
  have h1:iterate G (cfg T 1 0 (sym w) origin) w.length=cfg T 1 w.length (sym w) origin:=
    forward_all F w T w.length (Nat.le_refl _) hW
  have h2:iterate G (cfg T 1 w.length (sym w) origin) 1=cfg T 2 a.length (sym w) origin:=by
    have hh:=at_end F w T (by omega) hW
    rw [show a.length=w.length-1 by omega]
    exact hh
  have h3:iterate G (cfg T 2 a.length (sym w) origin) 1=cfg T (branch b) a.length (sym a) origin:=
    strip_tag F a b T hT
  have hj':j<2*a.length+5:=hj
  change (iterate G (cfg T 0 0 (sym w) blank) j).state<gate.q
  by_cases hJ:j=0
  · subst j;change 0<5;decide
  · by_cases hmid:j≤1+w.length
    · rw [show j=1+(j-1) by omega,iterate_add,h0,forward_all F w T _ (by omega) hW]
      change 1<5;decide
    · by_cases hlast:j=1+w.length+1
      · rw [hlast,iterate_add,iterate_add,h0,h1,h2]
        change 2<5;decide
      · have hcut:1+w.length+1+1≤j:=by omega
        let r:=j-(1+w.length+1+1)
        have hr:r≤a.length:=by dsimp [r];omega
        rw [show j=(1+w.length+1+1)+r by dsimp [r];omega,
          iterate_add,iterate_add,iterate_add,iterate_add,h0,h1,h2,h3,
          rewind_all F a b T _ _ hr (by omega)]
        change branch b<5
        cases b <;> decide

theorem exact_first (F a:Bits) (b:Bool) (T B:Nat) (hT:a.length+1≤T)
    (hB:sliceTime a≤B):
    firstTerminal (step .decision (some gate) F) gate.q
      (cfg T 0 0 (sym (a++[b])) blank) B=some (sliceTime a):=by
  apply (firstTerminal_exact _ _ _ _ _).mpr
  refine ⟨hB,?_,fun i hi=>exact_live F a b T i hT hi⟩
  rw [exact_run _ _ _ _ hT]
  change 5≤terminal b
  cases b <;> decide

/-- Missing flag: even an empty untagged tape is rejected after two
actual steps, returning an empty tape and clear scratch. -/
theorem empty_reject (F:Bits) (T:Nat):
    iterate (step .decision (some gate) F) (cfg T 0 0 (sym []) blank) 2=
      cfg T 6 0 (sym []) blank:=by
  let G:=step .decision (some gate) F
  have h0:iterate G (cfg T 0 0 (sym []) blank) 1=cfg T 1 0 (sym []) origin:=setup F [] T
  change iterate G _ (1+1)=_
  rw [iterate_add,h0]
  change step .decision (some gate) F (cfg T 1 0 (sym []) origin)=_
  rw [gate_step _ _ _ _ _ _ (Nat.zero_le _) (by decide) (sym_lt _ _) (origin_lt _)]
  rw [show row 1 (sym [] 0) (origin 0)=⟨6,[0,0,0,0,0,1,1,1,1,1,1]⟩ by rfl,
    apply_gate _ _ _ _ _ _ _ _ _ _ (Nat.zero_le _),clear_origin]
  have h:put (sym []) 0 0=sym []:=put_same _ _
  rw [h]
  rfl



/-- The physical candidate cells are exactly the old normalized tape
representation, not an alternative logical word encoding. -/
theorem tab_sym_literal (a:Bits) (T:Nat) (hT:a.length≤T):
    tab T (sym a)=a.map trit++List.replicate (T+1-a.length) 0:=by
  apply List.ext_getElem?
  intro j
  by_cases hj:j≤T
  · by_cases ha:j<a.length
    · have hm:j<(a.map trit).length:=by simpa using ha
      rw [List.getElem?_append_left hm,List.getElem?_map,List.getElem?_eq_getElem ha]
      simp [tab,sym,ha,show j<T+1 by omega,List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem ha]
    · have hm:(a.map trit).length≤j:=by simpa using Nat.le_of_not_gt ha
      rw [List.getElem?_append_right hm]
      have hj':j-a.length<T+1-a.length:=by omega
      simp [tab,sym,ha,show j<T+1 by omega,hj']
  · have hn:(a.map trit++List.replicate (T+1-a.length) 0).length≤j:=by simp;omega
    rw [List.getElem?_eq_none hn]
    simp [tab,show ¬j<T+1 by omega]

theorem tab_blank_literal (T:Nat):tab T blank=List.replicate (T+1) 0:=by
  change (List.range (T+1)).map (fun _=>0)=_
  simp [List.map_const']

theorem normalized_literal (a:Bits) (T s:Nat) (ha:a.length≤T):
    cfg T s 0 (sym a) blank=⟨s,0,[0,0,0,0,0],
      [List.replicate (T+1) 0,a.map trit++List.replicate (T+1-a.length) 0,
       List.replicate (T+1) 0,List.replicate (T+1) 0,List.replicate (T+1) 0],[]⟩:=by
  simp [cfg,tab_blank_literal,tab_sym_literal a T ha]

theorem gate_parse:parseMarked .decision (markedCode .decision gate)=some gate:=
  serialize_exact _ _ gate_legal

#print axioms normalized_literal
#print axioms gate_parse

def control (a:Bits) (b:Bool) (T:Nat):Bool:=
  decide (iterate (step .decision (some gate) [false,true])
    (cfg T 0 0 (sym (a++[b])) blank) (sliceTime a)=cfg T (terminal b) 0 (sym a) blank)

#eval control [] true 1
#eval control [] false 1
#eval control [true] true 2
#eval control [true] false 2
#eval control [false,true] true 3
#eval control [true,true] false 4
#eval control [false,false,false] true 9
#eval control [true,false,true] false 4
#eval (iterate (step .decision (some gate) [])
  (cfg 0 0 0 (sym []) blank) 2).state
#eval firstTerminal (step .decision (some gate) [true]) gate.q
  (cfg 5 0 0 (sym [false,true,true]) blank) 25

example:control [] true 1=true:=by native_decide
example:control [] false 1=true:=by native_decide
example:control [true] true 2=true:=by native_decide
example:control [true] false 2=true:=by native_decide
example:control [false,true] true 3=true:=by native_decide
example:control [true,true] false 4=true:=by native_decide
example:control [false,false,false] true 9=true:=by native_decide
example:control [true,false,true] false 4=true:=by native_decide
example:(iterate (step .decision (some gate) []) (cfg 0 0 0 (sym []) blank) 2).state=6:=by native_decide
example:firstTerminal (step .decision (some gate) [true]) gate.q
  (cfg 5 0 0 (sym [false,true,true]) blank) 25=some 9:=by native_decide

#print axioms exact_run
#print axioms exact_live
#print axioms exact_first
#print axioms empty_reject

#print axioms gate_legal
#print axioms gate_rule
#print axioms strip_tag
#print axioms finish
end ATG.PaperII.StatusStrip1308
