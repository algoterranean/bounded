import G2172base
namespace ATG.G2172
open ATG.PaperI.Native ATG.G2156 ATG.G2164
set_option maxHeartbeats 5000000

-- Literal D1994 read-only seek/rew subgraph.  finish means the
-- next prescribed symbolic state, not a machine terminal.
inductive ScanState
 | seek | flag (origin:Bool) | rew | mv (n d:Nat) (next:ScanState)
 | write (origin:Bool) | finish | reject
 deriving DecidableEq
def mv (n d:Nat) (next:ScanState):ScanState :=
 if n=0 then next else .mv n d next

def scanStep (a:Tape) (t:Fin 2) : ScanState × Nat → ScanState × Nat
 | (.seek,p)=>if a p=1 ∨ a p=2 then
       (mv (2+2*t.val) 2 (.flag (a p==2)),p) else (.reject,p)
 | (.flag o,p)=>if a p=1 then (mv (5-(2+2*t.val)) 2 .seek,p)
     else if a p=2 then (.write o,moveHead p 0) else (.reject,p)
 | (.rew,p)=>if a p=2 then (.finish,p)
     else if a p=1 then (mv 5 0 .rew,p) else (.reject,p)
 | (.mv n d q,p)=>(mv (n-1) d q,moveHead p d)
 | (q,p)=>(q,p)

def runScan (a:Tape) (t:Fin 2):Nat→ScanState×Nat→ScanState×Nat
 | 0,q=>q
 | n+1,q=>runScan a t n (scanStep a t q)

theorem runScan_add (a:Tape) (t:Fin 2) (m n:Nat) (q:ScanState×Nat):
 runScan a t (m+n) q=runScan a t n (runScan a t m q) := by
 induction m generalizing q with
 | zero=>simp[runScan]
 | succ m ih=>rw[Nat.succ_add];simp only[runScan,ih]

theorem run_mv (a:Tape) (t:Fin 2) (n d p:Nat) (q:ScanState):
 runScan a t n (mv n d q,p)=(q,walkHead n p d) := by
 induction n generalizing p with
 | zero=>simp[mv,runScan,walkHead]
 | succ n ih=>
   simp only[runScan,mv,Nat.succ_ne_zero,if_false,scanStep,Nat.add_sub_cancel,walkHead]
   change runScan a t n (mv n d q,moveHead p d) = _
   rw[ih]

theorem seek_miss {L a h v} (H:PackedOK L a h v) (t:Fin 2) (i:Nat)
 (hi:i<L) (hh:i≠h t):
 runScan a t 7 (.seek,5*i)=(.seek,5*(i+1)) := by
 have ht:=t.isLt
 let off:=2+2*t.val
 have hn:7=1+off+1+(5-off):=by dsimp[off];omega
 rw[hn,runScan_add,runScan_add,runScan_add]
 have hm:=H.marker i hi
 have hf:=H.flag i hi t
 have hf':a (pos i t 1)=1:=by simpa[Ne.symm hh] using hf
 have hm':a (5*i)=1∨a (5*i)=2:=by rw[hm];split <;> simp
 change runScan a t (5-off) (runScan a t 1
   (runScan a t off (scanStep a t (.seek,5*i))))=_
 simp only[scanStep,hm',if_true]
 change runScan a t (5-off) (runScan a t 1
   (runScan a t off (mv off 2 (.flag (a (5*i)==2)),5*i)))=_
 rw[run_mv,seek_head_offset]
 simp only[runScan,scanStep,hf',if_true]
 rw[run_mv,seek_miss_offset]

theorem seek_hit {L a h v} (H:PackedOK L a h v) (t:Fin 2):
 runScan a t (2+2*t.val+2) (.seek,5*(h t))=
 (.write (h t==0),pos (h t) t 0) := by
 let i:=h t
 let off:=2+2*t.val
 have he:2+2*t.val+2=1+off+1:=by dsimp[off];omega
 rw[he,runScan_add,runScan_add]
 have hm:=H.marker i (H.live t)
 have hm':a (5*i)=1∨a (5*i)=2:=by rw[hm];split <;> simp
 have hf:a (pos i t 1)=2:=by simp[H.flag i (H.live t) t,i]
 have ho:(a (5*i)==2)=(i==0):=by rw[hm];by_cases hz:i=0 <;> simp[hz]
 change runScan a t 1 (runScan a t off (scanStep a t (.seek,5*i)))=_
 simp only[scanStep,hm',if_true,ho]
 change runScan a t 1 (runScan a t off (mv off 2 (.flag (i==0)),5*i))=_
 rw[run_mv,seek_head_offset]
 simp[runScan,scanStep,hf,flag_to_symbol,i]

theorem seek_prefix {L a h v} (H:PackedOK L a h v) (t:Fin 2) (i:Nat)
 (hi:i≤h t):runScan a t (7*i) (.seek,0)=(.seek,5*i) := by
 induction i with
 | zero=>rfl
 | succ i ih=>
   have hh:i<h t:=by omega
   have hL:=H.live t
   rw[show 7*(i+1)=7*i+7 by omega,runScan_add,ih (by omega)]
   exact seek_miss H t i (by omega) (by omega)

theorem seek_literal {L a h v} (H:PackedOK L a h v) (t:Fin 2):
 runScan a t (7*h t+2+2*t.val+2) (.seek,0)=
 (.write (h t==0),pos (h t) t 0) := by
 rw[show 7*h t+2+2*t.val+2=7*h t+(2+2*t.val+2) by omega,
 runScan_add,seek_prefix H t _ (Nat.le_refl _),seek_hit H t]

theorem rew_block {L a h v} (H:PackedOK L a h v) (t:Fin 2) (i:Nat)
 (hi:i+1<L):
 runScan a t 6 (.rew,5*(i+1))=(.rew,5*i) := by
 have hm:a (5*(i+1))=1:=by simp[H.marker _ hi]
 rw[show 6=1+5 by decide,runScan_add]
 change runScan a t 5 (scanStep a t (.rew,5*(i+1)))=_
 simp only[scanStep,hm,show (1:Nat)≠2 by decide,if_false,if_true]
 rw[run_mv,walk_left]
 congr 1 <;> omega

theorem rew_prefix {L a h v} (H:PackedOK L a h v) (t:Fin 2) (i:Nat) (hi:i<L):
 runScan a t (6*i) (.rew,5*i)=(.rew,0) := by
 induction i with
 | zero=>rfl
 | succ i ih=>
   rw[show 6*(i+1)=6+6*i by omega,runScan_add,rew_block H t i hi]
   exact ih (by omega)

theorem rew_literal {L a h v} (H:PackedOK L a h v) (t:Fin 2) (i:Nat) (hi:i<L):
 runScan a t (6*i+1) (.rew,5*i)=(.finish,0) := by
 rw[runScan_add,rew_prefix H t i hi]
 have hL:=H.live t
 have hm:a 0=2:=by simpa using H.marker 0 (by omega)
 simp[runScan,scanStep,hm]

-- Actual literal dispatch counts. Each seek uses read-only seek prefix,
-- hit dispatch, symbol write, flag dispatch, off-step origin rewind, and
-- six extra rows only on movement (5 mv + markdest).
def moveCost (h d:Nat):Nat := if (d=1 ∨ (d=0 ∧ h=0)) then 0 else 6
def seekCost (t:Fin 2) (h d:Nat):Nat :=
 7*h+2*(2+2*t.val)+5+6*moveHead h d+moveCost h d
def macroCost (L h0 h1 d0 d1:Nat):Nat :=
 12+11*L+seekCost ⟨0,by decide⟩ h0 d0+seekCost ⟨1,by decide⟩ h1 d1
theorem macro_upper (L h0 h1 d0 d1:Nat) (h0L:h0<L) (h1L:h1<L)
 (hd0:d0<3) (hd1:d1<3):macroCost L h0 h1 d0 d1≤60*(L+2) := by
 unfold macroCost seekCost moveCost moveHead
 simp only
 split <;> split <;> omega

-- Physical action is a row-local function of the decoded phase and
-- scanned old trit.  No next-head lookup or target execution oracle.
def scanMove (a:Tape) : ScanState × Nat → Nat
 | (.flag _,p)=>if a p=2 then 0 else 1
 | (.mv _ d _,_)=>d
 | _=>1

theorem scanStep_head (a:Tape) (t:Fin 2) (q:ScanState) (p:Nat):
 (scanStep a t (q,p)).2=moveHead p (scanMove a (q,p)) := by
 cases q <;> simp[scanStep,scanMove,moveHead]
 all_goals split <;> (try simp_all)
 all_goals split <;> (try simp_all)

-- Historical arbitrary compiled row-map contract, at actual old
-- rowIndex and actual scannedWork, not a replacement evaluator.
def ScanMap (C:Code) (F:Bits) (enc:ScanState→Nat)
 (host pair:Nat) (wire packed:List Nat) (c:Config) (t:Fin 2)
 (q:ScanState×Nat):Prop :=
 let next:=scanStep (valTape packed) t q
 enc q.1<C.q ∧
 actualRule .decision C F (phyCfg (enc q.1) host pair q.2 wire packed c)=
 laneRow (enc next.1) pair q.2 (packed.getD q.2 0)
   (scanMove (valTape packed) q) 1 wire c

theorem native_scan_step (C:Code) (F:Bits) (enc:ScanState→Nat)
 (host pair:Nat) (wire packed:List Nat) (c:Config) (t:Fin 2)
 (q:ScanState×Nat) (hh:host≤F.length+1)
 (H:ScanMap C F enc host pair wire packed c t q):
 let next:=scanStep (valTape packed) t q
 step .decision (some C) F (phyCfg (enc q.1) host pair q.2 wire packed c)=
 phyCfg (enc next.1) host pair next.2 wire packed c := by
 dsimp only
 unfold ScanMap at H
 have hl:(phyCfg (enc q.1) host pair q.2 wire packed c).state<C.q:=H.1
 simp only[step,hl,if_true,H.2]
 rw[lane_apply _ _ _ _ _ _ _ _ _ _ _ _ hh]
 rw[set_self_getD]
 rcases q with ⟨q,p⟩
 rw[scanStep_head]
 rfl

def nativeRun (C:Code) (F:Bits):Nat→Config→Config
 | 0,c=>c
 | n+1,c=>nativeRun C F n (step .decision (some C) F c)

-- Every preterminal phase encountered by the exact scanner must
-- satisfy the real row-map contract.  Final write/continuation is
-- deliberately not required to implement a scanner self-loop.
def MappedPrefix (C:Code) (F:Bits) (enc:ScanState→Nat)
 (host pair:Nat) (wire packed:List Nat) (c:Config) (t:Fin 2):
 Nat→ScanState×Nat→Prop
 | 0,_=>True
 | n+1,q=>ScanMap C F enc host pair wire packed c t q ∧
    MappedPrefix C F enc host pair wire packed c t n (scanStep (valTape packed) t q)

theorem native_scan_prefix (C:Code) (F:Bits) (enc:ScanState→Nat)
 (host pair:Nat) (wire packed:List Nat) (c:Config) (t:Fin 2)
 (q:ScanState×Nat) (n:Nat) (hh:host≤F.length+1)
 (H:MappedPrefix C F enc host pair wire packed c t n q):
 let next:=runScan (valTape packed) t n q
 nativeRun C F n (phyCfg (enc q.1) host pair q.2 wire packed c)=
 phyCfg (enc next.1) host pair next.2 wire packed c := by
 induction n generalizing q with
 | zero=>rfl
 | succ n ih=>
   change _ at H
   simp only[MappedPrefix] at H
   simp only[nativeRun,runScan]
   rw[native_scan_step C F enc host pair wire packed c t q hh H.1]
   exact ih _ H.2

theorem native_seek_literal (C:Code) (F:Bits) (enc:ScanState→Nat)
 (host pair:Nat) (wire packed:List Nat) (c:Config) (t:Fin 2)
 (L:Nat) (h:Heads) (v:Stores) (hh:host≤F.length+1)
 (H:PackedOK L (valTape packed) h v)
 (M:MappedPrefix C F enc host pair wire packed c t (7*h t+2+2*t.val+2) (.seek,0)):
 nativeRun C F (7*h t+2+2*t.val+2) (phyCfg (enc .seek) host pair 0 wire packed c)=
 phyCfg (enc (.write (h t==0))) host pair (pos (h t) t 0) wire packed c := by
 have e:=native_scan_prefix C F enc host pair wire packed c t (.seek,0) _ hh M
 dsimp only at e
 rw[seek_literal H t] at e
 exact e

theorem native_rew_literal (C:Code) (F:Bits) (enc:ScanState→Nat)
 (host pair:Nat) (wire packed:List Nat) (c:Config) (t:Fin 2)
 (L i:Nat) (h:Heads) (v:Stores) (hh:host≤F.length+1) (hi:i<L)
 (H:PackedOK L (valTape packed) h v)
 (M:MappedPrefix C F enc host pair wire packed c t (6*i+1) (.rew,5*i)):
 nativeRun C F (6*i+1) (phyCfg (enc .rew) host pair (5*i) wire packed c)=
 phyCfg (enc .finish) host pair 0 wire packed c := by
 have e:=native_scan_prefix C F enc host pair wire packed c t (.rew,5*i) _ hh M
 dsimp only at e
 rw[rew_literal H t i hi] at e
 exact e

-- For any actual supplied old history with progressively allocated
-- L=k+1 cells and legal moves, the paid macro cost is quadratic.
def historyCost (m:Nat) (data:Nat→Nat×Nat×Nat×Nat):Nat :=
 match m with
 | 0=>0
 | k+1=>historyCost k data+
   macroCost (k+1) (data k).1 (data k).2.1 (data k).2.2.1 (data k).2.2.2
theorem history_upper (m:Nat) (data:Nat→Nat×Nat×Nat×Nat)
 (H:∀ k<m,(data k).1<k+1 ∧ (data k).2.1<k+1 ∧
    (data k).2.2.1<3 ∧ (data k).2.2.2<3):
 historyCost m data≤60*m*(m+3) := by
 induction m with
 | zero=>simp[historyCost]
 | succ k ih=>
   have h0:=ih (fun j hj=>H j (by omega))
   have h1:=H k (by omega)
   have h2:=macro_upper (k+1) _ _ _ _ h1.1 h1.2.1 h1.2.2.1 h1.2.2.2
   simp only[historyCost]
   simp only[Nat.add_mul,Nat.mul_add] at *
   omega

-- The native decision table enumeration used by CanonPipeline:
-- one row per state, input symbol, and ordered five scanned trits.
theorem scan_index_exact (s a x0 x1 x2 x3 x4:Nat):
 rowIndex .decision s a [x0,x1,x2,x3,x4]=
 972*s+243*a+81*x0+27*x1+9*x2+3*x3+x4 := by
 simp only[rowIndex,scanCode,List.foldl_cons,List.foldl_nil,scans,tapes]
 omega

def compiledTable (q:Nat) (r:Fin (q*scans .decision)→Row):Code :=
 ⟨q,List.ofFn r⟩
theorem generated_row (q:Nat) (r:Fin (q*scans .decision)→Row)
 (i:Nat) (hi:i<q*scans .decision):
 (compiledTable q r).rows.getD i (defaultRow q)=r ⟨i,hi⟩ := by
 unfold compiledTable
 rw[List.getD_eq_getElem?_getD]
 have hlen:i<(List.ofFn r).length:=by simpa
 rw[List.getElem?_eq_getElem hlen]
 simp[List.getElem_ofFn]

-- No target state-number assumption beyond represented live state,
-- no accidental defaults: the actual historical selector is the
-- symbolic compiler row at the exact paid finite enumeration index.
theorem uniform_actual_rule (q:Nat) (r:Fin (q*scans .decision)→Row)
 (F:Bits) (c:Config)
 (hs:c.state<q) (hi:inputSymbol F c.inputHead<4)
 (hl:(scannedWork .decision c).length=tapes .decision)
 (hw:∀ a∈scannedWork .decision c,a<3):
 actualRule .decision (compiledTable q r) F c=
 r ⟨rowIndex .decision c.state (inputSymbol F c.inputHead) (scannedWork .decision c),
   rowIndex_bound .decision q _ _ _ hs hi hl hw⟩ := by
 unfold actualRule
 exact generated_row _ _ _ _

#print axioms scan_index_exact
#print axioms generated_row
#print axioms uniform_actual_rule
#print axioms native_seek_literal
#print axioms native_rew_literal
#print axioms history_upper
#print axioms scanStep_head
#print axioms native_scan_step
#print axioms native_scan_prefix
#print axioms runScan_add
#print axioms run_mv
#print axioms seek_miss
#print axioms seek_hit
#print axioms seek_prefix
#print axioms seek_literal
#print axioms rew_block
#print axioms rew_prefix
#print axioms rew_literal
#print axioms macro_upper
end ATG.G2172
