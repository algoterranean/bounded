import CyclicHalve
/-! Append precisely one physical output bit at each positive cyclic
halving transition (entry into opposite orientation), plus one bit at
the final stop, yielding binary width in unary. No counter or
input-head changes beyond the verified baseline machine. -/
namespace ATG.PaperII.CountedCycle1381
open PaperI.Native ATG.PaperII.Loader
open ATG.PaperII.CyclicHalve1374 (offset dest relocate start stop time finalMir finalN)
open ATG.PaperII.ThresholdNative1365 (C)
open ATG.PaperII.StatusStrip1308 (iterate_add)
open ATG.PaperII.PositiveNativeRecord1276.Standalone (iterate)
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

def out (c:Config) (o:Bits):Config:={c with output:=o}
def entering (d:Nat):Bool:=d==0 || d==9 || d==18
def row (r:Row):Row:=⟨r.dest,r.actions.set 5 (if entering r.dest then 2 else 0)⟩
def code:Code:=⟨18,CyclicHalve1374.code.rows.map row⟩

theorem legal:Legal .search code:=by
  -- The table is a fixed finite 648-row native object. Every entry is checked.
  refine ⟨by decide,by decide,?_⟩
  have ha:code.rows.all (rowOK .search code.q)=true:=by decide
  exact List.all_eq_true.mp ha

theorem parse:parseMarked .search (markedCode .search code)=some code:=serialize_exact _ _ legal

theorem rule_map (F:Bits) (c:Config) (o:Bits) (hs:c.state<18)
    (hw:∀ a∈scannedWork .search c,a<3):
    actualRule .search code F (out c o)=row (actualRule .search CyclicHalve1374.code F c):=by
  let j:=rowIndex .search c.state (inputSymbol F c.inputHead) (scannedWork .search c)
  have hj:j<CyclicHalve1374.code.rows.length:=by
    rw [CyclicHalve1374.legal.2.1]
    exact rowIndex_bound _ _ _ _ _ hs (inputSymbol_bound _ _) (by simp [scannedWork]) hw
  unfold actualRule
  change (CyclicHalve1374.code.rows.map row).getD j _=row (CyclicHalve1374.code.rows.getD j _)
  simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj]

theorem set_early (as:List Nat) (b j d:Nat) (hj:j<5):
    (as.set 5 b).getD j d=as.getD j d:=by
  simp [List.getD_eq_getElem?_getD,List.getElem?_set_ne (show 5≠j by omega)]

theorem set_last (as:List Nat) (b:Nat) (ha:as.length=6):
    (as.set 5 b).getD 5 0=b:=by
  simp [List.getD_eq_getElem?_getD,List.getElem?_set_self (show 5<as.length by omega)]

theorem apply_map (F:Bits) (c:Config) (o:Bits) (r:Row) (hr:r.actions.length=6):
    applyRow .search F (out c o) (row r)=out (applyRow .search F c r) (o++if entering r.dest then [true] else []):=by
  have h0:=set_early r.actions (if entering r.dest then 2 else 0) 0 0 (by decide)
  have h1:=set_early r.actions (if entering r.dest then 2 else 0) 1 0 (by decide)
  have h2:=set_early r.actions (if entering r.dest then 2 else 0) 2 1 (by decide)
  have h3:=set_early r.actions (if entering r.dest then 2 else 0) 3 1 (by decide)
  have h4:=set_early r.actions (if entering r.dest then 2 else 0) 4 1 (by decide)
  have h5:=set_last r.actions (if entering r.dest then 2 else 0) hr
  simp only [List.getD_eq_getElem?_getD] at h0 h1 h2 h3 h4 h5
  simp [applyRow,out,row,tapes,List.range_succ,h0,h1,h2,h3,h4,h5,appendAction]
  cases entering r.dest <;> rfl

theorem actual_row_member (F:Bits) (c:Config) (hs:c.state<18)
    (hw:∀ a∈scannedWork .search c,a<3):actualRule .search CyclicHalve1374.code F c∈CyclicHalve1374.code.rows:=by
  let j:=rowIndex .search c.state (inputSymbol F c.inputHead) (scannedWork .search c)
  have hj:j<CyclicHalve1374.code.rows.length:=by
    rw [CyclicHalve1374.legal.2.1]
    exact rowIndex_bound _ _ _ _ _ hs (inputSymbol_bound _ _) (by simp [scannedWork]) hw
  exact getD_mem hj

theorem step_map (F:Bits) (c:Config) (o:Bits) (hs:c.state<18)
    (hw:∀ a∈scannedWork .search c,a<3):
    step .search (some code) F (out c o)=
      out (step .search (some CyclicHalve1374.code) F c)
        (o++if entering (step .search (some CyclicHalve1374.code) F c).state then [true] else []):=by
  have hr: (actualRule .search CyclicHalve1374.code F c).actions.length=6:=
    (rowOK_iff _ _ _).mp (CyclicHalve1374.legal.2.2 _ (actual_row_member F c hs hw)) |>.2.1
  simp only [step,show (out c o).state<code.q from hs,show c.state<CyclicHalve1374.code.q from hs,if_pos]
  rw [rule_map F c o hs hw,apply_map F c o _ hr]
  rfl

theorem local_nozero (mir:Bool):((ThresholdLink1365.code mir).rows.all (fun r=>r.dest != 0))=true:=by
  cases mir <;> decide

theorem local_next_ne_zero (mir:Bool) (F:Bits) (c:Config) (hs:c.state<9)
    (hw:∀ a∈scannedWork .search c,a<3):
    (step .search (some (ThresholdLink1365.code mir)) F c).state≠0:=by
  let A:=ThresholdLink1365.code mir
  let j:=rowIndex .search c.state (inputSymbol F c.inputHead) (scannedWork .search c)
  have hj:j<A.rows.length:=by
    rw [(ThresholdLink1365.legal mir).2.1]
    exact rowIndex_bound _ _ _ _ _ (by simpa [A,ThresholdLink1365.q_eq] using hs) (inputSymbol_bound _ _) (by simp [scannedWork]) hw
  have hm:actualRule .search A F c∈A.rows:=getD_mem hj
  have h:((actualRule .search A F c).dest != 0)=true:=(List.all_eq_true.mp (local_nozero mir)) _ hm
  have hne:(actualRule .search A F c).dest≠0:=by simpa using h
  simp only [step,show c.state<(ThresholdLink1365.code mir).q by simpa [ThresholdLink1365.q_eq] using hs,if_pos]
  exact hne

theorem local_next_bound (mir:Bool) (F:Bits) (c:Config) (hs:c.state<9)
    (hw:∀ a∈scannedWork .search c,a<3):
    (step .search (some (ThresholdLink1365.code mir)) F c).state≤10:=by
  let A:=ThresholdLink1365.code mir
  let j:=rowIndex .search c.state (inputSymbol F c.inputHead) (scannedWork .search c)
  have hj:j<A.rows.length:=by
    rw [(ThresholdLink1365.legal mir).2.1]
    exact rowIndex_bound _ _ _ _ _ (by simpa [A,ThresholdLink1365.q_eq] using hs) (inputSymbol_bound _ _) (by simp [scannedWork]) hw
  have hm:actualRule .search A F c∈A.rows:=getD_mem hj
  have hb:=(rowOK_iff _ _ _).mp ((ThresholdLink1365.legal mir).2.2 _ hm) |>.1
  rw [ThresholdLink1365.q_eq] at hb
  simp only [step,show c.state<(ThresholdLink1365.code mir).q by simpa [ThresholdLink1365.q_eq] using hs,if_pos]
  exact hb

theorem entering_exact (mir:Bool) (s:Nat) (hs:s≤10) (hn:s≠0):entering (dest mir s)=decide (s=9∨s=10):=by
  by_cases h:s=9
  · subst s;cases mir <;> rfl
  · by_cases h':s=10
    · subst s;cases mir <;> rfl
    · have hlt:s<9:=by omega
      rw [CyclicHalve1374.dest_live mir s hlt]
      cases mir <;> simp [entering,offset,h,h',hn] <;> omega

theorem step_local (mir:Bool) (F:Bits) (c:Config) (o:Bits) (hs:c.state<9)
    (hw:∀ a∈scannedWork .search c,a<3):
    step .search (some code) F (out (relocate mir c) o)=
      out (relocate mir (step .search (some (ThresholdLink1365.code mir)) F c))
        (o++if (step .search (some (ThresholdLink1365.code mir)) F c).state=9 ∨ (step .search (some (ThresholdLink1365.code mir)) F c).state=10 then [true] else []):=by
  have hs':(relocate mir c).state<18:=by
    change dest mir c.state<18
    rw [CyclicHalve1374.dest_live _ _ hs];cases mir <;> simp [offset] <;> omega
  have hw':∀ a∈scannedWork .search (relocate mir c),a<3:=hw
  rw [step_map F _ o hs' hw',CyclicHalve1374.step_reloc mir F c hs hw]
  change out _ (o++if entering (dest mir (step .search (some (ThresholdLink1365.code mir)) F c).state) then [true] else [])=_
  rw [entering_exact mir _ (local_next_bound mir F c hs hw) (local_next_ne_zero mir F c hs hw)]
  simp

theorem iter_local (mir:Bool) (F:Bits) (c:Config) (o:Bits) (T i t:Nat)
    (hi:Inv .search (some (ThresholdLink1365.code mir)) F T i c) (hz:c.state<9)
    (hl:∀ j<t,(iterate (step .search (some (ThresholdLink1365.code mir)) F) c j).state<9):
    iterate (step .search (some code) F) (out (relocate mir c) o) t=
      out (relocate mir (iterate (step .search (some (ThresholdLink1365.code mir)) F) c t))
        (o++if (iterate (step .search (some (ThresholdLink1365.code mir)) F) c t).state=9 ∨ (iterate (step .search (some (ThresholdLink1365.code mir)) F) c t).state=10 then [true] else []):=by
  induction t with
  | zero=>simp [iterate,show c.state≠9 by omega,show c.state≠10 by omega]
  | succ t ih=>
    have ht:=hl t (by omega)
    rw [iterate,ih (fun j hj=>hl j (by omega)),if_neg (show ¬((iterate _ c t).state=9∨(iterate _ c t).state=10) by omega),List.append_nil]
    rw [step_local _ _ _ _ ht (inv_scanned (CyclicHalve1374.iter_inv mir F c T i t hi))]
    rfl

theorem positive (mir:Bool) (F:Bits) (T h n:Nat) (o:Bits) (hn:2≤n) (hT:n+1≤T) (hh:h≤F.length+1):
    iterate (step .search (some code) F) (out (start mir T h n) o) (2*n+8)=out (start (!mir) T h (n/2)) (o++[true]):=by
  unfold start
  rw [iter_local mir F _ o T 0 _ (PassLive1374.pass_ready mir F T h n 0 hh) (by rw [ThresholdNative1365.state_of];decide)
    (fun j hj=>PassLive1374.positive_live mir F T h n j hn hT hh hj),ThresholdLink1365.positive mir F T h n 0 hn hT hh (PassLive1374.ready mir F T h n 0 hh),ThresholdNative1365.state_of]
  cases mir <;> rfl

theorem negative (mir:Bool) (F:Bits) (T h n:Nat) (o:Bits) (hn:n<2) (hT:2≤T) (hh:h≤F.length+1):
    iterate (step .search (some code) F) (out (start mir T h n) o) 4=out (stop mir T h n) (o++[true]):=by
  unfold start
  rw [iter_local mir F _ o T 0 _ (PassLive1374.pass_ready mir F T h n 0 hh) (by rw [ThresholdNative1365.state_of];decide)
    (fun j hj=>PassLive1374.threshold_live mir F T h n j hT hh hj),ThresholdLink1365.negative mir F T h n 0 hn hT hh (PassLive1374.ready mir F T h n 0 hh),ThresholdNative1365.state_of]
  cases mir <;> rfl

theorem run (mir:Bool) (F:Bits) (T h n:Nat) (o:Bits) (hT:n+1≤T) (hT2:2≤T) (hh:h≤F.length+1):
    iterate (step .search (some code) F) (out (start mir T h n) o) (time n)=
      out (stop (finalMir mir n) T h (finalN n)) (o++List.replicate (UnaryHalve1349.rounds n+1) true):=by
  induction n using Nat.strongRecOn generalizing mir o with
  | ind n ih=>
    rw [CyclicHalve1374.time,CyclicHalve1374.finalMir,CyclicHalve1374.finalN,UnaryHalve1349.rounds]
    by_cases hn:2≤n
    · simp only [dif_pos hn]
      rw [iterate_add,positive mir F T h n o hn hT hh,ih (n/2) (Nat.div_lt_self (by omega) (by decide)) (!mir) (o++[true]) (by omega)]
      simp [List.replicate_succ,List.append_assoc]
    · simp only [dif_neg hn]
      change iterate _ _ 4 = out (stop mir T h n) (o++[true])
      exact negative mir F T h n o (by omega) hT2 hh

theorem run_log (mir:Bool) (F:Bits) (T h n:Nat) (o:Bits) (hT:n+1≤T) (hT2:2≤T) (hh:h≤F.length+1):
    iterate (step .search (some code) F) (out (start mir T h n) o) (time n)=
      out (stop (finalMir mir n) T h (finalN n)) (o++List.replicate (n.log2+1) true):=by
  rw [run mir F T h n o hT hT2 hh,UnaryHalve1349.rounds_exact]

def control (mir:Bool) (F:Bits) (T h n:Nat) (o:Bits):Bool:=
  decide (iterate (step .search (some code) F) (out (start mir T h n) o) (time n)=out (stop (finalMir mir n) T h (finalN n)) (o++List.replicate (n.log2+1) true))
example:control false [] 2 0 0 []=true:=by native_decide
example:control false [true] 2 1 1 [false]=true:=by native_decide
example:control false [false,true] 5 2 4 [true,false]=true:=by native_decide
example:control false [] 33 0 32 []=true:=by native_decide
example:control true [] 2 0 0 []=true:=by native_decide
example:control true [true] 2 1 1 [false]=true:=by native_decide
example:control true [false,true] 5 2 4 [true,false]=true:=by native_decide
example:control true [] 33 0 32 []=true:=by native_decide
#print axioms legal
#print axioms step_local
#print axioms iter_local
#print axioms run
#print axioms run_log
end ATG.PaperII.CountedCycle1381
