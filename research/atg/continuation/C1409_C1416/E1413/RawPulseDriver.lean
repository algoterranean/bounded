import PulseLive
/-! Fixed 17-live-state native pulse controller. State0 consumes raw unary
header bits and returns from each fitting pulse. The delimiter launches
three further fixed pulse blocks while holding the body cursor. Any
wrap terminates NO (mode widen), all fits terminate YES (no widening). -/
namespace ATG.PaperII.RawPulseDriver1413
open PaperI.Native ATG.PaperII.Loader
open ATG.PaperII.BinaryPulse1405 (C exit)
open ATG.PaperII.PulseLive1413 (carryLen next wraps)
open ATG.PaperII.PulseArithmetic1405 (cell value)
open ATG.PaperII.StatusStrip1308 (tab put_same iterate_add)
open ATG.PaperII.RowPadNative1333 (countCell count_lt)
open ATG.PaperII.PositiveNativeRecord1276.Standalone (iterate)
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

def offset (p:Nat):Nat:=1+4*p

def dest (p s:Nat):Nat:=if s=4 then (if p=0 then 0 else if p<3 then offset (p+1) else 17) else if s=5 then 18 else offset p+s

def reloc (p:Nat) (c:Config):Config:={c with state:=dest p c.state}

def mapped (p:Nat) (r:Row):Row:=⟨dest p r.dest,r.actions⟩

def sched (a u v:Nat):Row:=if a=2 then ⟨1,[u,v,2,1,1,0]⟩ else if a=1 then ⟨5,[u,v,2,1,1,0]⟩ else ⟨18,[u,v,1,1,1,0]⟩

def code (mir:Bool):Code:=⟨17,(List.range 612).map (fun j=>if j<36 then sched (j/9) (j%9/3) (j%3) else mapped ((j-36)/144) ((BinaryPulse1405.code mir).rows.getD ((j-36)%144) (defaultRow 4)))⟩

theorem legal (mir:Bool):Legal .search (code mir):=by
  refine ⟨by change 0<17;decide,by simp [code,search_scans],?_⟩
  intro r hr
  obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hr
  have hj':j<612:=List.mem_range.mp hj
  by_cases h:j<36
  · rw [if_pos h]
    change rowOK .search 17 (sched (j/9) (j%9/3) (j%3))=true
    have ha:j/9=0∨j/9=1∨j/9=2∨j/9=3:=by omega
    have hu:j%9/3=0∨j%9/3=1∨j%9/3=2:=by omega
    have hv:j%3=0∨j%3=1∨j%3=2:=by omega
    rcases ha with ha|ha|ha|ha <;> rcases hu with hu|hu|hu <;> rcases hv with hv|hv|hv <;>
      rw [ha,hu,hv] <;> decide
  · rw [if_neg h]
    let p:=(j-36)/144
    let k:=(j-36)%144
    let A:=BinaryPulse1405.code mir
    have hp:p<4:=by dsimp [p];omega
    have hk:k<A.rows.length:=by
      have hA: A.rows.length=144:=by simp [A,BinaryPulse1405.code]
      rw [hA]
      dsimp [k]
      omega
    have hr:=getD_mem (d:=defaultRow 4) hk
    have hOK:rowOK .search A.q (A.rows.getD k (defaultRow 4))=true:=(BinaryPulse1405.legal mir).2.2 _ hr
    obtain ⟨hd,hl,ha⟩:=(rowOK_iff _ _ _).mp hOK
    change (A.rows.getD k (defaultRow 4)).dest≤5 at hd
    refine (rowOK_iff _ _ _).mpr ⟨?_,hl,ha⟩
    change dest p (A.rows.getD k (defaultRow 4)).dest≤18
    unfold dest
    split
    · split
      · omega
      · split
        · unfold offset;omega
        · omega
    · split
      · omega
      · unfold offset;omega

theorem dest_live (p s:Nat) (hs:s<4):dest p s=offset p+s:=by simp [dest,show s≠4 by omega,show s≠5 by omega]

theorem row_reloc (mir:Bool) (F:Bits) (c:Config) (p:Nat) (hp:p<4) (hs:c.state<4)
    (hw:∀ a∈scannedWork .search c,a<3):
    actualRule .search (code mir) F (reloc p c)=mapped p (actualRule .search (BinaryPulse1405.code mir) F c):=by
  let j:=rowIndex .search c.state (inputSymbol F c.inputHead) (scannedWork .search c)
  have hj:j<144:=by
    have h:=rowIndex_bound .search 4 c.state (inputSymbol F c.inputHead) (scannedWork .search c) hs (inputSymbol_bound _ _) (by simp [scannedWork]) hw
    simpa [search_scans] using h
  have he:rowIndex .search (reloc p c).state (inputSymbol F (reloc p c).inputHead) (scannedWork .search (reloc p c))=36+144*p+j:=by
    simp [reloc,dest_live p _ hs,offset,rowIndex,j,scannedWork,search_scans,Nat.add_mul];omega
  unfold actualRule
  rw [he]
  have hb:36+144*p+j<612:=by omega
  have hn:¬36+144*p+j<36:=by omega
  have hd:(36+144*p+j-36)/144=p:=by omega
  have hm:(36+144*p+j-36)%144=j:=by omega
  change (code mir).rows.getD (36+144*p+j) _=mapped p ((BinaryPulse1405.code mir).rows.getD j _)
  simp [code,List.getD_eq_getElem?_getD,List.getElem?_range hb,hn,hd,hm,BinaryPulse1405.code]

theorem step_reloc (mir:Bool) (F:Bits) (c:Config) (p:Nat) (hp:p<4) (hs:c.state<4)
    (hw:∀ a∈scannedWork .search c,a<3):
    step .search (some (code mir)) F (reloc p c)=reloc p (step .search (some (BinaryPulse1405.code mir)) F c):=by
  have hq:(reloc p c).state<(code mir).q:=by change dest p c.state<17;rw [dest_live _ _ hs];unfold offset;omega
  simp only [step,hq,show c.state<(BinaryPulse1405.code mir).q from hs,if_pos]
  rw [row_reloc mir F c p hp hs hw]
  rfl

theorem iter_inv (mir:Bool) (F:Bits) (c:Config) (T i t:Nat)
    (hi:Inv .search (some (BinaryPulse1405.code mir)) F T i c):
    Inv .search (some (BinaryPulse1405.code mir)) F T (i+t) (iterate (step .search (some (BinaryPulse1405.code mir)) F) c t):=by
  induction t with
  | zero=>simpa [iterate] using hi
  | succ t ih=>rw [iterate,show i+(t+1)=i+t+1 by omega];exact inv_step (serialize_exact _ _ (BinaryPulse1405.legal mir)) ih

theorem iter_reloc (mir:Bool) (F:Bits) (c:Config) (p T i t:Nat) (hp:p<4)
    (hi:Inv .search (some (BinaryPulse1405.code mir)) F T i c)
    (hl:∀ j<t,(iterate (step .search (some (BinaryPulse1405.code mir)) F) c j).state<4):
    iterate (step .search (some (code mir)) F) (reloc p c) t=reloc p (iterate (step .search (some (BinaryPulse1405.code mir)) F) c t):=by
  induction t with
  | zero=>rfl
  | succ t ih=>rw [iterate,ih (fun j hj=>hl j (by omega)),iterate,step_reloc _ _ _ _ hp (hl t (by omega)) (inv_scanned (iter_inv mir F c T i t hi))]

theorem ready (mir:Bool) (F:Bits) (T h i:Nat) (bs o:Bits) (hh:h≤F.length+1) (ho:o.length≤i):
    Inv .search (some (BinaryPulse1405.code mir)) F T i (C mir T 0 h 0 (cell bs) o):=by
  cases mir <;> simp [PaperI.Native.Inv,C,ATG.PaperII.ThresholdNative1365.orient,ATG.PaperII.UnaryHalve1349.cfg,
    ATG.PaperII.UnaryHalve1349.flipCfg,ATG.PaperII.CountedCycle1381.out,BinaryPulse1405.code,codeQ,tapes,tab,hh,ho] <;>
      first | exact ⟨fun a ha=>PulseArithmetic1405.cell_lt _ _,fun a ha=>count_lt _ _⟩ | exact ⟨fun a ha=>count_lt _ _,fun a ha=>PulseArithmetic1405.cell_lt _ _⟩

theorem pulse_block (mir:Bool) (F:Bits) (T h i p:Nat) (bs o:Bits) (hp:p<4) (hT:bs.length+1≤T) (hh:h≤F.length+1) (ho:o.length≤i):
    iterate (step .search (some (code mir)) F) (reloc p (C mir T 0 h 0 (cell bs) o)) (2*carryLen bs+3)=
      reloc p (C mir T (exit (wraps bs)) h 0 (cell (next bs)) o):=by
  rw [iter_reloc mir F _ p T i _ hp (ready mir F T h i bs o hh ho)
    (fun j hj=>PulseLive1413.pulse_live mir F T h j bs o hT hh hj),PulseLive1413.pulse mir F T h bs o hT hh]

theorem sched_actual (mir:Bool) (F:Bits) (T h:Nat) (bs o:Bits):
    actualRule .search (code mir) F (C mir T 0 h 0 (cell bs) o)=sched (inputSymbol F h) 2 2:=by
  have hc:cell bs 0=2:=by simp [cell]
  have hscan:scannedWork .search (C mir T 0 h 0 (cell bs) o)=[2,2]:=by
    cases mir
    · change scannedWork .search (ATG.PaperII.UnaryHalve1349.cfg T 0 h 0 0 (cell bs) (countCell 1))=[2,2]
      rw [ATG.PaperII.UnaryHalve1349.scanned _ _ _ _ _ _ _ (Nat.zero_le _) (Nat.zero_le _),hc];rfl
    · change scannedWork .search (ATG.PaperII.UnaryHalve1349.cfg T 0 h 0 0 (countCell 1) (cell bs))=[2,2]
      rw [ATG.PaperII.UnaryHalve1349.scanned _ _ _ _ _ _ _ (Nat.zero_le _) (Nat.zero_le _),hc];rfl
  unfold actualRule
  rw [hscan]
  have hInput:=inputSymbol_bound F h
  have he:rowIndex .search (C mir T 0 h 0 (cell bs) o).state
    (inputSymbol F (C mir T 0 h 0 (cell bs) o).inputHead) [2,2]=inputSymbol F h*9+8:=by cases mir <;> simp [C,ATG.PaperII.ThresholdNative1365.orient,ATG.PaperII.CountedCycle1381.out,ATG.PaperII.UnaryHalve1349.cfg,ATG.PaperII.UnaryHalve1349.flipCfg,rowIndex,scanCode,search_scans] <;> omega
  rw [he]
  have hb:inputSymbol F h*9+8<36:=by omega
  have hb':inputSymbol F h*9+8<612:=by omega
  have ha:(inputSymbol F h*9+8)/9=inputSymbol F h:=by omega
  have hu:(inputSymbol F h*9+8)%9/3=2:=by omega
  have hv:(inputSymbol F h*9+8)%3=2:=by omega
  simp [code,List.getD_eq_getElem?_getD,List.getElem?_range hb',hb,ha,hu,hv]

theorem sched_true (mir:Bool) (F:Bits) (T h:Nat) (bs o:Bits) (ha:inputSymbol F h=2) (hh:h+1≤F.length+1):
    step .search (some (code mir)) F (C mir T 0 h 0 (cell bs) o)=reloc 0 (C mir T 0 (h+1) 0 (cell bs) o):=by
  rw [step,if_pos (by rw [PulseLive1413.state_of];change 0<17;decide),sched_actual mir F T h bs o,ha]
  have hc:cell bs 0=2:=by simp [cell]
  have hv:countCell 1 0=2:=rfl
  have hs:sched 2 2 2=⟨1,[cell bs 0,countCell 1 0,2,1,1,0]⟩:=by rw [hc,hv];rfl
  unfold C
  rw [hs]
  have he: (if mir then ATG.PaperII.UnaryHalve1349.flipRow ⟨1,[cell bs 0,countCell 1 0,2,1,1,0]⟩ else ⟨1,[cell bs 0,countCell 1 0,2,1,1,0]⟩)=⟨1,[cell bs 0,countCell 1 0,2,1,1,0]⟩:=by rw [hc,hv];cases mir <;> rfl
  rw [←he]
  rw [SuffixReader1389.orient_apply _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Nat.zero_le _) (Nat.zero_le _),put_same,put_same]
  simp [moveInput,moveHead,Nat.min_eq_right hh,reloc,dest,offset]
  cases mir <;> rfl

theorem sched_false (mir:Bool) (F:Bits) (T h:Nat) (bs o:Bits) (ha:inputSymbol F h=1) (hh:h+1≤F.length+1):
    step .search (some (code mir)) F (C mir T 0 h 0 (cell bs) o)=reloc 1 (C mir T 0 (h+1) 0 (cell bs) o):=by
  rw [step,if_pos (by rw [PulseLive1413.state_of];change 0<17;decide),sched_actual mir F T h bs o,ha]
  have hc:cell bs 0=2:=by simp [cell]
  have hv:countCell 1 0=2:=rfl
  have hs:sched 1 2 2=⟨5,[cell bs 0,countCell 1 0,2,1,1,0]⟩:=by rw [hc,hv];rfl
  unfold C
  rw [hs]
  have he: (if mir then ATG.PaperII.UnaryHalve1349.flipRow ⟨5,[cell bs 0,countCell 1 0,2,1,1,0]⟩ else ⟨5,[cell bs 0,countCell 1 0,2,1,1,0]⟩)=⟨5,[cell bs 0,countCell 1 0,2,1,1,0]⟩:=by rw [hc,hv];cases mir <;> rfl
  rw [←he]
  rw [SuffixReader1389.orient_apply _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Nat.zero_le _) (Nat.zero_le _),put_same,put_same]
  simp [moveInput,moveHead,Nat.min_eq_right hh,reloc,dest,offset]
  cases mir <;> rfl

#print axioms pulse_block
#print axioms sched_true
#print axioms sched_false
end ATG.PaperII.RawPulseDriver1413
