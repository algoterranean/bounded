import RawPulseDriver
/-! Exact repeated raw-header pulse schedule and three additional pulses.
The q header pulses never overflow at width(q); the final three are
precisely the width expansion discriminator. -/
namespace ATG.PaperII.ModeRun1413
open PaperI.Native ATG.PaperII.Loader
open ATG.PaperII.BinaryPulse1405 (C exit)
open ATG.PaperII.PulseLive1413 (next wraps carryLen)
open ATG.PaperII.PulseArithmetic1405 (cell value)
open ATG.PaperII.RawPulseDriver1413 (code reloc offset dest)
open ATG.PaperII.StatusStrip1308 (iterate_add)
open ATG.PaperII.PositiveNativeRecord1276.Standalone (iterate)
open ATG.PaperII.WidthRegister1341 (widthHeader header_true header_false)
set_option linter.unusedSimpArgs false

def word (n:Nat) (bs:Bits):Bits:=match n with | 0=>bs | n+1=>word n (next bs)

def scanTime (n:Nat) (bs:Bits):Nat:=match n with | 0=>0 | n+1=>1+(2*carryLen bs+3)+scanTime n (next bs)

theorem word_length (n:Nat) (bs:Bits):(word n bs).length=bs.length:=by
  induction n generalizing bs with
  | zero=>rfl
  | succ n ih=>rw [word,ih,PulseLive1413.next_length]

theorem word_value (n:Nat) (bs:Bits) (hn:value bs+n<2^bs.length):value (word n bs)=value bs+n:=by
  induction n generalizing bs with
  | zero=>simp [word]
  | succ n ih=>
    have hw:wraps bs=false:=by
      cases he:wraps bs
      · rfl
      · have h:=(PulseLive1413.wraps_exact bs).mp he;omega
    have hv:value (next bs)=value bs+1:=by rw [PulseLive1413.next_value,hw];rfl
    rw [word,ih (next bs) (by rw [hv,PulseLive1413.next_length];omega),hv];omega

theorem pulse_fit_return (mir:Bool) (F:Bits) (T h i:Nat) (bs o:Bits) (hT:bs.length+1≤T) (hh:h≤F.length+1) (ho:o.length≤i) (hw:wraps bs=false):
    iterate (step .search (some (code mir)) F) (reloc 0 (C mir T 0 h 0 (cell bs) o)) (2*carryLen bs+3)=C mir T 0 h 0 (cell (next bs)) o:=by
  rw [RawPulseDriver1413.pulse_block mir F T h i 0 bs o (by decide) hT hh ho,hw]
  cases mir <;> rfl

theorem scan (mir:Bool) (D:Bits) (q k n T i:Nat) (bs o:Bits) (hkn:k+n≤q)
    (hT:bs.length+1≤T) (ho:o.length≤i) (hn:value bs+n<2^bs.length):
    iterate (step .search (some (code mir)) (widthHeader q++D)) (C mir T 0 (k+1) 0 (cell bs) o) (scanTime n bs)=
      C mir T 0 (k+n+1) 0 (cell (word n bs)) o:=by
  induction n generalizing k bs with
  | zero=>simp [scanTime,word,iterate]
  | succ n ih=>
    have hw:wraps bs=false:=by
      cases he:wraps bs
      · rfl
      · have h:=(PulseLive1413.wraps_exact bs).mp he;omega
    have hv:value (next bs)=value bs+1:=by rw [PulseLive1413.next_value,hw];rfl
    have hh:k+2≤(widthHeader q++D).length+1:=by simp [widthHeader];omega
    let G:=step .search (some (code mir)) (widthHeader q++D)
    have h0:iterate G (C mir T 0 (k+1) 0 (cell bs) o) 1=reloc 0 (C mir T 0 (k+2) 0 (cell bs) o):=
      RawPulseDriver1413.sched_true mir (widthHeader q++D) T (k+1) bs o (header_true D q k (by omega)) hh
    have h1:=pulse_fit_return mir (widthHeader q++D) T (k+2) i bs o hT hh ho hw
    have h2:=ih (k+1) (next bs) (by omega) (by rw [PulseLive1413.next_length];exact hT) (by rw [hv,PulseLive1413.next_length];omega)
    rw [scanTime,word,iterate_add,iterate_add,h0,h1]
    change iterate G (C mir T 0 (k+1+1) 0 (cell (next bs)) o) (scanTime n (next bs))=_
    rw [h2]
    congr 1 <;> omega

theorem q_fits (q:Nat):q<2^width q:=by
  have h2:¬width q≤(q+1).log2:=by unfold width;omega
  have h3:¬2^width q≤q+1:=by intro hh;exact h2 ((Nat.le_log2 (by omega : q+1≠0)).mpr hh)
  omega

def afterQ (q:Nat):Bits:=word q (List.replicate (width q) false)

theorem afterQ_length (q:Nat):(afterQ q).length=width q:=by simp [afterQ,word_length]

theorem afterQ_value (q:Nat):value (afterQ q)=q:=by
  rw [afterQ,word_value _ _ (by simp [PulseArithmetic1405.value_all_false,q_fits]),PulseArithmetic1405.value_all_false];omega

def rawTime (q:Nat):Nat:=scanTime q (List.replicate (width q) false)+1

theorem raw (mir:Bool) (D:Bits) (q T i:Nat) (o:Bits) (hT:width q+1≤T) (ho:o.length≤i):
    iterate (step .search (some (code mir)) (widthHeader q++D)) (C mir T 0 1 0 (cell (List.replicate (width q) false)) o) (rawTime q)=
      reloc 1 (C mir T 0 (q+2) 0 (cell (afterQ q)) o):=by
  have hs:=scan mir D q 0 q T i (List.replicate (width q) false) o (by omega) (by simpa) ho (by simp [PulseArithmetic1405.value_all_false,q_fits])
  rw [rawTime,iterate_add,hs]
  have hh:q+2≤(widthHeader q++D).length+1:=by simp [widthHeader]
  rw [iterate,iterate,Nat.zero_add]
  change step .search (some (code mir)) (widthHeader q++D) (C mir T 0 (q+1) 0 (cell (afterQ q)) o)=_
  exact RawPulseDriver1413.sched_false mir _ T _ (afterQ q) o (header_false D q) hh

/-- Extra blocks stop as soon as a wrap occurs. On a wrap the word has
become zero, so the actual readable width already equals unary width. -/
def extraTime (l:Nat) (bs:Bits):Nat:=match l with | 0=>0 | l+1=>2*carryLen bs+3+(if wraps bs then 0 else extraTime l (next bs))
def extraWord (l:Nat) (bs:Bits):Bits:=match l with | 0=>bs | l+1=>if wraps bs then next bs else extraWord l (next bs)
def extraMode (l:Nat) (bs:Bits):Bool:=match l with | 0=>false | l+1=>if wraps bs then true else extraMode l (next bs)

theorem extra_mode_exact (l:Nat) (bs:Bits):extraMode l bs=decide (2^bs.length≤value bs+l):=by
  induction l generalizing bs with
  | zero=>simp [extraMode,show ¬2^bs.length≤value bs by have h:=PulseArithmetic1405.value_bound bs;omega]
  | succ l ih=>
    rw [extraMode]
    by_cases hw:wraps bs=true
    · rw [if_pos hw]
      have h:=(PulseLive1413.wraps_exact bs).mp hw
      simp [show 2^bs.length≤value bs+(l+1) by omega]
    · have hf:wraps bs=false:=by cases h:wraps bs <;> simp_all
      rw [if_neg hw,ih,PulseLive1413.next_length,PulseLive1413.next_value,hf]
      simp;omega

theorem extra_run (mir:Bool) (F:Bits) (T h i l:Nat) (bs o:Bits) (hl:0<l) (hl3:l≤3) (hT:bs.length+1≤T) (hh:h≤F.length+1) (ho:o.length≤i):
    iterate (step .search (some (code mir)) F) (reloc (4-l) (C mir T 0 h 0 (cell bs) o)) (extraTime l bs)=
      C mir T (if extraMode l bs then 18 else 17) h 0 (cell (extraWord l bs)) o:=by
  induction l generalizing bs with
  | zero=>omega
  | succ l ih=>
    have hp:4-(l+1)<4:=by omega
    rw [extraTime,extraMode,extraWord,iterate_add,RawPulseDriver1413.pulse_block mir F T h i _ bs o hp hT hh ho]
    by_cases hw:wraps bs=true
    · simp [hw,iterate,reloc,dest,exit,PulseLive1413.state_of]
      cases mir <;> rfl
    · have hf:wraps bs=false:=by cases h:wraps bs <;> simp_all
      simp only [hw,if_false,hf,Bool.false_eq_true]
      by_cases hz:l=0
      · subst l;simp [extraTime,extraWord,extraMode,iterate,reloc,dest,exit,offset,PulseLive1413.state_of]
        cases mir <;> rfl
      · have hpd:dest (4-(l+1)) (exit false)=offset (4-l):=by
          have h0:3-l≠0:=by omega
          have h3:3-l<3:=by omega
          simp [dest,exit,h0,h3,offset]
          omega
        have he:reloc (4-(l+1)) (C mir T (exit false) h 0 (cell (next bs)) o)=reloc (4-l) (C mir T 0 h 0 (cell (next bs)) o):=by
          unfold reloc
          rw [PulseLive1413.state_of,PulseLive1413.state_of,hpd,RawPulseDriver1413.dest_live _ _ (by decide)]
          cases mir <;> rfl
        rw [he,ih (next bs) (by omega) (by omega) (by rw [PulseLive1413.next_length];exact hT)]

def elapsed (q:Nat):Nat:=rawTime q+extraTime 3 (afterQ q)

theorem mode (q:Nat) (hq:0<q):extraMode 3 (afterQ q)=RowPadNative1333.widenPad q:=by
  rw [extra_mode_exact,afterQ_length,afterQ_value,UnaryHalve1349.mode_threshold q hq]

/-- Actual fixed original code, starting at first header bit with
readable old width register. It runs q+3 pulses unless the final
three already overflow. Both heads and body cursor restored. -/
theorem run (mir:Bool) (D:Bits) (q T i:Nat) (o:Bits) (hq:0<q) (hT:width q+1≤T) (ho:o.length≤i):
    iterate (step .search (some (code mir)) (widthHeader q++D)) (C mir T 0 1 0 (cell (List.replicate (width q) false)) o) (elapsed q)=
      C mir T (if RowPadNative1333.widenPad q then 18 else 17) (q+2) 0 (cell (extraWord 3 (afterQ q))) o:=by
  rw [elapsed,iterate_add,raw mir D q T i o hT ho]
  have hh:q+2≤(widthHeader q++D).length+1:=by simp [widthHeader]
  have hT':(afterQ q).length+1≤T:=by rw [afterQ_length];exact hT
  rw [extra_run mir _ T _ i 3 _ o (by decide) (by decide) hT' hh ho,mode q hq]

#print axioms scan
#print axioms extra_run
#print axioms run
end ATG.PaperII.ModeRun1413
