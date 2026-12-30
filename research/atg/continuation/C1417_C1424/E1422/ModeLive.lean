import RawRewind
/-! Strict live-prefix of actual repeated raw mode source. Required for
redirecting its terminal mode bit to a cleanup continuation. -/
namespace ATG.PaperII.ModeLive1422
open PaperI.Native ATG.PaperII.Loader
open ATG.PaperII.BinaryPulse1405 (C exit)
open ATG.PaperII.PulseLive1413 (carryLen next wraps)
open ATG.PaperII.PulseArithmetic1405 (cell value)
open ATG.PaperII.RawPulseDriver1413 (code reloc offset dest)
open ATG.PaperII.ModeRun1413 (scanTime rawTime extraTime afterQ)
open ATG.PaperII.StatusStrip1308 (iterate_add)
open ATG.PaperII.PositiveNativeRecord1276.Standalone (iterate iterate_chain)
open ATG.PaperII.WidthRegister1341 (widthHeader header_true)
open ATG.PaperII.Comparator (branchCode branchCfg branch_live_id)
open ATG.PaperII.WidthBodyLink1341 (branch_chain suffix_iteration)
set_option linter.unusedSimpArgs false

theorem block_live (mir:Bool) (F:Bits) (T h i p j:Nat) (bs o:Bits) (hp:p<4) (hT:bs.length+1≤T) (hh:h≤F.length+1) (ho:o.length≤i) (hj:j<2*carryLen bs+3):
    (iterate (step .search (some (code mir)) F) (reloc p (C mir T 0 h 0 (cell bs) o)) j).state<17:=by
  rw [RawPulseDriver1413.iter_reloc mir F _ p T i j hp (RawPulseDriver1413.ready mir F T h i bs o hh ho)
    (fun k hk=>PulseLive1413.pulse_live mir F T h k bs o hT hh (by omega))]
  have hs:=PulseLive1413.pulse_live mir F T h j bs o hT hh hj
  change dest p (iterate _ _ j).state<17
  rw [RawPulseDriver1413.dest_live _ _ hs]
  unfold offset;omega

theorem scan_live (mir:Bool) (D:Bits) (q k n T i j:Nat) (bs o:Bits) (hkn:k+n≤q)
    (hT:bs.length+1≤T) (ho:o.length≤i) (hn:value bs+n<2^bs.length) (hj:j≤scanTime n bs):
    (iterate (step .search (some (code mir)) (widthHeader q++D)) (C mir T 0 (k+1) 0 (cell bs) o) j).state<17:=by
  induction n generalizing k bs j with
  | zero=>
    have he:j=0:=by simpa [scanTime] using hj
    subst j
    rw [iterate,PulseLive1413.state_of];decide
  | succ n ih=>
    by_cases hz:j=0
    · subst j;rw [iterate,PulseLive1413.state_of];decide
    · have hw:wraps bs=false:=by
        cases he:wraps bs
        · rfl
        · have h:=(PulseLive1413.wraps_exact bs).mp he;omega
      have hv:value (next bs)=value bs+1:=by rw [PulseLive1413.next_value,hw];rfl
      have hh:k+2≤(widthHeader q++D).length+1:=by simp [widthHeader];omega
      let G:=step .search (some (code mir)) (widthHeader q++D)
      have h0:iterate G (C mir T 0 (k+1) 0 (cell bs) o) 1=reloc 0 (C mir T 0 (k+2) 0 (cell bs) o):=
        RawPulseDriver1413.sched_true mir (widthHeader q++D) T (k+1) bs o (header_true D q k (by omega)) hh
      by_cases hp:j<1+(2*carryLen bs+3)
      · rw [show j=1+(j-1) by omega,iterate_add,h0]
        exact block_live mir _ T _ i 0 (j-1) bs o (by decide) hT hh ho (by omega)
      · let u:=j-(1+(2*carryLen bs+3))
        have hu:u≤scanTime n (next bs):=by rw [scanTime] at hj;dsimp [u];omega
        rw [show j=1+(2*carryLen bs+3)+u by dsimp [u];omega,iterate_add,iterate_add,h0,
          ModeRun1413.pulse_fit_return mir (widthHeader q++D) T (k+2) i bs o hT hh ho hw]
        exact ih (k+1) u (next bs) (by omega) (by rw [PulseLive1413.next_length];exact hT) (by rw [hv,PulseLive1413.next_length];omega) hu

theorem raw_live (mir:Bool) (D:Bits) (q T i j:Nat) (o:Bits) (hT:width q+1≤T) (ho:o.length≤i) (hj:j<rawTime q):
    (iterate (step .search (some (code mir)) (widthHeader q++D)) (C mir T 0 1 0 (cell (List.replicate (width q) false)) o) j).state<17:=by
  exact scan_live mir D q 0 q T i j _ o (by omega) (by simpa) ho (by simp [PulseArithmetic1405.value_all_false,ModeRun1413.q_fits]) (by unfold rawTime at hj;omega)

theorem extra_live (mir:Bool) (F:Bits) (T h i l j:Nat) (bs o:Bits) (hl:0<l) (hl3:l≤3) (hT:bs.length+1≤T) (hh:h≤F.length+1) (ho:o.length≤i) (hj:j<extraTime l bs):
    (iterate (step .search (some (code mir)) F) (reloc (4-l) (C mir T 0 h 0 (cell bs) o)) j).state<17:=by
  induction l generalizing bs j with
  | zero=>omega
  | succ l ih=>
    have hp:4-(l+1)<4:=by omega
    by_cases hjp:j<2*carryLen bs+3
    · exact block_live mir F T h i _ j bs o hp hT hh ho hjp
    · rw [extraTime] at hj
      by_cases hw:wraps bs=true
      · simp [hw] at hj;omega
      · have hf:wraps bs=false:=by cases h:wraps bs <;> simp_all
        simp [hf] at hj
        have hl':0<l:=by
          by_cases he:l=0
          · subst l;simp [extraTime] at hj;omega
          · omega
        let u:=j-(2*carryLen bs+3)
        have hu:u<extraTime l (next bs):=by dsimp [u];omega
        rw [show j=2*carryLen bs+3+u by dsimp [u];omega,iterate_add,RawPulseDriver1413.pulse_block mir F T h i _ bs o hp hT hh ho,hf]
        have hpd:dest (4-(l+1)) (exit false)=offset (4-l):=by
          have h0:3-l≠0:=by omega
          have h3:3-l<3:=by omega
          simp [dest,exit,h0,h3,offset];omega
        have he:reloc (4-(l+1)) (C mir T (exit false) h 0 (cell (next bs)) o)=reloc (4-l) (C mir T 0 h 0 (cell (next bs)) o):=by
          unfold reloc
          rw [PulseLive1413.state_of,PulseLive1413.state_of,hpd,RawPulseDriver1413.dest_live _ _ (by decide)]
          cases mir <;> rfl
        rw [he]
        exact ih u (next bs) hl' (by omega) (by rw [PulseLive1413.next_length];exact hT) hu

theorem mode_live (mir:Bool) (D:Bits) (q T i j:Nat) (o:Bits) (hT:width q+1≤T) (ho:o.length≤i) (hj:j<ModeRun1413.elapsed q):
    (iterate (step .search (some (code mir)) (widthHeader q++D)) (C mir T 0 1 0 (cell (List.replicate (width q) false)) o) j).state<17:=by
  by_cases h:j<rawTime q
  · exact raw_live mir D q T i j o hT ho h
  · let k:=j-rawTime q
    have hk:k<extraTime 3 (afterQ q):=by dsimp [k,ModeRun1413.elapsed] at *;omega
    rw [show j=rawTime q+k by dsimp [k];omega,iterate_add,ModeRun1413.raw mir D q T i o hT ho]
    have hh:q+2≤(widthHeader q++D).length+1:=by simp [widthHeader]
    exact extra_live mir _ T _ i 3 k _ o (by decide) (by decide) (by rw [ModeRun1413.afterQ_length];exact hT) hh ho hk

theorem joined_live (mir:Bool) (D:Bits) (q T i j:Nat) (o:Bits) (hT:width q+1≤T) (ho:o.length≤i)
    (hj:j<q+3+ModeRun1413.elapsed q):
    (iterate (step .search (some (RawRewind1413.joined mir)) (widthHeader q++D))
      (C mir T 0 (q+2) 0 (cell (List.replicate (width q) false)) o) j).state<18:=by
  let F:=widthHeader q++D
  let bs:=List.replicate (width q) false
  let c:=C mir T 0 (q+2) 0 (cell bs) o
  have hh:q+2≤F.length+1:=by simp [F,widthHeader]
  by_cases h:j<q+3
  · change (iterate (step .search (some (branchCode RawRewind1413.code (code mir) 0 18)) F) c j).state<18
    rw [ATG.PaperII.DispatchReaderLink1397.prefix_iter _ _ _ _ _ _ T i j RawRewind1413.legal
      (RawRewind1413.ready mir F T (q+2) i bs o hh ho) (by rw [PulseLive1413.state_of];decide)
      (fun k hk=>RawRewind1413.live mir F T (q+2) k bs o hh (by omega)),
      RawRewind1413.rewind_all mir F T (q+2) j bs o (by omega) hh]
    simp [branchCfg,ATG.PaperII.Comparator.branchDest,RawRewind1413.code,PulseLive1413.state_of]
  · let k:=j-(q+3)
    have hk:k<ModeRun1413.elapsed q:=by dsimp [k];omega
    rw [show j=q+3+k by dsimp [k];omega,iterate_add]
    have hp:=RawRewind1413.linked_prefix mir F T (q+2) i bs o hh ho
    change (iterate (step .search (some (RawRewind1413.joined mir)) F) (iterate (step .search (some (RawRewind1413.joined mir)) F) c (q+2+1)) k).state<18
    rw [hp]
    change (iterate (step .search (some (branchCode RawRewind1413.code (code mir) 0 18)) F)
      (shiftConfig RawRewind1413.code.q (C mir T 0 1 0 (cell bs) o)) k).state<18
    rw [suffix_iteration _ _ _ _ _ _ _ _ _ RawRewind1413.legal (RawPulseDriver1413.legal mir)
      (RawRewind1413.ready_driver mir F T 1 i bs o (by omega) ho)]
    have hs:=mode_live mir D q T i k o hT ho hk
    change (iterate (step .search (some (code mir)) F) (C mir T 0 1 0 (cell bs) o) k).state<17 at hs
    change 1+(iterate (step .search (some (code mir)) F) (C mir T 0 1 0 (cell bs) o) k).state<18
    omega

#print axioms joined_live
#print axioms scan_live
#print axioms extra_live
#print axioms mode_live
end ATG.PaperII.ModeLive1422
