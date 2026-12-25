import PaperIICanonicalTimeNative
set_option maxHeartbeats 1800000
namespace ATG.PaperII.CanonicalTimeNative
open PaperI.Native PCMKernelClosure PCMTraceDims PCMTraceFirstState PCMTraceStateAt
open CanonicalRecords SourceModel FairProducer
open Loader (Legal)

/-- Every terminal source configuration is frozen at all subsequent
steps, including a rejecting terminal. -/
theorem terminal_later (k:Kind) (A:Code) (F:Word) (c:Config) (i j:Nat)
    (hi:i≤j) (ht:A.q≤(iterate (step k (some A) F) c i).state) :
    (iterate (step k (some A) F) c j).state=(iterate (step k (some A) F) c i).state := by
  obtain ⟨d,rfl⟩:=Nat.exists_eq_add_of_le hi
  clear hi
  induction d with
  | zero=>simp
  | succ d ih=>
    rw [Nat.add_succ,iterate]
    have hs:A.q≤(iterate (step k (some A) F) c (i+d)).state:=by rwa [ih]
    rw [terminal_frozen hs,ih]

theorem filter_prefix (n t:Nat) (h:t≤n) :
    (List.range n).filter (fun j=>decide (j<t))=List.range t := by
  obtain ⟨d,rfl⟩:=Nat.exists_eq_add_of_le h
  clear h
  induction d with
  | zero=>
    simp only [Nat.add_zero]
    exact List.filter_eq_self.mpr (fun j hj=>decide_eq_true (List.mem_range.mp hj))
  | succ d ih=>
    rw [Nat.add_succ,List.range_succ,List.filter_append,ih]
    simp

theorem count_prefix (n t:Nat) (h:t≤n) :
    PCMFlagsFull.countTrue ((List.range n).map (fun j=>asBit (decide (j<t))))=
      List.replicate t true := by
  unfold PCMFlagsFull.countTrue
  rw [List.filter_map,List.length_map]
  have he : ((fun x : Word=>x==[true]) ∘ fun j:Nat=>asBit (decide (j<t)))=
      (fun j=>decide (j<t)) := by
    funext j
    by_cases hj:j<t <;> simp [Function.comp_def,asBit,hj]
  rw [he,filter_prefix n t h,List.length_range]

/-- On the actual canonical chronological trace through the provided
horizon, the native extracted number equals the mathematical first
terminal, with exactly the same default 0 on timeout. -/
theorem timeWord_exact (A:Code) (F:Word) (B:Nat) (hA:Legal .decision A):
    timeWord .decision (data A.q F B (traceWord A F B) 0)=
      List.replicate (boundedTime A F B) true := by
  let G:=step .decision (some A) F
  let c:=initial .decision (some A) B
  let w:=data A.q F B (traceWord A F B) 0
  change timeWord .decision w=_
  by_cases hstop:A.q≤(iterate G c B).state
  · obtain ⟨t,ht⟩:=firstTerminal_exists G A.q c B hstop
    obtain ⟨hB,hterm,hlive⟩:=(firstTerminal_exact G A.q c B t).mp ht
    have hpos:0<B:=by
      by_contra hn
      have h0:B=0:=by omega
      have hq:=hA.1
      dsimp [G,c] at hstop
      rw [h0,iterate] at hstop
      have hr:A.rows≠[]:=by
        intro he
        have hlen:=hA.2.1
        simp [he,scans] at hlen
        omega
      simp [initial,hr] at hstop
      omega
    have htword:terminalAt .decision false (lastInput w)=true:=
      (terminal_canonical A F B hA).mpr hstop
    unfold timeWord boundedTime
    change (if terminalAt .decision false (lastInput w) then PCMFlagsFull.tally (flags .decision w) else []) =
      List.replicate ((firstTerminal G A.q c B).getD 0) true
    rw [htword,ht]
    simp only [ite_true,Option.getD_some]
    change PCMFlagsFull.tally (flags .decision w)=List.replicate t true
    rw [show flags .decision w= _ from flags_exact .decision A.q F B _ 0 hpos,PCMFlagsFull.tally_encoded]
    have he: (List.range B).map (fun j=>asBit (liveAt .decision (data A.q F B (traceWord A F B) j)))=
        (List.range B).map (fun j=>asBit (decide (j<t))) := by
      apply List.map_congr_left
      intro j hj
      have hj':j≤B:=by have:=List.mem_range.mp hj;omega
      have hh:=live_canonical A F B j hA hj'
      by_cases h:j<t
      · have hb:liveAt .decision (data A.q F B (traceWord A F B) j)=true:=hh.mpr (hlive j h)
        simp [hb,h]
      · have hle:t≤j:=by omega
        have he:=terminal_later .decision A F c t j hle hterm
        have hn:liveAt .decision (data A.q F B (traceWord A F B) j)=false:=by
          cases hb:liveAt .decision (data A.q F B (traceWord A F B) j)
          · rfl
          · have hh':(iterate G c j).state<A.q:=hh.mp hb
            change (iterate G c j).state<A.q at hh'
            change (iterate G c j).state=(iterate G c t).state at he
            rw [he] at hh'
            omega
        simp [hn,h]
    rw [he,count_prefix B t hB]
  · have htword:terminalAt .decision false (lastInput w)=false:=by
      cases he:terminalAt .decision false (lastInput w)
      · rfl
      · exact False.elim (hstop ((terminal_canonical A F B hA).mp he))
    have hnone:firstTerminal G A.q c B=none:=by
      cases h:firstTerminal G A.q c B with
      | none=>rfl
      | some t=>
        obtain ⟨hB,ht,_⟩:=(firstTerminal_exact G A.q c B t).mp h
        exact False.elim (hstop (by rw [terminal_later .decision A F c t B hB ht];exact ht))
    unfold timeWord boundedTime
    change (if terminalAt .decision false (lastInput w) then PCMFlagsFull.tally (flags .decision w) else [])=
      List.replicate ((firstTerminal G A.q c B).getD 0) true
    rw [htword,hnone]
    rfl

#print axioms terminal_later
#print axioms filter_prefix
#print axioms count_prefix
#print axioms timeWord_exact
end ATG.PaperII.CanonicalTimeNative
