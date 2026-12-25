import CappedTrace

namespace ATG.PrefixCompletion
open ATG.CappedTrace

inductive Status where
  | live
  | accept
  | reject
  deriving DecidableEq

/-- The old native observables used by R470. Each actual transition
appends at most one bit, never erases or changes prior bits; every
halted full configuration is frozen. These are explicit old-machine
obligations, not properties of an arbitrary prefix representation. -/
structure NativeContract {C : Type} (next : C→C)
    (status : C→Status) (output : C→List Bool) where
  appendOnly : ∀ c, ∃ bits, bits.length≤1 ∧ output (next c)=output c++bits
  freeze : ∀ c, status c≠Status.live → next c=c

/-- Two separately supplied deterministic traces on the same old
input/initial configuration agree throughout their common horizon.
No full-clock trace existence is required for this theorem. -/
theorem supplied_agree {C : Type} {initial : C} {next : C→C}
    {t H : Nat} (prefixTrace : Trace initial next t) (full : Trace initial next H) :
    ∀ i : Nat, (hi : i≤t) → (hH : i≤H) →
      prefixTrace.row ⟨i,by omega⟩ = full.row ⟨i,by omega⟩ := by
  intro i
  induction i with
  | zero =>
    intro hi hH
    exact prefixTrace.start.trans full.start.symm
  | succ i ih =>
    intro hi hH
    rw [prefixTrace.step i (by omega), full.step i (by omega),
      ih (by omega) (by omega)]

/-- The prefix output remains literally the initial segment of every
later supplied row. The additional emitted length is at most the
number of intervening original updates, including the terminal row. -/
theorem output_interval {C : Type} {initial : C} {next : C→C}
    {status : C→Status} {output : C→List Bool}
    (contract : NativeContract next status output)
    {H : Nat} (tr : Trace initial next H) (i : Nat) (hi : i≤H) :
    ∀ j : Nat, (hij : i≤j) → (hj : j≤H) →
      ∃ suffix : List Bool,
        output (tr.row ⟨j,by omega⟩)=output (tr.row ⟨i,by omega⟩)++suffix ∧
        suffix.length≤j-i := by
  intro j
  induction j with
  | zero =>
    intro hij hj
    have h : i=0 := by omega
    subst i
    exact ⟨[],by simp,by simp⟩
  | succ j ih =>
    intro hij hj
    by_cases h : i=j+1
    · subst i
      exact ⟨[],by simp,by simp⟩
    · obtain ⟨suffix,hsuf,hsize⟩ := ih (by omega) (by omega)
      obtain ⟨bits,hbits,happend⟩ := contract.appendOnly (tr.row ⟨j,by omega⟩)
      refine ⟨suffix++bits,?_,?_⟩
      · rw [tr.step j (by omega),happend,hsuf,List.append_assoc]
      · simp only [List.length_append]
        omega

/-- A genuine terminal prefix cannot change its full configuration
or its output in a later supplied continuation. -/
theorem halted_prefix_frozen {C : Type} {initial : C} {next : C→C}
    {status : C→Status} {output : C→List Bool}
    (contract : NativeContract next status output)
    {t H : Nat} (ht : t≤H)
    (prefixTrace : Trace initial next t) (full : Trace initial next H)
    (halted : status (final prefixTrace)≠Status.live) :
    final full=final prefixTrace := by
  have h := supplied_agree prefixTrace full t (by omega) ht
  have hh : status (full.row ⟨t,by omega⟩)≠Status.live := by
    rw [←h]
    exact halted
  have hf := frozen_to full (fun c => status c≠Status.live)
    contract.freeze t ht hh H ht (by omega)
  exact hf.trans h.symm

/-- Conservative completion set at the actual old stopping time.
Rejecting and expired-live states cannot succeed. An accepting halt
must already have the correct length and fixes every emitted bit.
A live prefix requires at least one further actual row, even when no
further append is needed, and enough rows for all missing bits. -/
def completion (H t M m : Nat) (mode : Status) (prefixBits candidate : List Bool) : Prop :=
  m≤M ∧
  match mode with
  | .reject => False
  | .accept =>
    prefixBits.length=m ∧ candidate=prefixBits++List.replicate (M-m) false
  | .live =>
    t<H ∧ prefixBits.length≤m ∧ max 1 (m-prefixBits.length)≤H-t ∧
      ∃ tail : List Bool, tail.length=m-prefixBits.length ∧
        candidate=prefixBits++tail++List.replicate (M-m) false

/-- Any genuine accepting full-clock trace with correct emitted length
has its padded actual output in the conservative completion envelope
of any supplied shorter prefix on the same old computation. -/
theorem success_covered {C : Type} {initial : C} {next : C→C}
    {status : C→Status} {output : C→List Bool}
    (contract : NativeContract next status output)
    {t H M m : Nat} (ht : t≤H) (hm : m≤M)
    (prefixTrace : Trace initial next t) (full : Trace initial next H)
    (accepts : status (final full)=Status.accept)
    (lengthOK : (output (final full)).length=m) :
    completion H t M m (status (final prefixTrace)) (output (final prefixTrace))
      (output (final full)++List.replicate (M-m) false) := by
  have hagree := supplied_agree prefixTrace full t (by omega) ht
  cases hs : status (final prefixTrace)
  · have hlt : t<H := by
      by_cases h : t<H
      · exact h
      · have hEq : t=H := by omega
        subst t
        have hfinal : final prefixTrace=final full := hagree
        rw [hfinal, accepts] at hs
        contradiction
    obtain ⟨tail,hout,hbudget⟩ := output_interval contract full t ht H ht (by omega)
    rw [← hagree] at hout
    change output (final full)=output (final prefixTrace)++tail at hout
    have hlength : (output (final prefixTrace)).length+tail.length=m := by
      rw [hout,List.length_append] at lengthOK
      exact lengthOK
    have hle : (output (final prefixTrace)).length≤m := by omega
    have htail : tail.length=m-(output (final prefixTrace)).length := by omega
    refine ⟨hm,hlt,hle,?_,tail,htail,?_⟩
    · omega
    · rw [hout]
  · have hhalt : status (final prefixTrace)≠Status.live := by rw [hs]; decide
    have hfreeze := halted_prefix_frozen contract ht prefixTrace full hhalt
    rw [hfreeze] at lengthOK
    exact ⟨hm,lengthOK,by rw [hfreeze]⟩
  · have hhalt : status (final prefixTrace)≠Status.live := by rw [hs]; decide
    have hfreeze := halted_prefix_frozen contract ht prefixTrace full hhalt
    rw [hfreeze,hs] at accepts
    contradiction

/-- Empty completion is a genuine no-success certificate against any
rival supplied full trace on the same input; it is not a claim that
the full trace exists or has been reconstructed. -/
theorem impossible_prefix_no_success {C : Type} {initial : C} {next : C→C}
    {status : C→Status} {output : C→List Bool}
    (contract : NativeContract next status output)
    {t H M m : Nat} (ht : t≤H) (hm : m≤M)
    (prefixTrace : Trace initial next t)
    (empty : ∀ candidate, ¬completion H t M m
      (status (final prefixTrace)) (output (final prefixTrace)) candidate)
    (full : Trace initial next H) :
    ¬(status (final full)=Status.accept ∧ (output (final full)).length=m) := by
  rintro ⟨ha,hl⟩
  exact empty _ (success_covered contract ht hm prefixTrace full ha hl)

/-- A live prefix failing the exact row/count guard has no synthetic
completion and hence no genuine successful full trace. -/
theorem live_guard_failure {C : Type} {initial : C} {next : C→C}
    {status : C→Status} {output : C→List Bool}
    (contract : NativeContract next status output)
    {t H M m : Nat} (ht : t≤H) (hm : m≤M)
    (prefixTrace : Trace initial next t)
    (live : status (final prefixTrace)=Status.live)
    (bad : ¬(t<H ∧ (output (final prefixTrace)).length≤m ∧
      max 1 (m-(output (final prefixTrace)).length)≤H-t))
    (full : Trace initial next H) :
    ¬(status (final full)=Status.accept ∧ (output (final full)).length=m) := by
  apply impossible_prefix_no_success contract ht hm prefixTrace _ full
  intro candidate h
  rw [live] at h
  exact bad ⟨h.2.1,h.2.2.1,h.2.2.2.1⟩

/-- The union of two supplied prefix observations covers every row
through the later actual stop. This statement does not assert either
guard computation or the existence of the observations. -/
theorem dual_observation_cover {C : Type} {initial : C} {next : C→C}
    {tC tR H : Nat} (hC : tC≤H) (hR : tR≤H)
    (spatial : Trace initial next tC) (chronological : Trace initial next tR)
    (full : Trace initial next H) (i : Nat) (hi : i≤max tC tR) :
    (∃ h : i≤tC, spatial.row ⟨i,by omega⟩=full.row ⟨i,by omega⟩) ∨
    (∃ h : i≤tR, chronological.row ⟨i,by omega⟩=full.row ⟨i,by omega⟩) := by
  by_cases hc : i≤tC
  · exact Or.inl ⟨hc,supplied_agree spatial full i hc (by omega)⟩
  · have hr : i≤tR := by omega
    exact Or.inr ⟨hr,supplied_agree chronological full i hr (by omega)⟩

/-- The actual successful output is covered by one of the two later-stop
completion branches; it suffices to use the later genuine observation. -/
theorem dual_completion_cover {C : Type} {initial : C} {next : C→C}
    {status : C→Status} {output : C→List Bool}
    (contract : NativeContract next status output)
    {tC tR H M m : Nat} (hC : tC≤H) (hR : tR≤H) (hm : m≤M)
    (spatial : Trace initial next tC) (chronological : Trace initial next tR)
    (full : Trace initial next H)
    (accepts : status (final full)=Status.accept)
    (lengthOK : (output (final full)).length=m) :
    let candidate := output (final full)++List.replicate (M-m) false
    (tR≤tC ∧ completion H tC M m (status (final spatial)) (output (final spatial)) candidate) ∨
    (tC≤tR ∧ completion H tR M m (status (final chronological))
      (output (final chronological)) candidate) := by
  by_cases h : tR≤tC
  · exact Or.inl ⟨h,success_covered contract hC hm spatial full accepts lengthOK⟩
  · exact Or.inr ⟨by omega,success_covered contract hR hm chronological full accepts lengthOK⟩

/-- Explicit enumeration of freely completed suffix bits. -/
def allTails : Nat→List (List Bool)
  | 0 => [[]]
  | n+1 => (allTails n).map (fun z => false::z) ++
      (allTails n).map (fun z => true::z)

theorem allTails_length (n : Nat) : (allTails n).length=2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [allTails,List.length_append,List.length_map,ih,Nat.pow_succ]
    omega

theorem allTails_mem (n : Nat) (z : List Bool) :
    z∈allTails n ↔ z.length=n := by
  induction n generalizing z with
  | zero => cases z <;> simp [allTails]
  | succ n ih =>
    constructor
    · intro hm
      rw [allTails,List.mem_append] at hm
      rcases hm with hm|hm
      · obtain ⟨tail,ht,rfl⟩ := List.mem_map.mp hm
        simp [(ih tail).mp ht]
      · obtain ⟨tail,ht,rfl⟩ := List.mem_map.mp hm
        simp [(ih tail).mp ht]
    · intro h
      cases z with
      | nil => simp at h
      | cons b z =>
        have htail : z.length=n := by simpa using h
        rw [allTails,List.mem_append]
        cases b
        · exact Or.inl (List.mem_map.mpr ⟨z,(ih z).mpr htail,rfl⟩)
        · exact Or.inr (List.mem_map.mpr ⟨z,(ih z).mpr htail,rfl⟩)

theorem allTails_nodup (n : Nat) : (allTails n).Nodup := by
  induction n with
  | zero => simp [allTails]
  | succ n ih =>
    rw [allTails,List.nodup_append]
    have map_nd (b : Bool) : ((allTails n).map (fun z => b::z)).Nodup := by
      rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
      apply (List.nodup_iff_pairwise_ne.mp ih).imp
      intro x y hn he
      exact hn (List.cons.inj he).2
    refine ⟨map_nd false,map_nd true,?_⟩
    intro a ha b hb he
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hb
    have h := (List.cons.inj he).1
    contradiction

/-- The synthetic live-prefix completion cube is an actual distinct
finite list; its tails are not claimed to be actual machine outputs. -/
def liveCandidates (M m : Nat) (prefixBits : List Bool) : List (List Bool) :=
  (allTails (m-prefixBits.length)).map
    (fun z => prefixBits++z++List.replicate (M-m) false)

theorem liveCandidates_count (M m : Nat) (prefixBits : List Bool) :
    (liveCandidates M m prefixBits).length=2^(m-prefixBits.length) := by
  simp [liveCandidates,allTails_length]

theorem liveCandidates_nodup (M m : Nat) (prefixBits : List Bool) :
    (liveCandidates M m prefixBits).Nodup := by
  rw [liveCandidates,List.nodup_iff_pairwise_ne,List.pairwise_map]
  apply (List.nodup_iff_pairwise_ne.mp (allTails_nodup _)).imp
  intro x y hn he
  exact hn (List.append_cancel_left (List.append_cancel_right he))

theorem liveCandidates_spec (H t M m : Nat) (prefixBits candidate : List Bool)
    (hm : m≤M) (hlt : t<H) (hcount : prefixBits.length≤m)
    (hclock : max 1 (m-prefixBits.length)≤H-t) :
    candidate∈liveCandidates M m prefixBits ↔
      completion H t M m Status.live prefixBits candidate := by
  constructor
  · intro h
    obtain ⟨tail,ht,rfl⟩ := List.mem_map.mp h
    exact ⟨hm,hlt,hcount,hclock,tail,(allTails_mem _ _).mp ht,rfl⟩
  · rintro ⟨_,_,_,_,tail,hlen,he⟩
    exact List.mem_map.mpr ⟨tail,(allTails_mem _ _).mpr hlen,he.symm⟩

end ATG.PrefixCompletion
#print axioms ATG.PrefixCompletion.liveCandidates_count
#print axioms ATG.PrefixCompletion.liveCandidates_spec
#print axioms ATG.PrefixCompletion.output_interval
#print axioms ATG.PrefixCompletion.success_covered
#print axioms ATG.PrefixCompletion.live_guard_failure
#print axioms ATG.PrefixCompletion.dual_completion_cover
