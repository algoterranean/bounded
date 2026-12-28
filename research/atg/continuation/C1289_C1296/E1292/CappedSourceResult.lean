import CanonicalDeadline
/-! Actual native bounded source/decision interface. The accepted source
output is optional, not a default empty certificate. Larger physical
horizons preserve genuine completed records, and an external deadline
caps any admissible decision event. -/
namespace ATG.PaperII.CappedSourceResult1292
open PaperI.Native ATG.PaperII.Loader ATG.PaperII.CanonicalDeadline1284
open ATG.PaperII.PositiveNativeRecord1276.Standalone (iterate iterate_chain firstTerminal firstTerminal_exact)

/-- Lower horizon and upper horizon have the same canonical admissible
event precisely when the upper event already fits the lower horizon.
None at the upper horizon is automatically none at the lower horizon. -/
theorem cutEvent_lower_iff (A:Code) (F:Bits) (L B d t:Nat) (hA:Legal .decision A)
    (hL:L≤B):
    cutEvent A F L d=some t ↔ cutEvent A F B d=some t ∧ t≤L:=by
  rw [cutEvent_exact _ _ _ _ _ hA,cutEvent_exact _ _ _ _ _ hA]
  constructor
  · rintro ⟨ht,W,hW⟩
    exact ⟨⟨Nat.le_trans ht hL,W,hW⟩,ht⟩
  · rintro ⟨⟨_,W,hW⟩,ht⟩
    exact ⟨ht,W,hW⟩

/-- No simulation past the genuine declared deadline can add a valid
Term at the higher horizon. The cap is mathematical; the actual
interpreter receives explicit unary min-horizon, rather than
constructing the potentially enormous uncapped power. -/
theorem cutEvent_cap (A:Code) (F:Bits) (B d:Nat) (hA:Legal .decision A):
    cutEvent A F (min B ((F.length+2)^d)) d=cutEvent A F B d:=by
  let L:=min B ((F.length+2)^d)
  change cutEvent A F L d=cutEvent A F B d
  cases he:cutEvent A F B d with
  | none=>
    cases hl:cutEvent A F L d with
    | none=>rfl
    | some t=>
      have h:cutEvent A F B d=some t:=
        ((cutEvent_lower_iff A F L B d t hA (Nat.min_le_left _ _)).mp hl).1
      rw [he] at h
      contradiction
  | some t=>
    have ⟨hB,W,hW⟩:=(cutEvent_exact A F B d t hA).mp he
    have hd:=((term_clock_exact _ _ _ _ _).mp ⟨W,hW⟩).2.2
    exact (cutEvent_lower_iff A F L B d t hA (Nat.min_le_left _ _)).mpr
      ⟨he,Nat.le_min.mpr ⟨hB,hd⟩⟩

theorem cutVerdict_cap (A:Code) (F:Bits) (B d:Nat) (hA:Legal .decision A):
    cutVerdict A F (min B ((F.length+2)^d)) d=cutVerdict A F B d:=by
  let L:=min B ((F.length+2)^d)
  change cutVerdict A F L d=cutVerdict A F B d
  cases he:cutEvent A F B d with
  | none=>
    have hl:cutEvent A F L d=none:=(cutEvent_cap A F B d hA).trans he
    simp [cutVerdict,he,hl]
  | some t=>
    have hl:cutEvent A F L d=some t:=(cutEvent_cap A F B d hA).trans he
    have el:=(cutEvent_records A F L d t hA hl).2.2
    have eb:=(cutEvent_records A F B d t hA he).2.2
    have hs:(runAt A F L L).state=(runAt A F B B).state:=el.symm.trans eb
    simp [cutVerdict,he,hl,hs]

/-! Native source half: a rejected or unfinished source is not converted
to an empty accepted witness. Actual empty accepted output is some []. -/
def sourceAt (H:Code) (x:Bits) (B i:Nat):Config:=
  iterate (step .search (some H) x) (initial .search (some H) B) i

def sourceFirst (H:Code) (x:Bits) (B:Nat):Option Nat:=
  firstTerminal (step .search (some H) x) H.q (initial .search (some H) B) B

def sourceRows (H:Code) (x:Bits) (t:Nat):List Config:=
  makeChain (step .search (some H) x) (initial .search (some H) t) t

def sourceResult (H:Code) (x:Bits) (B:Nat):Option Bits:=
  let c:=sourceAt H x B B
  if c.state=H.q then some c.output else none

theorem source_pad (H:Code) (x:Bits) (B L i:Nat)
    (hH:Legal .search H) (hL:L≤B) (hi:i≤L):
    sourceAt H x B i=pad (sourceAt H x L i) (B-L):=by
  have hp:=pad_iterate .search H x L (B-L) i (serialize_exact _ _ hH) hi
  rw [show L+(B-L)=B by omega] at hp
  exact hp

theorem source_index (H:Code) (x:Bits) (t i:Nat) (hi:i≤t):
    (sourceRows H x t).getD i (initial .search (some H) t)=sourceAt H x t i:=by
  unfold sourceRows sourceAt
  rw [makeChain_getD_at _ _ _ _ _ hi,←iterate_chain]

theorem source_stays (H:Code) (x:Bits) (B i j:Nat)
    (hi:i≤j) (ht:H.q≤(sourceAt H x B i).state):
    sourceAt H x B j=sourceAt H x B i:=by
  obtain ⟨d,rfl⟩:=Nat.exists_eq_add_of_le hi
  clear hi
  induction d with
  | zero=>simp
  | succ d ih=>
    rw [Nat.add_succ,sourceAt,iterate]
    change step .search (some H) x (sourceAt H x B (i+d))=_
    rw [ih,terminal_frozen ht]

theorem source_origin_live (H:Code) (x:Bits) (B:Nat) (hH:Legal .search H):
    (sourceAt H x B 0).state<H.q:=by
  have hn:H.rows≠[]:=by
    intro h
    have hl:=hH.2.1
    rw [h,search_scans] at hl
    simp at hl
    have hp:=hH.1
    omega
  simpa [sourceAt,iterate,initial,hn] using hH.1

theorem source_first_own (H:Code) (x:Bits) (B t:Nat)
    (hH:Legal .search H):
    sourceFirst H x B=some t ↔
      t≤B ∧ firstTerminalRows .search H x t (sourceRows H x t):=by
  have hPad (i:Nat)(hi:i≤t)(hB:t≤B):
      (sourceAt H x B i).state=(sourceAt H x t i).state:=by
    have h:=congrArg Config.state (source_pad H x B t i hH hB hi)
    exact h
  constructor
  · intro h
    obtain ⟨hB,hterm,hlive⟩:=(firstTerminal_exact
      (step .search (some H) x) H.q (initial .search (some H) B) B t).mp h
    change H.q≤(sourceAt H x B t).state at hterm
    have hpos:0<t:=by
      by_cases hn:0<t
      · exact hn
      · have ht:t=0:=by omega
        rw [ht] at hterm
        have h0:=source_origin_live H x B hH
        omega
    have hInv:=iterate_inv .search H x B t (serialize_exact _ _ hH)
    have hmax:(sourceAt H x B t).state≤H.q+1:=hInv.1
    refine ⟨hB,⟨makeChain_length _ _ _,makeChain_head _ _ _,makeChain_valid _ _ _⟩,hpos,?_,?_⟩
    · intro i hi
      rw [source_index _ _ _ _ (by omega),←hPad _ (by omega) hB]
      exact hlive i hi
    · rw [source_index _ _ _ _ (Nat.le_refl _),←hPad _ (Nat.le_refl _) hB]
      omega
  · rintro ⟨hB,hr⟩
    apply (firstTerminal_exact _ _ _ _ _).mpr
    refine ⟨hB,?_,?_⟩
    · have h:=hr.2.2.2
      rw [source_index _ _ _ _ (Nat.le_refl _),←hPad _ (Nat.le_refl _) hB] at h
      change H.q≤(sourceAt H x B t).state
      rcases h with h|h <;> omega
    · intro i hi
      have h:=hr.2.2.1 i hi
      rw [source_index _ _ _ _ (by omega),←hPad _ (by omega) hB] at h
      exact h

/-- Actual accepted output exactness under variable horizon, including
real source rows and smaller canonical tape geometry. -/
theorem sourceResult_exact (H:Code) (x a:Bits) (B:Nat) (hH:Legal .search H):
    sourceResult H x B=some a ↔
      ∃ t, t≤B ∧ firstTerminalRows .search H x t (sourceRows H x t) ∧
        ((sourceRows H x t).getD t (initial .search (some H) t)).state=H.q ∧
        ((sourceRows H x t).getD t (initial .search (some H) t)).output=a:=by
  constructor
  · intro h
    change (if (sourceAt H x B B).state=H.q then some (sourceAt H x B B).output else none)=some a at h
    split at h
    next hs=>
      have ha: (sourceAt H x B B).output=a:=Option.some.inj h
      obtain ⟨t,ht⟩:=firstTerminal_exists (step .search (some H) x) H.q
        (initial .search (some H) B) B (show H.q≤(sourceAt H x B B).state by omega)
      have ⟨hB,hrows⟩:=(source_first_own H x B t hH).mp ht
      have htend: H.q≤(sourceAt H x B t).state:=
        ((firstTerminal_exact _ _ _ _ _).mp ht).2.1
      have hstay:=source_stays H x B t B hB htend
      have hpad:=source_pad H x B t t hH hB (Nat.le_refl _)
      have heq:sourceAt H x B B=pad (sourceAt H x t t) (B-t):=hstay.trans hpad
      refine ⟨t,hB,hrows,?_,?_⟩
      · rw [source_index _ _ _ _ (Nat.le_refl _)]
        exact (congrArg Config.state heq).symm.trans hs
      · rw [source_index _ _ _ _ (Nat.le_refl _)]
        exact (congrArg Config.output heq).symm.trans ha
    next _=>contradiction
  · rintro ⟨t,hB,hrows,hstate,hout⟩
    have hfirst:sourceFirst H x B=some t:=(source_first_own H x B t hH).mpr ⟨hB,hrows⟩
    have htend:H.q≤(sourceAt H x B t).state:=
      ((firstTerminal_exact (step .search (some H) x) H.q (initial .search (some H) B) B t).mp hfirst).2.1
    have heq:sourceAt H x B B=pad (sourceAt H x t t) (B-t):=
      (source_stays H x B t B hB htend).trans (source_pad H x B t t hH hB (Nat.le_refl _))
    rw [source_index _ _ _ _ (Nat.le_refl _)] at hstate hout
    have hs:(sourceAt H x B B).state=H.q:=(congrArg Config.state heq).trans hstate
    have ho:(sourceAt H x B B).output=a:=(congrArg Config.output heq).trans hout
    simp [sourceResult,hs,ho]

theorem sourceResult_persists (H:Code) (x a:Bits) (L B:Nat) (hH:Legal .search H)
    (hLB:L≤B) (h:sourceResult H x L=some a):sourceResult H x B=some a:=by
  obtain ⟨t,ht,hr,hstate,hout⟩:=(sourceResult_exact H x a L hH).mp h
  exact (sourceResult_exact H x a B hH).mpr ⟨t,Nat.le_trans ht hLB,hr,hstate,hout⟩

/-- Candidate-dependent verifier can see only a physically generated
accepted source word, never a default produced from NO or timeout.
This is an exact semantic interface, not a fresh native implementation
of the arbitrary verifier map. -/
def acceptedCandidate (H:Code) (x:Bits) (B:Nat) (verify:Bits→Bool):Option Bool :=
  (sourceResult H x B).map verify

theorem acceptedCandidate_exact (H:Code) (x:Bits) (B:Nat) (verify:Bits→Bool)
    (b:Bool) (hH:Legal .search H):
    acceptedCandidate H x B verify=some b ↔
      ∃ a t, t≤B ∧ firstTerminalRows .search H x t (sourceRows H x t) ∧
        ((sourceRows H x t).getD t (initial .search (some H) t)).state=H.q ∧
        ((sourceRows H x t).getD t (initial .search (some H) t)).output=a ∧ verify a=b:=by
  unfold acceptedCandidate
  constructor
  · intro h
    cases he:sourceResult H x B with
    | none=>rw [he] at h; contradiction
    | some a=>
      obtain ⟨t,ht,hrows,hstate,hout⟩:=(sourceResult_exact H x a B hH).mp he
      rw [he] at h
      exact ⟨a,t,ht,hrows,hstate,hout,Option.some.inj h⟩
  · rintro ⟨a,t,ht,hrows,hstate,hout,hv⟩
    have he:sourceResult H x B=some a:=(sourceResult_exact H x a B hH).mpr
      ⟨t,ht,hrows,hstate,hout⟩
    simp [he,hv]


/-- Use the actual capped recurrence, including the special zero-cap
branch. Iteration never constructs the uncapped power, and the
computed time bound never exceeds the supplied physical horizon. -/
def capHorizon (F:Bits) (B d:Nat):Nat:=
  if B=0 then 0 else PaperI.capped (F.length+2) B d

theorem capHorizon_exact (F:Bits) (B d:Nat):
    capHorizon F B d=min B ((F.length+2)^d):=by
  unfold capHorizon
  by_cases h:B=0
  · simp [h]
  · rw [if_neg h,PaperI.capped_eq _ _ _ (by omega) (by omega)]

theorem cutVerdict_recurrence (A:Code) (F:Bits) (B d:Nat) (hA:Legal .decision A):
    cutVerdict A F (capHorizon F B d) d=cutVerdict A F B d:=by
  rw [capHorizon_exact]
  exact cutVerdict_cap A F B d hA

theorem capHorizon_le (F:Bits) (B d:Nat):capHorizon F B d≤B:=by
  rw [capHorizon_exact]
  exact Nat.min_le_left _ _

def simpleSearch (q dest bit:Nat):Code :=
  ⟨q,((List.range q).map (fun i=>List.replicate 36
    ⟨if i+1<q then i+1 else dest,[0,0,1,1,1,bit]⟩)).flatten⟩

theorem simpleSearch_legal (q dest bit:Nat) (hq:0<q) (hd:dest≤q+1) (hb:bit<3):
    Legal .search (simpleSearch q dest bit):=by
  refine ⟨hq,?_,?_⟩
  · let f:=fun i=>List.replicate 36
        (⟨if i+1<q then i+1 else dest,[0,0,1,1,1,bit]⟩:Row)
    have hlen (xs:List Nat): (xs.map f).flatten.length=xs.length*36:=by
      induction xs with
      | nil=>rfl
      | cons i xs ih=>
        simp only [List.map_cons,List.flatten_cons,List.length_append,List.length_cons,ih]
        change 36+xs.length*36=(xs.length+1)*36
        omega
    change ((List.range q).map f).flatten.length=q*36
    rw [hlen,List.length_range]
  · intro r hr
    rcases List.mem_flatten.mp hr with ⟨rs,hrs,hr'⟩
    rcases List.mem_map.mp hrs with ⟨i,hi,rfl⟩
    have he: r=⟨if i+1<q then i+1 else dest,[0,0,1,1,1,bit]⟩:=(List.mem_replicate.mp hr').2
    subst r
    apply (rowOK_iff _ _ _).mpr
    refine ⟨?_,by rfl,?_⟩
    · change (if i+1<q then i+1 else dest)≤q+1
      split <;> omega
    · change ∀ a∈[0,0,1,1,1,bit],a<3
      simp [hb]

-- The actual search row writes one true bit per tick or no bit if bit=0.
-- In particular even a rejecting source can write a satisfying-looking word.
#eval sourceResult (simpleSearch 2 2 2) [false,true] 2
#eval sourceResult (simpleSearch 2 3 2) [false,true] 2
#eval sourceResult (simpleSearch 2 2 2) [false,true] 1
#eval sourceResult (simpleSearch 1 1 0) [] 3
#eval sourceResult (simpleSearch 2 2 2) [false,true] 8
#eval acceptedCandidate (simpleSearch 2 3 2) [] 2 (fun _=>true)
#eval acceptedCandidate (simpleSearch 1 1 0) [] 3 (fun a=>a.isEmpty)
#eval capHorizon [] 5 0
#eval capHorizon [] 0 0
#eval capHorizon [] 5 1000
example:sourceResult (simpleSearch 2 2 2) [false,true] 2=some [true,true]:=by native_decide
example:sourceResult (simpleSearch 2 3 2) [false,true] 2=none:=by native_decide
example:sourceResult (simpleSearch 2 2 2) [false,true] 1=none:=by native_decide
example:sourceResult (simpleSearch 1 1 0) [] 3=some []:=by native_decide
example:sourceResult (simpleSearch 2 2 2) [false,true] 8=some [true,true]:=by native_decide
example:acceptedCandidate (simpleSearch 2 3 2) [] 2 (fun _=>true)=none:=by native_decide
example:acceptedCandidate (simpleSearch 1 1 0) [] 3 (fun a=>a.isEmpty)=some true:=by native_decide
example:capHorizon [] 5 0=1:=by native_decide
example:capHorizon [] 0 0=0:=by native_decide
example:capHorizon [] 5 1000=5:=by native_decide

#print axioms capHorizon_exact
#print axioms cutVerdict_recurrence
#print axioms simpleSearch_legal

#print axioms cutEvent_lower_iff
#print axioms cutEvent_cap
#print axioms cutVerdict_cap
#print axioms source_pad
#print axioms source_first_own
#print axioms sourceResult_exact
#print axioms sourceResult_persists
#print axioms acceptedCandidate_exact

end ATG.PaperII.CappedSourceResult1292
