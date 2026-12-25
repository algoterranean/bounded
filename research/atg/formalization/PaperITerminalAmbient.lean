import PaperITerminalFormula

/-! Genuine ambient first-terminal YES predicate and represented
verdict agreement for bounded-elementary hulls. The predicate
quantifies over ambient certificates, not shallow functions. -/
namespace PaperI.TerminalAmbient
open ATG.TwoSorted ATG.NonstandardArithmetic ATG.NonstandardStrings Filter
open PaperI.TerminalFormula PaperI.NativeFormula PaperI.Native
open PaperI.RankFormula PaperI.TransitionProof
noncomputable section

def nTuple {A : Type} (q b n t : A) : Nat→A :=
  fun j=>if j=0 then q else if j=1 then b else if j=2 then n else t

def sTuple {A : Type} (E W F : A) : Nat→A :=
  fun j=>if j=0 then E else if j=1 then W else F

def Record (M : Model) (E F : M.Str) (q b n t : M.Num) (W : M.Str) (v : Bool) : Prop :=
  Eval M (nTuple q b n t) (sTuple E W F) (firstRecord v)

def Verdict (M : Model) (E F : M.Str) (v : Bool) : Prop :=
  ∃ q b n t W, Record M E F q b n t W v

/-- Actual ambient YES, the existence of a genuine bounded record.
Absence of YES alone is NOT a NO history. -/
def Yes (M : Model) (E F : M.Str) : Prop := Verdict M E F true

theorem record_map {M N : Model} (e : HullEmbedding M N)
    (hc : e.WitnessClosed) (E F : M.Str) (q b n t : M.Num) (W : M.Str) (v : Bool) :
    Record M E F q b n t W v ↔
      Record N (e.str E) (e.str F) (e.num q) (e.num b) (e.num n) (e.num t) (e.str W) v := by
  unfold Record
  have hn : e.nImage (nTuple q b n t)=nTuple (e.num q) (e.num b) (e.num n) (e.num t) := by
    funext j
    by_cases h0:j=0 <;> by_cases h1:j=1 <;> by_cases h2:j=2 <;> simp [HullEmbedding.nImage,nTuple,h0,h1,h2]
  have hs : e.sImage (sTuple E W F)=sTuple (e.str E) (e.str W) (e.str F) := by
    funext j
    by_cases h0:j=0 <;> by_cases h1:j=1 <;> simp [HullEmbedding.sImage,sTuple,h0,h1]
  rw [←hn,←hs]
  exact e.bounded_absoluteness hc _ (firstRecord_scoped v) _ _

theorem verdict_upward {M N : Model} (e : HullEmbedding M N) (hc : e.WitnessClosed)
    {E F : M.Str} {v : Bool} (h : Verdict M E F v) :
    Verdict N (e.str E) (e.str F) v := by
  obtain ⟨q,b,n,t,W,h⟩ := h
  exact ⟨e.num q,e.num b,e.num n,e.num t,e.str W,(record_map e hc _ _ _ _ _ _ _ _).mp h⟩

theorem record_los (E F W : Nat→Bits) (q b n t : Nat→Nat) (v : Bool) :
    Record ambient (ofStrings E) (ofStrings F) (ofSeq q) (ofSeq b) (ofSeq n) (ofSeq t) (ofStrings W) v ↔
      ∀ᶠ i in (U : Filter Nat), Record listModel (E i) (F i) (q i) (b i) (n i) (t i) (W i) v := by
  let nr := nTuple q b n t
  let sr := sTuple E W F
  have hn : Nrep nr=nTuple (ofSeq q) (ofSeq b) (ofSeq n) (ofSeq t) := by
    funext j
    by_cases h0:j=0 <;> by_cases h1:j=1 <;> by_cases h2:j=2 <;> simp [nr,Nrep,nTuple,h0,h1,h2]
  have hs : Srep sr=sTuple (ofStrings E) (ofStrings W) (ofStrings F) := by
    funext j
    by_cases h0:j=0 <;> by_cases h1:j=1 <;> simp [sr,Srep,sTuple,h0,h1]
  unfold Record
  rw [←hn,←hs,bounded_los]
  apply Filter.eventually_congr
  apply Filter.Eventually.of_forall
  intro i
  have hni : natAt nr i=nTuple (q i) (b i) (n i) (t i) := by
    funext j
    by_cases h0:j=0 <;> by_cases h1:j=1 <;> by_cases h2:j=2 <;> simp [nr,natAt,nTuple,h0,h1,h2]
  have hsi : strAt sr i=sTuple (E i) (W i) (F i) := by
    funext j
    by_cases h0:j=0 <;> by_cases h1:j=1 <;> simp [sr,strAt,sTuple,h0,h1]
  rw [hni,hsi]
  rfl

theorem ambient_record_functional {E F W W' : ambient.Str}
    {q b n t q' b' n' t' : ambient.Num} {v v' : Bool}
    (h : Record ambient E F q b n t W v)
    (h' : Record ambient E F q' b' n' t' W' v') :
    t=t' ∧ v=v' := by
  obtain ⟨E,rfl⟩ := Quotient.exists_rep E
  obtain ⟨F,rfl⟩ := Quotient.exists_rep F
  obtain ⟨W,rfl⟩ := Quotient.exists_rep W
  obtain ⟨W',rfl⟩ := Quotient.exists_rep W'
  obtain ⟨q,rfl⟩ := Quotient.exists_rep q
  obtain ⟨b,rfl⟩ := Quotient.exists_rep b
  obtain ⟨n,rfl⟩ := Quotient.exists_rep n
  obtain ⟨t,rfl⟩ := Quotient.exists_rep t
  obtain ⟨q',rfl⟩ := Quotient.exists_rep q'
  obtain ⟨b',rfl⟩ := Quotient.exists_rep b'
  obtain ⟨n',rfl⟩ := Quotient.exists_rep n'
  obtain ⟨t',rfl⟩ := Quotient.exists_rep t'
  have h0 := (record_los E F W q b n t v).mp h
  have h1 := (record_los E F W' q' b' n' t' v').mp h'
  have hh := (h0.and h1).mono (fun i hi=>standard_firstRecord_functional hi.1 hi.2)
  exact ⟨(seq_eq t t').mpr (hh.mono fun _ h=>h.1),Filter.eventually_const.mp (hh.mono fun _ h=>h.2)⟩

theorem ambient_verdict_functional {E F : ambient.Str} {v v' : Bool}
    (h : Verdict ambient E F v) (h' : Verdict ambient E F v') : v=v' := by
  obtain ⟨q,b,n,t,W,h⟩ := h
  obtain ⟨q',b',n',t',W',h'⟩ := h'
  exact (ambient_record_functional h h').2

/-- Once the hull supplies any genuine terminal history, the ambient
YES truth bit agrees with its actual verdict. No ambient totality
or SAT absoluteness is used. -/
theorem represented_verdict_agrees {M : Model} (e : HullEmbedding M ambient)
    (hc : e.WitnessClosed) {E F : M.Str} {v : Bool}
    (h : Verdict M E F v) :
    Yes ambient (e.str E) (e.str F) ↔ v=true := by
  have ha := verdict_upward e hc h
  constructor
  · intro hy
    exact ambient_verdict_functional ha hy
  · intro he
    subst v
    exact ha

/-- Unbounded existential YES is transported by actual quotient witness
selection. It is not asserted to be a bounded or low-resource operation. -/
theorem ambient_yes_los (E F : Nat→Bits) :
    Yes ambient (ofStrings E) (ofStrings F) ↔
      ∀ᶠ i in (U : Filter Nat), Yes listModel (E i) (F i) := by
  constructor
  · rintro ⟨q,b,n,t,W,h⟩
    obtain ⟨q,rfl⟩ := Quotient.exists_rep q
    obtain ⟨b,rfl⟩ := Quotient.exists_rep b
    obtain ⟨n,rfl⟩ := Quotient.exists_rep n
    obtain ⟨t,rfl⟩ := Quotient.exists_rep t
    obtain ⟨W,rfl⟩ := Quotient.exists_rep W
    exact ((record_los E F W q b n t true).mp h).mono (fun i hi=>⟨q i,b i,n i,t i,W i,hi⟩)
  · intro h
    classical
    let Wtype := Nat×Nat×Nat×Nat×Bits
    let P (i : Nat) (x : Wtype) := Record listModel (E i) (F i) x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 true
    have hx : ∀ᶠ i in (U : Filter Nat), ∃ x : Wtype,P i x := h.mono (by
      rintro i ⟨q,b,n,t,w,hw⟩
      exact ⟨(q,b,n,t,w),hw⟩)
    let f (i : Nat) : Wtype := if hi : ∃ x : Wtype,P i x then Classical.choose hi else (0,0,0,0,[])
    have hf : ∀ᶠ i in (U : Filter Nat), P i (f i) := hx.mono (by
      intro i hi
      simp only [f,dif_pos hi]
      exact Classical.choose_spec hi)
    exact ⟨ofSeq (fun i=>(f i).1),ofSeq (fun i=>(f i).2.1),ofSeq (fun i=>(f i).2.2.1),
      ofSeq (fun i=>(f i).2.2.2.1),ofStrings (fun i=>(f i).2.2.2.2),
      (record_los E F _ _ _ _ _ true).mpr hf⟩

/-- The ambient appointment is a disjunction involving genuine terminal
YES histories, not a decision table of guessed verdicts. -/
def Selected (M : Model) (Y : M.Num→Prop) (T t : M.Num) : Prop :=
  (t=M.zero ∧ ¬Y M.zero) ∨ (t=T ∧ Y T) ∨
  (∃ u, M.add u M.one=t ∧ M.le t T ∧ Y u ∧ ¬Y t)

/-- Finite choices at standard coordinates exist for each arbitrary
actual candidate and each raw prefix-CNF family. The supplied family
is not asserted to be internally represented here. -/
theorem standard_appointment (E : Bits) (C : Nat→Bits) (T : Nat) :
    ∃ t≤T, Selected listModel (fun j=>Yes listModel E (C j)) T t := by
  obtain ⟨t,ht,h⟩ := PaperI.boundary_exists (fun j=>Yes listModel E (C j)) T
  refine ⟨t,ht,?_⟩
  rcases h with h|h|h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨t-1,by change t-1+1=t;omega,h.2.1,h.2.2⟩)

theorem appointment_contradiction {M : Model} (e : HullEmbedding M ambient) (hc : e.WitnessClosed)
    (A : M.Str) (C : M.Num→M.Str) (P : M.Num→Prop)
    (T t : M.Num)
    (hinit : P M.zero) (hmissing : ¬P T)
    (hext : ∀ u, M.le (M.add u M.one) T→P u→P (M.add u M.one))
    (hcorrect : ∀ j, M.le j T→∃ v, Verdict M A (C j) v ∧ (v=true↔P j))
    (hzero : M.le M.zero T)
    (hpred : ∀ u, M.le (M.add u M.one) T→M.le u T)
    (hsel : Selected M (fun j=>Yes ambient (e.str A) (e.str (C j))) T t) : False := by
  have ha (j : M.Num) (hj : M.le j T) :
      Yes ambient (e.str A) (e.str (C j))↔P j := by
    obtain ⟨v,hv,he⟩:=hcorrect j hj
    exact (represented_verdict_agrees e hc hv).trans he
  rcases hsel with h|h|h
  · exact h.2 ((ha M.zero hzero).mpr hinit)
  · have ht : M.le T T := (e.map_le T T).mpr (by
      obtain ⟨f,hf⟩ := Quotient.exists_rep (e.num T)
      rw [←hf]
      exact (leM_seq f f).mpr (Filter.Eventually.of_forall fun _=>le_rfl))
    exact hmissing ((ha T ht).mp h.2)
  · obtain ⟨u,he,hb,hy,hn⟩ := h
    have hbu : M.le (M.add u M.one) T := he ▸ hb
    have hp := (ha u (hpred u hbu)).mp hy
    have hp' := he ▸ hext u hbu hp
    exact hn ((ha t hb).mpr hp')

#print axioms ambient_yes_los
#print axioms standard_appointment
#print axioms appointment_contradiction
#print axioms record_map
#print axioms verdict_upward
#print axioms record_los
#print axioms ambient_record_functional
#print axioms ambient_verdict_functional
#print axioms represented_verdict_agrees
end
end PaperI.TerminalAmbient
