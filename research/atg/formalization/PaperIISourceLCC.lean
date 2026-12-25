import PaperIISourcePrefixBudget
import PaperIIDynamicClock
/-! Actual coordinate source-LCC adequacy: mathematical theorem using
genuine native source routines and exact finite prefix reports. The
negative checker and fair-list/source closure conditions are explicit.
No equation identifies all abstract FP with these routines. -/
set_option maxRecDepth 10000
namespace ATG.PaperII.SourceLCC
open PaperI.Native ATG.PaperII ATG.PaperII.Loader
open ATG.PaperII.SourceModel ATG.PaperII.SourceStageAdequacy
open ATG.PaperII.SourcePrefixBudget ATG.PaperII.DynamicStages ATG.PaperII.DynamicLCC
open ATG.PaperII.FiniteFairIndices
abbrev Bits := PaperI.Native.Bits
abbrev Pair := Nat×Nat

structure NegativeFamily where
  negativeCode : Bits → Code
  legal : ∀ x,Legal .decision (negativeCode x)
  report : Bits → Bits → Nat → CheckReport
  stable : ∀ x F T S,reportShape (negativeCode x) (report x F T) (report x F S)
  coeff : Nat
  degree : Nat

def family (g h : Nat → Routine) (R : Pair → NegativeFamily) (p : Pair) : Family :=
  ⟨g p.1,h p.2,(R p).negativeCode,(R p).legal,(R p).report,(R p).stable,(R p).coeff,(R p).degree⟩

def familyList (g h : Nat → Routine) (R : Pair → NegativeFamily) (ps : List Pair) :=
  ps.map (family g h R)

def eList (g h : Nat → Routine) (R : Pair → NegativeFamily) (ps : List Pair) (x F : Bits) :=
  entries (familyList g h R ps) x F

def elected (g h : Nat → Routine) (R : Pair → NegativeFamily) (ps : List Pair) (x F : Bits) :=
  chosenTime (eList g h R ps x F) x F

def actualSpec (g h : Nat → Routine) (R : Pair → NegativeFamily) (x F : Bits) (T : Nat) (p : Pair) : Spec :=
  specOf (g p.1) (h p.2) ((R p).negativeCode x) x F T ((R p).report x F T)

theorem spec_list_exact (g h : Nat → Routine) (R : Pair → NegativeFamily) (ps : List Pair)
    (x F : Bits) (T : Nat) :
    specs (eList g h R ps x F) x F T=ps.map (actualSpec g h R x F T) := by
  unfold specs eList entries familyList
  simp only [List.map_map]
  congr 1

theorem source_realizes (g h : Nat → Routine) (R : Pair → NegativeFamily)
    (neg : Bits → Bits → Bits → Bool) (i : Nat) (T : Bits → Nat)
    (hNeg:∀ x p,value (g p.1) x=value (g i) x → rawV (value (g i) x) (value (h p.2) x)≠true → 
      (checkOK ((R p).negativeCode x) ((R p).report x (value (g i) x) (T x)) ↔
        neg x (value (g i) x) (value (h p.2) x)=true)) :
    realizes (fun j x=>value (g j) x) (fun j x=>value (h j) x) neg
      (fun x p=>actualSpec g h R x (value (g i) x) (T x) p) i := by
  intro x p
  refine ⟨rfl,fun _=>positive_exact _ _ _ _ _ _ _,?_⟩
  intro hk hn
  exact hNeg x p hk (fun hp=>hn ((positive_exact _ _ _ _ _ _ _).mpr hp))

theorem visited_prefix (l r : List Spec) (F : Bits) (b : Bool)
    (h:firstVerdict (l.map (fun s=>actualCandidate s F))=some b) :
    visitedBound F (l++r)=visitedBound F l := by
  induction l with
  | nil => contradiction
  | cons s ss ih =>
    cases hc:actualCandidate s F with
    | none =>
      have hh:firstVerdict (ss.map (fun s=>actualCandidate s F))=some b:=by
        simpa [firstVerdict,hc] using h
      have ht:wantContinue s F:=(candidate_none s F).mp hc
      simp only [List.cons_append,visitedBound,ht,if_true]
      rw [ih hh]
    | some v =>
      have ht:¬wantContinue s F:=by
        intro h
        have h':actualCandidate s F=none:=(candidate_none s F).mpr h
        rw [hc] at h'
        contradiction
      simp [visitedBound,ht]

theorem source_code_independent (g h : Nat → Routine) (R : Pair → NegativeFamily)
    (ps : List Pair) (x F F' : Bits) (T T' : Nat) (default : Bool) :
    emitted default (ps.map (actualSpec g h R x F T)) =
      emitted default (ps.map (actualSpec g h R x F' T')) := by
  apply emitted_ignores_reports
  simp only [List.map_map]
  rfl

/-- This theorem derives actual internal positive/negative terminal
history and ordinary caps for the entire variable candidate list,
given (only) actual negative-checker semantics/readiness/time,
source routines with their true polynomial clocks, a fair prefix
schedule, and the LCC polarity hypothesis. All g/h source readiness,
positive verification, time extraction and fixed-prefix budgeting
have been eliminated as independent assumptions. -/
theorem actual_source_lcc (U : Large Bits) (g h : Nat → Routine) (R : Pair → NegativeFamily)
    (neg : Bits → Bits → Bits → Bool) (i : Nat) (pairs : Bits → List Pair) (default : Bool)
    (hc:LCC U (fun j x=>value (g j) x) (fun j x=>value (h j) x) rawV neg)
    (hu:∀ K,U.mem (fun x=>K≤x.length))
    (hfair:∀ k,U.mem (fun x=>∃ tail,pairs x=squarePrefix k++tail))
    (hNeg:∀ x p T,value (g p.1) x=value (g i) x → rawV (value (g i) x) (value (h p.2) x)≠true → 
      (checkOK ((R p).negativeCode x) ((R p).report x (value (g i) x) T) ↔
        neg x (value (g i) x) (value (h p.2) x)=true))
    (hReady:∀ x p, p∈pairs x → let T:=elected g h R (pairs x) x (value (g i) x)
      value (g p.1) x=value (g i) x → rawV (value (g i) x) (value (h p.2) x)≠true → 
        ((R p).report x (value (g i) x) T).ticks≤T → 
          checkReady ((R p).negativeCode x) (value (g i) x) T ((R p).report x (value (g i) x) T))
    (hTime:∀ p x T,((R p).report x (value (g i) x) T).ticks≤
      (R p).coeff*(x.length+2)^(R p).degree) :
    ∃ v : Bool, (v=true↔Positive U (fun j x=>value (g j) x) (fun j x=>value (h j) x) rawV i) ∧
      U.mem (fun x =>
        let F:=value (g i) x
        let T:=elected g h R (pairs x) x F
        let ss:=(pairs x).map (actualSpec g h R x F T)
        let A:=emitted default ss
        let t:=listTime F ss
        ∃ Z z W vals,Term A F (x.length+2) t Z vals ∧
          checkPackedTrace .decision (markedCode .decision A) (mark F) t z=true ∧
          checkPackedClock (F.length+2) t (x.length+2) W=true ∧
          (Z.getD t (initial .decision (some A) t)).state=(if v then A.q else A.q+1)) := by
  let F:=fun x=>value (g i) x
  let T:=fun x=>elected g h R (pairs x) x (F x)
  let S:=fun x p=>actualSpec g h R x (F x) (T x) p
  let full:=fun x=>(pairs x).map (S x)
  have hs:=source_realizes g h R neg i T (fun x p=>hNeg x p (T x))
  obtain ⟨a,b,v,hv,hh⟩:=native_fixed_prefix U (fun j x=>value (g j) x)
    (fun j x=>value (h j) x) neg S i hc hs
  obtain ⟨k,ha,hb⟩:=fair_pair i a b
  let pre:=fun x=>(squarePrefix k).map (S x)
  have hhit:=hh (squarePrefix k) ha hb
  have hpre:U.mem (fun x=>∃ tail,full x=pre x++tail):=by
    apply U.mono _ (hfair k)
    intro x hx
    obtain ⟨tail,he⟩:=hx
    exact ⟨tail.map (S x),by unfold full pre; rw [he,List.map_append]⟩
  have hlegal:∀ x,allLegal (full x):=by
    intro x
    dsimp only [full,S]
    rw [←spec_list_exact g h R (pairs x) x (F x) (T x)]
    exact specs_legal _ _ _ _
  have hT:∀ x,listTime (F x) (full x)=T x:=by
    intro x
    dsimp only [full,S]
    rw [←spec_list_exact g h R (pairs x) x (F x) (T x)]
    exact chosen_time_exact _ _ _
  have hready:∀ x,visitedReady (F x) (T x) (full x):=by
    intro x
    dsimp only [full,S]
    rw [←spec_list_exact g h R (pairs x) x (F x) (T x)]
    apply chosen_ready
    intro e he
    unfold eList entries familyList at he
    rw [List.map_map] at he
    obtain ⟨p,hp,rfl⟩:=List.mem_map.mp he
    exact hReady x p hp
  let C:=listCoeff (familyList g h R (squarePrefix k)) (g i)
  let D:=listDegree (familyList g h R (squarePrefix k)) (g i)
  have hbound:∀ x,visitedBound (F x) (pre x)≤C*(x.length+2)^D := by
    intro x
    dsimp only [pre,S]
    rw [←spec_list_exact g h R (squarePrefix k) x (F x) (T x)]
    apply fixed_prefix_poly
    intro e he
    obtain ⟨p,hp,rfl⟩:=List.mem_map.mp he
    exact hTime p x (T x)
  have hpoly:U.mem (fun x=>listTime (F x) (full x)≤C*(x.length+2)^D) := by
    apply U.mono _ (U.inter hhit hpre)
    intro x hx
    obtain ⟨hit,tail,he⟩:=hx
    have hB:=actual_elapsed_bound (F x) (T x) (full x) (hlegal x) (hready x)
    have he':visitedBound (F x) (full x)=visitedBound (F x) (pre x):=by
      rw [he,visited_prefix (pre x) tail (F x) v hit]
    rw [he'] at hB
    have hC:=hbound x
    exact Nat.le_trans hB hC
  have hclock:=ATG.PaperII.DynamicClock.degree_from_poly U (fun x=>x.length+2)
    (fun x=>listTime (F x) (full x)) F
    (fun K=>U.mono (fun x hx=>by change K≤x.length+2; omega) (hu K)) ⟨C,D,hpoly⟩
  refine ⟨v,hv,?_⟩
  apply U.mono _ (U.inter hhit (U.inter hpre hclock))
  intro x hx
  obtain ⟨hit,⟨tail,he⟩,hpos,hcap⟩:=hx
  have hlookup:lookup default (F x) (full x)=v:=by
    rw [he]
    exact prefix_lookup (pre x) tail (F x) default v hit
  have hr:visitedReady (F x) (listTime (F x) (full x)) (full x):=by
    rw [hT x]
    exact hready x
  obtain ⟨Z,z,W,vals,hTerm,hTrace,hClock,hLast⟩:=
    list_terminal default (full x) (F x) (hlegal x) hr (x.length+2) hpos hcap
  refine ⟨Z,z,W,vals,hTerm,hTrace,hClock,?_⟩
  rw [hLast,hlookup]

#print axioms spec_list_exact
#print axioms source_realizes
#print axioms visited_prefix
#print axioms source_code_independent
#print axioms actual_source_lcc
end ATG.PaperII.SourceLCC
