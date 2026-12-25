import PaperII
import PaperIIDynamicStages

/-! Connect the real three-outcome native stage compiler to the LCC
representative polarity theorem and variable fair-list prefix. Individual
generator/positive/negative checker realization and physical readiness
remain explicit actual-program contracts, not a global asserted result. -/
set_option maxHeartbeats 4000000
namespace ATG.PaperII.DynamicLCC
open PaperI.Native ATG.PaperII.DynamicStages ATG.PaperII.Loader

abbrev Word := ATG.PaperII.Word

def actualCandidate (s : Spec) (F : Word) : Option Bool :=
  if s.2.gen.key=F then
    if checkOK s.1.positive s.2.pos then some true
    else if checkOK s.1.negative s.2.neg then some false else none
  else none

theorem candidate_none (s : Spec) (F : Word) :
    actualCandidate s F=none ↔ wantContinue s F := by
  unfold actualCandidate wantContinue continues
  by_cases h:s.2.gen.key=F
  · by_cases hp:checkOK s.1.positive s.2.pos
    · simp [h,hp]
    · by_cases hn:checkOK s.1.negative s.2.neg <;> simp [h,hp,hn]
  · simp [h]

theorem lookup_cons (s : Spec) (ss : List Spec) (F : Word) (b : Bool) :
    lookup b F (s::ss)=(actualCandidate s F).getD (lookup b F ss) := by
  change stageAnswer s.1.positive s.1.negative s.2.gen s.2.pos s.2.neg F (lookup b F ss)=_
  unfold stageAnswer actualCandidate Panswer Ranswer
  by_cases h:s.2.gen.key=F
  · by_cases hp:checkOK s.1.positive s.2.pos
    · simp [h,hp]
    · by_cases hn:checkOK s.1.negative s.2.neg <;> simp [h,hp,hn]
  · simp [h]

theorem lookup_first (ss : List Spec) (F : Word) (b : Bool) :
    lookup b F ss=(firstVerdict (ss.map (fun s=>actualCandidate s F))).getD b := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    rw [lookup_cons,ih,List.map_cons]
    cases h:actualCandidate s F <;> simp [firstVerdict]

/-- Actual stage native elapsed is its own literal subroutine time if it
succeeds, otherwise it includes the actual elapsed of the shared tail. -/
def ownTime (s : Spec) (F : Word) : Nat :=
  stageTime s.1.positive s.1.negative s.2.gen s.2.pos s.2.neg F 0

theorem stage_time_split (s : Spec) (F : Word) (t : Nat) :
    stageTime s.1.positive s.1.negative s.2.gen s.2.pos s.2.neg F t =
      ownTime s F+(if actualCandidate s F=none then t else 0) := by
  unfold stageTime ownTime actualCandidate Ptime Rtime
  by_cases h:s.2.gen.key=F
  · by_cases hp:checkOK s.1.positive s.2.pos
    · simp [h,hp,stageTime,Ptime]
    · by_cases hn:checkOK s.1.negative s.2.neg <;>
        simp [h,hp,hn,stageTime,Ptime,Rtime,Nat.add_assoc]
  · simp [h,stageTime,Nat.add_assoc]

theorem first_append_hit (l r : List (Option Bool)) (b : Bool)
    (h : firstVerdict l=some b) : firstVerdict (l++r)=some b := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    cases a with
    | none => exact ih h
    | some c => exact h

/-- The first successful fixed prefix controls the entire variable-length
list, with no need to evaluate or supply actual readiness for later entries. -/
theorem prefix_time (left right : List Spec) (F : Word) (b : Bool)
    (h : firstVerdict (left.map (fun s=>actualCandidate s F))=some b) :
    listTime F (left++right)=listTime F left := by
  induction left with
  | nil => contradiction
  | cons s ss ih =>
    cases hc:actualCandidate s F with
    | none =>
      have hh : firstVerdict (ss.map (fun s=>actualCandidate s F))=some b := by
        simpa [firstVerdict,hc] using h
      simp only [List.cons_append,listTime,stage_time_split,hc]
      rw [ih hh]
    | some b' =>
      simp only [List.cons_append,listTime,stage_time_split,hc]
      simp

theorem prefix_ready (left right : List Spec) (F : Word) (T : Nat) (b : Bool)
    (h : firstVerdict (left.map (fun s=>actualCandidate s F))=some b) :
    visitedReady F T (left++right) ↔ visitedReady F T left := by
  induction left with
  | nil => contradiction
  | cons s ss ih =>
    cases hc:actualCandidate s F with
    | none =>
      have hh : firstVerdict (ss.map (fun s=>actualCandidate s F))=some b := by
        simpa [firstVerdict,hc] using h
      have hc' := (candidate_none s F).mp hc
      simp [visitedReady,hc',ih hh]
    | some b' =>
      have hc' : ¬wantContinue s F := by
        intro hh; have hh' := (candidate_none s F).mpr hh
        rw [hc] at hh'; contradiction
      simp [visitedReady,hc']

theorem prefix_lookup (left right : List Spec) (F : Word) (default b : Bool)
    (h : firstVerdict (left.map (fun s=>actualCandidate s F))=some b) :
    lookup default F (left++right)=b := by
  rw [lookup_first,List.map_append,first_append_hit _ _ _ h]
  rfl

#print axioms candidate_none
#print axioms lookup_cons
#print axioms lookup_first
#print axioms stage_time_split
#print axioms first_append_hit
#print axioms prefix_time
#print axioms prefix_ready
#print axioms prefix_lookup
end ATG.PaperII.DynamicLCC

set_option maxHeartbeats 4000000
namespace ATG.PaperII.DynamicLCC
open PaperI.Native ATG.PaperII.DynamicStages ATG.PaperII.Loader
variable {I : Type}

def rawV (F a : Word) : Bool := RawParser.verify (mark F) (mark a)

/-- These are individual native program semantics, not an assertion of
the resulting candidate-list verdict. The physical readiness theorem is
separate and supplies their actual first-terminal histories. -/
def realizes (g h : Nat→I→Word) (R : I→Word→Word→Bool)
    (stage : I→(Nat×Nat)→Spec) (i : Nat) : Prop :=
  ∀ x p, let s:=stage x p
    s.2.gen.key=g p.1 x ∧
      (s.2.gen.key=g i x→(checkOK s.1.positive s.2.pos ↔ rawV (g i x) (h p.2 x)=true)) ∧
      (s.2.gen.key=g i x→¬checkOK s.1.positive s.2.pos→
        (checkOK s.1.negative s.2.neg ↔ R x (g i x) (h p.2 x)=true))

theorem actual_candidate_link (g h : Nat→I→Word) (R : I→Word→Word→Bool)
    (stage : I→(Nat×Nat)→Spec) (i : Nat) (hs : realizes g h R stage i) (x : I) (p : Nat×Nat) :
    actualCandidate (stage x p) (g i x)=ATG.PaperII.candidate g h rawV R i p x := by
  have ⟨hg,hp,hn⟩:=hs x p
  unfold actualCandidate ATG.PaperII.candidate
  by_cases he:g p.1 x=g i x
  · have hkey : (stage x p).2.gen.key=g i x:=hg.trans he
    rw [if_pos he,if_pos hkey]
    by_cases hv:rawV (g i x) (h p.2 x)=true
    · have hh:checkOK (stage x p).1.positive (stage x p).2.pos:=(hp hkey).mpr hv
      simp [hv,hh]
    · have hh:¬checkOK (stage x p).1.positive (stage x p).2.pos:=
        fun hcheck=>hv ((hp hkey).mp hcheck)
      by_cases hr:R x (g i x) (h p.2 x)=true
      · have hneg:checkOK (stage x p).1.negative (stage x p).2.neg:=(hn hkey hh).mpr hr
        simp [hv,hh,hr,hneg]
      · have hneg:¬checkOK (stage x p).1.negative (stage x p).2.neg:=
            fun hcheck=>hr ((hn hkey hh).mp hcheck)
        simp [hv,hh,hr,hneg]
  · have hnkey:(stage x p).2.gen.key≠g i x:=by rw [hg]; exact he
    simp [he,hnkey]

theorem actual_prefix_link (g h : Nat→I→Word) (R : I→Word→Word→Bool)
    (stage : I→(Nat×Nat)→Spec) (i : Nat) (hs : realizes g h R stage i) (x : I)
    (l : List (Nat×Nat)) :
    firstVerdict ((l.map (stage x)).map (fun s=>actualCandidate s (g i x)))=
      firstVerdict (l.map (fun p=>ATG.PaperII.candidate g h rawV R i p x)) := by
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro p _
  exact actual_candidate_link g h R stage i hs x p

theorem native_fixed_prefix (U : Large I) (g h : Nat→I→Word) (R : I→Word→Word→Bool)
    (stage : I→(Nat×Nat)→Spec) (i : Nat)
    (hc : LCC U g h rawV R) (hs : realizes g h R stage i) :
    ∃ (a b : Nat) (v : Bool),
      (v=true↔Positive U g h rawV i) ∧
      ∀ l : List (Nat×Nat), (i,a)∈l → (i,b)∈l →
        U.mem (fun x=>firstVerdict ((l.map (stage x)).map
          (fun s=>actualCandidate s (g i x)))=some v) := by
  rcases lcc_finite_prefix U g h rawV R hc i with ⟨a,b,v,hv,hlist⟩
  refine ⟨a,b,v,hv,?_⟩
  intro l ha hb
  apply U.mono _ (hlist l ha hb)
  intro x hx
  rw [actual_prefix_link g h R stage i hs x l]
  exact hx

/-- Actual implementation of covered finite-prefix LCC in a variable
fair list. Code is the entire emitted list (not a substituted fixed
prefix); its actual terminal time equals that of the covered prefix.
The premises explicitly expose source semantics, physical readiness,
fair-list inclusion and ordinary clock eligibility. -/
theorem variable_native_lcc (U : Large I) (g h : Nat→I→Word) (R : I→Word→Word→Bool)
    (stage : I→(Nat×Nat)→Spec) (i : Nat) (prefixes : Nat→List (Nat×Nat))
    (full : I→List Spec) (degree : I→Nat) (default : Bool)
    (hc : LCC U g h rawV R) (hs : realizes g h R stage i)
    (hfair : ∀ a b, ∃ k, (i,a)∈prefixes k ∧ (i,b)∈prefixes k)
    (hprefix : ∀ k, U.mem (fun x => ∃ suffix,full x=(prefixes k).map (stage x)++suffix))
    (hlegal : U.mem (fun x=>allLegal (full x)))
    (hready : ∀ k, U.mem (fun x=>let ss:=(prefixes k).map (stage x)
      visitedReady (g i x) (listTime (g i x) ss) ss))
    (hclock : ∀ k,U.mem (fun x=>0<degree x ∧
      listTime (g i x) ((prefixes k).map (stage x))≤((g i x).length+2)^degree x)) :
    ∃ v : Bool, (v=true↔Positive U g h rawV i) ∧
      U.mem (fun x =>
        let ss:=full x
        let F:=g i x
        let A:=emitted default ss
        let t:=listTime F ss
        ∃ Z z W vals, Term A F (degree x) t Z vals ∧
          checkPackedTrace .decision (markedCode .decision A) (mark F) t z=true ∧
          checkPackedClock (F.length+2) t (degree x) W=true ∧
          (Z.getD t (initial .decision (some A) t)).state=(if v then A.q else A.q+1)) := by
  rcases native_fixed_prefix U g h R stage i hc hs with ⟨a,b,v,hv,hh⟩
  rcases hfair a b with ⟨k,ha,hb⟩
  refine ⟨v,hv,?_⟩
  have hhit := hh (prefixes k) ha hb
  apply U.mono _ (U.inter hhit (U.inter (hprefix k) (U.inter hlegal (U.inter (hready k) (hclock k)))))
  intro x hx
  rcases hx with ⟨hHit,⟨tail,htail⟩,hL,hRd,hD,hClk⟩
  let pre:=(prefixes k).map (stage x)
  let F:=g i x
  have htime : listTime F (full x)=listTime F pre := by
    rw [htail]
    exact prefix_time pre tail F v hHit
  have hreadyFull : visitedReady F (listTime F (full x)) (full x) := by
    rw [htime,htail]
    exact (prefix_ready pre tail F (listTime F pre) v hHit).mpr hRd
  have hlookup : lookup default F (full x)=v := by
    rw [htail]
    exact prefix_lookup pre tail F default v hHit
  obtain ⟨Z,z,W,vals,hTerm,hTrace,hClock,hLast⟩:=
    list_terminal default (full x) F hL hreadyFull (degree x) hD (by rw [htime]; exact hClk)
  refine ⟨Z,z,W,vals,hTerm,hTrace,hClock,?_⟩
  rw [hLast,hlookup]

#print axioms actual_candidate_link
#print axioms actual_prefix_link
#print axioms native_fixed_prefix
#print axioms variable_native_lcc
end ATG.PaperII.DynamicLCC
