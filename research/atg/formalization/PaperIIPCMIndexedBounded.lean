import PaperIIPCMIndexedPrefix
/-! Indexed-negative analogue of the existing actual bounded source proof. The only change is the first-hit proof; the full emitted code, actual finite-prefix time and native packed first-terminal witness are unchanged. -/
set_option maxRecDepth 10000
namespace ATG.PaperII.PCMIndexedBounded
open PaperI.Native ATG.PaperII ATG.PaperII.Loader
open ATG.PaperII.SourceModel ATG.PaperII.SourceStageAdequacy
open ATG.PaperII.SourcePrefixBudget ATG.PaperII.DynamicStages ATG.PaperII.DynamicLCC
open ATG.PaperII.FiniteFairIndices ATG.PaperII.SourceLCC
open ATG.PaperII.SourceCodeBudget ATG.PaperII.CanonicalRecords ATG.PaperII.CanonicalBounded
open PCMIndexedPrefix
abbrev Bits := PaperI.Native.Bits
abbrev Pair := Nat×Nat
theorem indexed_bounded_source_lcc (U : Large Bits) (g h : Nat → Routine) (R : Pair → NegativeFamily)
    (neg : Nat→Bits → Bits → Bits → Bool) (i : Nat) (pairs : Bits → List Pair) (default : Bool)
    (hc:IndexedLCC U (fun j x=>value (g j) x) (fun j x=>value (h j) x) neg)
    (hu:∀ K,U.mem (fun x=>K≤x.length))
    (hfair:∀ k,U.mem (fun x=>∃ tail,pairs x=squarePrefix k++tail))
    (hNeg:∀ x p T,value (g p.1) x=value (g i) x → rawV (value (g i) x) (value (h p.2) x)≠true → 
      (checkOK ((R p).negativeCode x) ((R p).report x (value (g i) x) T) ↔
        neg p.2 x (value (g i) x) (value (h p.2) x)=true))
    (hReady:∀ x p, p∈pairs x → let T:=elected g h R (pairs x) x (value (g i) x)
      value (g p.1) x=value (g i) x → rawV (value (g i) x) (value (h p.2) x)≠true → 
        ((R p).report x (value (g i) x) T).ticks≤T → 
          checkReady ((R p).negativeCode x) (value (g i) x) T ((R p).report x (value (g i) x) T))
    (hTime:∀ p x T,((R p).report x (value (g i) x) T).ticks≤
      (R p).coeff*(x.length+2)^(R p).degree) :
    ∃ (C D : Nat) (v : Bool), (v=true↔Positive U (fun j x=>value (g j) x) (fun j x=>value (h j) x) rawV i) ∧
      U.mem (fun x =>
        let F:=value (g i) x
        let T:=elected g h R (pairs x) x F
        let ss:=(pairs x).map (actualSpec g h R x F T)
        let A:=sourceCode g h R (pairs x) x default
        let t:=listTime F ss
        t≤C*(x.length+2)^D ∧ ∃ Z z W vals,Term A F (x.length+2) t Z vals ∧
          checkPackedTrace .decision (markedCode .decision A) (mark F) t z=true ∧
          checkPackedClock (F.length+2) t (x.length+2) W=true ∧
          (Z.getD t (initial .decision (some A) t)).state=(if v then A.q else A.q+1)) := by
  let F:=fun x=>value (g i) x
  let T:=fun x=>elected g h R (pairs x) x (F x)
  let S:=fun x p=>actualSpec g h R x (F x) (T x) p
  let full:=fun x=>(pairs x).map (S x)
  have hs:=indexed_source_realizes g h R neg i T (fun x p=>hNeg x p (T x))
  obtain ⟨a,b,v,hv,hh⟩:=indexed_prefix U (fun j x=>value (g j) x)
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
  refine ⟨C,D,v,hv,?_⟩
  apply U.mono _ (U.inter hhit (U.inter hpre (U.inter hclock hpoly)))
  intro x hx
  obtain ⟨hit,⟨tail,he⟩,⟨hpos,hcap⟩,hp⟩:=hx
  have hlookup:lookup default (F x) (full x)=v:=by
    rw [he]
    exact prefix_lookup (pre x) tail (F x) default v hit
  have hr:visitedReady (F x) (listTime (F x) (full x)) (full x):=by
    rw [hT x]
    exact hready x
  obtain ⟨Z,z,W,vals,hTerm,hTrace,hClock,hLast⟩:=
    list_terminal default (full x) (F x) (hlegal x) hr (x.length+2) hpos hcap
  have hA:sourceCode g h R (pairs x) x default=emitted default (full x):=source_code_exact g h R _ _ _ _ _
  change listTime (F x) (full x)≤C*(x.length+2)^D ∧ _
  rw [hA]
  refine ⟨hp,Z,z,W,vals,hTerm,hTrace,hClock,?_⟩
  rw [hLast,hlookup]

#print axioms indexed_bounded_source_lcc
end ATG.PaperII.PCMIndexedBounded
