import PaperIISourceStageAdequacy
/-! Fixed standard candidate-prefix resource envelope and source-model
realization. All arithmetic here is on actual source outputs and least
terminal times, not guessed per-candidate results. -/
set_option maxRecDepth 10000
namespace ATG.PaperII.SourcePrefixBudget
open PaperI.Native ATG.PaperII.Loader ATG.PaperII.SourceModel
open ATG.PaperII.DynamicStages ATG.PaperII.DynamicLCC ATG.PaperII.SourceStageAdequacy
abbrev Bits := PaperI.Native.Bits

def crude (s : Spec) : Nat :=
  7*s.2.gen.ticks+10+(5*s.2.pos.ticks+6)+(5*s.2.neg.ticks+6)

theorem crude_stage (s : Spec) (F : Bits) : stageBound s F≤crude s := by
  unfold stageBound crude
  split
  · split <;> omega
  · omega

theorem crude_list (ss : List Spec) (F : Bits) :
    visitedBound F ss≤1+(ss.map crude).sum := by
  induction ss with
  | nil => exact Nat.le_refl _
  | cons s ss ih =>
    have h:=crude_stage s F
    simp only [visitedBound,List.map_cons,List.sum_cons]
    split <;> omega

theorem source_crude (g h : Routine) (R : Code) (x F : Bits) (T : Nat) (r : CheckReport) :
    crude (specOf g h R x F T r)≤
      28*firstTime g x+20*firstTime h x+15*F.length+5*r.ticks+131 := by
  have hg:=generator_ticks g h R x F T r
  have hp:=positive_ticks g h R x F T r
  unfold crude
  rw [hg]
  change 7*(4*firstTime g x+7)+10+(5*(specOf g h R x F T r).2.pos.ticks+6)+(5*r.ticks+6)≤_
  omega

/-- Fixed source families: variable negative code/report data may depend
on x and F. Their actual horizon-stable report and time bound are
explicit negative-R hypotheses, not assumptions about g/h. -/
structure Family where
  g : Routine
  h : Routine
  negativeCode : Bits→Code
  negativeLegal : ∀ x,Legal .decision (negativeCode x)
  negativeReport : Bits→Bits→Nat→CheckReport
  stable : ∀ x F T S,reportShape (negativeCode x) (negativeReport x F T) (negativeReport x F S)
  coeff : Nat
  degree : Nat

def fEntry (e : Family) (x F : Bits) : Entry :=
  ⟨e.g,e.h,e.negativeCode x,e.negativeLegal x,e.negativeReport x F,e.stable x F⟩

def entries (fs : List Family) (x F : Bits) : List Entry := fs.map (fun e=>fEntry e x F)

def coeff (e : Family) (query : Routine) : Nat :=
  28*e.g.coeff+20*e.h.coeff+15*query.coeff+5*e.coeff+131
def degree (e : Family) (query : Routine) : Nat :=
  max (max e.g.degree e.h.degree) (max query.degree e.degree)

/-- Each fixed source-family entry's bound uses only true source clock
coefficients and the represented query bound, plus the negative routine's
declared time budget. There is no uniform bound across unbounded indices. -/
theorem family_crude (e : Family) (query : Routine) (x : Bits) (T : Nat)
    (hn:(e.negativeReport x (value query x) T).ticks≤e.coeff*(x.length+2)^e.degree) :
    crude (entrySpec (fEntry e x (value query x)) x (value query x) T)≤
      coeff e query*(x.length+2)^degree e query := by
  let m:=x.length+2
  let D:=degree e query
  have hm:1≤m:=by simp [m]
  have hgD:e.g.degree≤D:=Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
  have hhD:e.h.degree≤D:=Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)
  have hqD:query.degree≤D:=Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  have hnD:e.degree≤D:=Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
  have hg:firstTime e.g x≤e.g.coeff*m^D :=
    Nat.le_trans (firstTime_spec e.g x).1 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hm hgD))
  have hh:firstTime e.h x≤e.h.coeff*m^D :=
    Nat.le_trans (firstTime_spec e.h x).1 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hm hhD))
  have hq:(value query x).length≤query.coeff*m^D :=
    Nat.le_trans (value_length query x) (Nat.le_trans (firstTime_spec query x).1
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hm hqD)))
  have hN:(e.negativeReport x (value query x) T).ticks≤e.coeff*m^D :=
    Nat.le_trans hn (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hm hnD))
  have hpow:1≤m^D:=Nat.one_le_pow D m hm
  have h:=source_crude e.g e.h (e.negativeCode x) x (value query x) T (e.negativeReport x (value query x) T)
  change crude (entrySpec (fEntry e x (value query x)) x (value query x) T)≤
    28*firstTime e.g x+20*firstTime e.h x+15*(value query x).length+
      5*(e.negativeReport x (value query x) T).ticks+131 at h
  change crude _≤coeff e query*m^D
  unfold coeff
  simp only [Nat.add_mul,Nat.mul_assoc] at *
  omega

def listCoeff (fs : List Family) (query : Routine) :=
  1+(fs.map (fun e=>coeff e query)).sum
def listDegree (fs : List Family) (query : Routine) :=
  fs.foldl (fun n e=>max n (degree e query)) 0

theorem list_degree_bound (fs : List Family) (query : Routine) (e : Family) (he:e∈fs) :
    degree e query≤listDegree fs query :=
  ATG.PaperII.Selector.foldMax_ge_mem (fun e=>degree e query) fs 0 he

theorem list_crude_poly (fs : List Family) (query : Routine) (x : Bits) (T D : Nat)
    (hn:∀ e∈fs,(e.negativeReport x (value query x) T).ticks≤e.coeff*(x.length+2)^e.degree)
    (hD:∀ e∈fs,degree e query≤D) :
    ((specs (entries fs x (value query x)) x (value query x) T).map crude).sum
      ≤(fs.map (fun e=>coeff e query)).sum*(x.length+2)^D := by
  induction fs with
  | nil => simp [entries,specs]
  | cons e fs ih =>
    have h1:=family_crude e query x T (hn e (by simp))
    have h2:=ih (fun a ha=>hn a (by simp [ha])) (fun a ha=>hD a (by simp [ha]))
    have hpow:(x.length+2)^degree e query≤(x.length+2)^D :=
      Nat.pow_le_pow_right (by omega) (hD e (by simp))
    have h3:=Nat.le_trans h1 (Nat.mul_le_mul_left (coeff e query) hpow)
    unfold entries specs at *
    simp only [List.map_cons,List.sum_cons,Nat.add_mul] at *
    exact Nat.add_le_add h3 h2

theorem fixed_prefix_poly (fs : List Family) (query : Routine) (x : Bits) (T : Nat)
    (hn:∀ e∈fs,(e.negativeReport x (value query x) T).ticks≤e.coeff*(x.length+2)^e.degree) :
    visitedBound (value query x) (specs (entries fs x (value query x)) x (value query x) T)≤
      listCoeff fs query*(x.length+2)^listDegree fs query := by
  have h1:=crude_list (specs (entries fs x (value query x)) x (value query x) T) (value query x)
  have h2:=list_crude_poly fs query x T (listDegree fs query) hn
    (fun e he=>list_degree_bound fs query e he)
  have hpow:1≤(x.length+2)^listDegree fs query:=Nat.one_le_pow _ _ (by omega)
  unfold listCoeff
  rw [Nat.add_mul,Nat.one_mul]
  omega

/-- At its actual elected trace horizon, the complete finite candidate
prefix has verified native total elapsed bounded by its own fixed
polynomial, if the remaining actual negative routine's readiness and
time bounds hold. This directly supplies the fixed-prefix budget used
by the ordinary-clock theorem. -/
theorem elected_prefix_poly (fs : List Family) (query : Routine) (x : Bits)
    (hR:∀ e∈fs, let T:=chosenTime (entries fs x (value query x)) x (value query x)
      value e.g x=value query x→rawV (value query x) (value e.h x)≠true→
      (e.negativeReport x (value query x) T).ticks≤T→
      checkReady (e.negativeCode x) (value query x) T (e.negativeReport x (value query x) T))
    (hn:∀ e∈fs, let T:=chosenTime (entries fs x (value query x)) x (value query x)
      (e.negativeReport x (value query x) T).ticks≤e.coeff*(x.length+2)^e.degree) :
    chosenTime (entries fs x (value query x)) x (value query x)≤
      listCoeff fs query*(x.length+2)^listDegree fs query := by
  let es:=entries fs x (value query x)
  let F:=value query x
  let T:=chosenTime es x F
  have hready:visitedReady F T (specs es x F T):=by
    apply chosen_ready
    intro e he
    obtain ⟨a,ha,rfl⟩:=List.mem_map.mp he
    exact hR a ha
  have hb:=fixed_prefix_poly fs query x T hn
  have hh:=actual_elapsed_bound F T (specs es x F T) (specs_legal es x F T) hready
  rw [chosen_time_exact es x F] at hh
  exact Nat.le_trans hh hb

#print axioms crude_stage
#print axioms crude_list
#print axioms source_crude
#print axioms family_crude
#print axioms list_degree_bound
#print axioms list_crude_poly
#print axioms fixed_prefix_poly
#print axioms elected_prefix_poly
end ATG.PaperII.SourcePrefixBudget
