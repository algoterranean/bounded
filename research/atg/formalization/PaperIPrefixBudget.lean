import PaperIPrefixCNF
set_option linter.unusedSimpArgs false
namespace PaperI.PrefixBudget
open ATG.TwoSorted ATG.PaperII PaperI.PrefixCNF PaperI.NativeFormula PaperI.TransitionProof

def termDegree : NTerm→Nat
  | .zero|.one|.var _|.length _=>1
  | .add a b=>max (termDegree a) (termDegree b)+1
  | .mul a b=>termDegree a+termDegree b

theorem termDegree_pos (t : NTerm) : 1≤termDegree t := by
  induction t <;> simp_all [termDegree] <;> omega

theorem pow_mono {S a b : Nat} (hS : 1≤S) (h : a≤b) : S^a≤S^b :=
  Nat.pow_le_pow_right hS h

theorem pow_plus_one {S e : Nat} (hS : 2≤S) : S^e+1≤S^(e+1) := by
  have hp : 1≤S^e := Nat.pow_pos (by omega)
  rw [Nat.pow_succ]
  have h := Nat.mul_le_mul_left (S^e) hS
  rw [Nat.mul_two] at h
  omega

theorem pow_sum_le {S a b : Nat} (hS : 2≤S) : S^a+S^b≤S^(max a b+1) := by
  have ha := pow_mono (S:=S) (by omega : 1≤S) (Nat.le_max_left a b)
  have hb := pow_mono (S:=S) (by omega : 1≤S) (Nat.le_max_right a b)
  rw [Nat.pow_succ]
  have h := Nat.mul_le_mul_left (S^(max a b)) hS
  rw [Nat.mul_two] at h
  omega

theorem term_degree_bound (S : Nat) (hS : 2≤S)
    (ν : NEnv listModel) (σ : SEnv listModel)
    (hν : ∀ j,(show Nat from ν j)≤S) (hσ : ∀ j,(show Word from σ j).length≤S)
    (t : NTerm) : (show Nat from evalTerm listModel ν σ t)≤S^termDegree t := by
  induction t with
  | var j => simpa [evalTerm,termDegree] using hν j
  | zero => simp [evalTerm,termDegree,listModel]
  | one => simp [evalTerm,termDegree,listModel];omega
  | length j => simpa [evalTerm,termDegree,listModel] using hσ j
  | add a b ha hb =>
    simp only [evalTerm,termDegree]
    exact Nat.le_trans (Nat.add_le_add ha hb) (pow_sum_le hS)
  | mul a b ha hb =>
    simp only [evalTerm,termDegree,Nat.pow_add]
    exact Nat.mul_le_mul ha hb

def fanDegree : Formula→Nat
  | .falsum|.truth|.eq _ _|.strEq _ _|.le _ _|.bit _ _=>1
  | .not p=>max 1 (fanDegree p)
  | .and p q|.or p q|.implies p q=>max 1 (max (fanDegree p) (fanDegree q))
  | .allLE b p|.someLE b p=>max (termDegree b+1) ((termDegree b+1)*fanDegree p)

theorem fanDegree_pos (p : Formula) : 1≤fanDegree p := by
  induction p <;> simp_all [fanDegree] <;> omega

theorem fold_fan_bound {n X : Nat} (f : Fin n→Expr) (hX : 1≤X)
    (hf : ∀ i,fanout (f i)≤X) : (List.ofFn fun i=>fanout (f i)).foldl max 1≤X := by
  apply Selector.foldMax_le id _ _ _ hX
  intro x hx
  obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hx
  exact hf i

theorem fan_conj_le (p q : Expr) {X : Nat} (hX : 2≤X) (hp : fanout p≤X) (hq : fanout q≤X) :
    fanout (p.conj q)≤X := by
  change max 2 ((List.ofFn fun i:Fin 2=>fanout (if i.val=0 then p else q)).foldl max 1)≤X
  apply Nat.max_le.mpr
  refine ⟨hX,fold_fan_bound _ (by omega) ?_⟩
  intro i;dsimp only;split <;> assumption

theorem fan_disj_le (p q : Expr) {X : Nat} (hX : 2≤X) (hp : fanout p≤X) (hq : fanout q≤X) :
    fanout (p.disj q)≤X := by
  change max 2 ((List.ofFn fun i:Fin 2=>fanout (if i.val=0 then p else q)).foldl max 1)≤X
  apply Nat.max_le.mpr
  refine ⟨hX,fold_fan_bound _ (by omega) ?_⟩
  intro i;dsimp only;split <;> assumption

theorem fan_bit (E F : Word) (N s j : Nat) : fanout (bitExpr E F N s j)=1 := by
  unfold bitExpr
  split
  · split <;> rfl
  · rfl

theorem fan_known (E F : Word) (N i j : Nat) : fanout (knownStringEq E F N i j)≤max 1 N := by
  have h : ∀ w : Word,fanout (if w.length=N then Expr.all N (fun t=>if w.getD t.val false then .atom t.val else .not (.atom t.val)) else .constant false)≤max 1 N := by
    intro w
    split
    · change max N ((List.ofFn fun t:Fin N=>fanout (if w.getD t.val false then Expr.atom t.val else (Expr.atom t.val).not)).foldl max 1)≤max 1 N
      apply Nat.max_le.mpr
      refine ⟨Nat.le_max_right _ _,fold_fan_bound _ (Nat.le_max_left _ _) ?_⟩
      intro i;dsimp only;split <;> simp [fanout,Nat.le_max_left]
    · simp [fanout,Nat.le_max_left]
  unfold knownStringEq
  split
  · simp [fanout,Nat.le_max_left]
  · split
    · exact h _
    · simp [fanout,Nat.le_max_left]

theorem fanout_exp_bound (E F : Word) (N S : Nat) (hS : 2≤S)
    (hN : N≤S) (hE : E.length≤S) (hF : F.length≤S)
    (ν : NEnv listModel) (hν : ∀ j,(show Nat from ν j)≤S) (p : Formula) :
    fanout (expand E F N ν p)≤S^fanDegree p := by
  induction p generalizing ν S with
  | falsum|truth|eq|le => simp [expand,fanout,fanDegree];omega
  | strEq i j =>
    exact Nat.le_trans (fan_known _ _ _ _ _) (by simp [fanDegree];omega)
  | bit a s =>
    rw [expand,fan_bit];simp [fanDegree];omega
  | not p ih =>
    change max 1 (fanout (expand E F N ν p))≤S^(max 1 (fanDegree p))
    apply Nat.max_le.mpr
    refine ⟨Nat.pow_pos (by omega),Nat.le_trans (ih S hS hN hE hF ν hν) (pow_mono (by omega) (Nat.le_max_right _ _))⟩
  | and p q ihp ihq|or p q ihp ihq|implies p q ihp ihq =>
    have H : 2≤S^(max 1 (max (fanDegree p) (fanDegree q))) := by
      have hh := pow_mono (S:=S) (by omega : 1≤S) (Nat.le_max_left 1 (max (fanDegree p) (fanDegree q)))
      rw [Nat.pow_one] at hh;omega
    have hp : fanout (expand E F N ν p)≤S^(max 1 (max (fanDegree p) (fanDegree q))) :=
      Nat.le_trans (ihp S hS hN hE hF ν hν) (pow_mono (by omega) (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)))
    have hq : fanout (expand E F N ν q)≤S^(max 1 (max (fanDegree p) (fanDegree q))) :=
      Nat.le_trans (ihq S hS hN hE hF ν hν) (pow_mono (by omega) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
    have hn : fanout (.not (expand E F N ν p))≤S^(max 1 (max (fanDegree p) (fanDegree q))) := by
      change max 1 (fanout (expand E F N ν p))≤_
      exact Nat.max_le.mpr ⟨by omega,hp⟩
    first
      | exact fan_conj_le _ _ H hp hq
      | exact fan_disj_le _ _ H hp hq
      | exact fan_disj_le _ _ H hn hq
  | allLE b p ih|someLE b p ih =>
    let K:=termDegree b+1
    let S' := S^K
    let n := (show Nat from evalTerm listModel ν (unknownStrings E F N) b)+1
    have hσ : ∀ j,(show Word from unknownStrings E F N j).length≤S := by
      intro j
      simp [unknownStrings,traceStrings]
      split <;> simp_all
      split <;> simp_all
    have hb : n≤S' := Nat.le_trans (Nat.add_le_add_right (term_degree_bound S hS ν _ hν hσ b) 1) (pow_plus_one hS)
    have hSS' : S≤S' := by
      have hh:=pow_mono (S:=S) (by omega : 1≤S) (show 1≤K by unfold K;omega)
      rw [Nat.pow_one] at hh;exact hh
    have hSX : S'≤S^(max K (K*fanDegree p)) := pow_mono (by omega) (Nat.le_max_left _ _)
    have hX : 1≤S^(max K (K*fanDegree p)) := Nat.pow_pos (by omega)
    change max n ((List.ofFn fun i:Fin n=>fanout (expand E F N (push i.val ν) p)).foldl max 1)≤S^(max K (K*fanDegree p))
    refine Nat.max_le.mpr ⟨Nat.le_trans hb hSX,fold_fan_bound _ hX ?_⟩
    intro i
    have hv : ∀ j,(show Nat from push i.val ν j)≤S' := by
      intro j;cases j with
      | zero => have := i.isLt; simp only [push];omega
      | succ j => exact Nat.le_trans (hν j) hSS'
    have hh := ih S' (by omega) (by omega) (by omega) (by omega) (push i.val ν) hv
    apply Nat.le_trans hh
    rw [show S'=S^K from rfl,← Nat.pow_mul]
    exact pow_mono (by omega) (Nat.le_max_right _ _)

theorem flatten_length_le {α : Type} (xs : List (List α)) (m : Nat)
    (h : ∀ ys∈xs,ys.length≤m) : xs.flatten.length≤xs.length*m := by
  induction xs with
  | nil => simp
  | cons ys xs ih =>
    have h0:=h ys (by simp)
    have h1:=ih (fun w hw=>h w (by simp [hw]))
    simp only [List.flatten_cons,List.length_append,List.length_cons,Nat.succ_mul]
    omega

theorem flatten_ofFn_le {α : Type} {n : Nat} (fs : Fin n→List α) (m : Nat)
    (h : ∀ i,(fs i).length≤m) : (List.ofFn fs).flatten.length≤n*m := by
  have h' := flatten_length_le (List.ofFn fs) m (by intro w hw;obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hw;exact h i)
  simpa using h'

theorem gate_clause_count (g : Gate) (y B : Nat) (hg : g.inputs.length≤B) :
    (g.clauses y).length≤B+2 := by
  cases g <;> simp [Gate.inputs,Gate.clauses] at hg ⊢ <;> omega

theorem gate_clause_size (g : Gate) (y B : Nat) (hg : g.inputs.length≤B) (c : List Literal)
    (hc : c∈g.clauses y) : c.length≤B+2 := by
  cases g <;> simp [Gate.inputs,Gate.clauses] at hg hc
  · subst c;simp
  · rcases hc with rfl|rfl <;> simp
  · rcases hc with rfl|rfl <;> simp
  · rcases hc with ⟨x,_,rfl⟩|rfl <;> simp <;> omega
  · rcases hc with ⟨x,_,rfl⟩|rfl <;> simp <;> omega

theorem span_step_budget (B d n : Nat) (hn : n≤B) :
    (B+2)+n*((B+2)*span B d)≤(B+2)*span B (d+1) := by
  have hspan := span_pos B d
  have h0 : B+2≤(B+2)*span B d := by
    have h:=Nat.mul_le_mul_left (B+2) (show 1≤span B d by omega);simpa using h
  have h1 := Nat.mul_le_mul_right ((B+2)*span B d) hn
  calc
    _ ≤ (B+2)*span B d+B*((B+2)*span B d) := Nat.add_le_add h0 h1
    _ = (B+2)*span B (d+1) := by
      unfold span
      rw [Nat.pow_succ,Nat.mul_add,Nat.mul_one,Nat.mul_add]
      simp [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm,Nat.add_comm]

theorem compile_clause_count (N B d base : Nat) (e : Expr) (hw : Well N B d e) :
    (compile B d base e).length≤(B+2)*span B d := by
  induction d generalizing base e with
  | zero =>
    cases e <;> simp [Well] at hw <;> simp [compile,Gate.clauses,span]
  | succ d ih =>
    cases e with
    | atom x =>
      simp [compile,Gate.clauses]
      have := span_pos B (d+1)
      have h:=Nat.mul_le_mul_left (B+2) (show 1≤span B (d+1) by omega)
      omega
    | constant b =>
      simp [compile,Gate.clauses]
      have := span_pos B (d+1)
      have h:=Nat.mul_le_mul_left (B+2) (show 1≤span B (d+1) by omega)
      omega
    | not e =>
      rw [compile,List.length_append]
      have h0 := gate_clause_count (.not (childBase B d base 0)) base B (by simpa [Gate.inputs] using hw.1)
      have h1 := ih (childBase B d base 0) e hw.2
      exact Nat.le_trans (Nat.add_le_add h0 h1) (by simpa using span_step_budget B d 1 hw.1)
    | all n es|any n es =>
      rw [compile,List.length_append]
      have h1 := flatten_ofFn_le (fun i:Fin n=>compile B d (childBase B d base i.val) (es i)) ((B+2)*span B d) (fun i=>ih _ _ (hw.2 i))
      apply Nat.le_trans (Nat.add_le_add ?_ h1) (span_step_budget B d n hw.1)
      apply gate_clause_count
      simpa [Gate.inputs] using hw.1

theorem compile_clause_size (N B d base : Nat) (e : Expr) (hw : Well N B d e)
    (c : List Literal) (hc : c∈compile B d base e) : c.length≤B+2 := by
  induction d generalizing base e with
  | zero =>
    cases e <;> simp [Well] at hw
    · simp [compile,Gate.clauses] at hc;rcases hc with rfl|rfl <;> simp
    · simp [compile,Gate.clauses] at hc;subst c;simp
  | succ d ih =>
    cases e with
    | atom x => simp [compile,Gate.clauses] at hc;rcases hc with rfl|rfl <;> simp
    | constant v => simp [compile,Gate.clauses] at hc;subst c;simp
    | not e =>
      rw [compile,List.mem_append] at hc
      rcases hc with hc|hc
      · exact gate_clause_size _ _ _ (by simpa [Gate.inputs] using hw.1) _ hc
      · exact ih _ _ hw.2 hc
    | all n es|any n es =>
      rw [compile,List.mem_append] at hc
      rcases hc with hc|hc
      · apply gate_clause_size _ _ _ ?_ _ hc
        simpa [Gate.inputs] using hw.1
      · obtain ⟨f,hf,hc⟩:=List.mem_flatten.mp hc
        obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hf
        exact ih _ _ (hw.2 i) hc

theorem literal_token_length (l : Literal) : (encodeLiteral l).length=3*(l.zeroBasedName+1)+6 := by
  cases l with
  | mk i b =>
    cases b <;> simp [encodeLiteral,tokenPos,tokenNeg,tokenEnd,tokenStroke,RawParser.stroke_length] <;> omega

theorem clause_token_bound (c : List Literal) (w m : Nat)
    (hc : c.length≤m) (h : ∀ l∈c,l.zeroBasedName<w) :
    (encodeClause c).length≤6+m*(3*w+6) := by
  have he := flatten_length_le (c.map encodeLiteral) (3*w+6) (by
    intro a ha;obtain ⟨l,hl,rfl⟩:=List.mem_map.mp ha
    rw [literal_token_length];have := h l hl;omega)
  rw [List.length_map] at he
  have hh := Nat.mul_le_mul_right (3*w+6) hc
  unfold encodeClause
  simp only [List.length_append,tokenOpen,tokenClose,List.length_cons,List.length_nil]
  omega

theorem raw_token_bound (f : CNF) (w m k : Nat)
    (hf : f.length≤k) (hm : ∀ c∈f,c.length≤m) (hw : formulaWidth f≤w) :
    (encodeCNF f).length≤k*(6+m*(3*w+6))+1 := by
  have h := flatten_length_le (f.map encodeClause) (6+m*(3*w+6)) (by
    intro a ha;obtain ⟨c,hc,rfl⟩:=List.mem_map.mp ha
    exact clause_token_bound c w m (hm c hc) (fun l hl=>Nat.lt_of_lt_of_le (Selector.literal_lt_width hc hl) hw))
  rw [List.length_map] at h
  have hh := Nat.mul_le_mul_right (6+m*(3*w+6)) hf
  unfold encodeCNF
  simp only [List.length_append,List.length_cons,List.length_nil]
  omega

theorem compile_raw_token_bound (N B d : Nat) (e : Expr) (hw : Well N B d e) :
    (encodeCNF (rawCNF N B d e)).length≤
      ((B+2)*span B d+1)*(6+(B+2)*(3*(N+span B d)+6))+1 := by
  apply raw_token_bound _ _ _ _
  · unfold rawCNF
    simp only [List.length_append,List.length_cons,List.length_nil]
    exact Nat.add_le_add_right (compile_clause_count N B d N e hw) 1
  · intro c hc
    rw [rawCNF,List.mem_append] at hc
    rcases hc with hc|hc
    · exact compile_clause_size N B d N e hw c hc
    · simp at hc;subst c;simp
  · exact prefix_width_bound N B d e hw

def rawBound (N B d : Nat) :=
  ((B+2)*span B d+1)*(6+(B+2)*(3*(N+span B d)+6))+1

theorem rawBound_mono {N B B' d d' : Nat} (hB : B≤B') (hd : d≤d') :
    rawBound N B d≤rawBound N B' d' := by
  have hs : span B d≤span B' d' := by
    unfold span
    exact Nat.le_trans (Nat.pow_le_pow_left (by omega : B+1≤B'+1) d)
      (Nat.pow_le_pow_right (by omega) hd)
  unfold rawBound
  have h1 := Nat.mul_le_mul (Nat.add_le_add_right hB 2) hs
  have h2 := Nat.mul_le_mul_left 3 (Nat.add_le_add_left hs N)
  have h3 := Nat.mul_le_mul (Nat.add_le_add_right hB 2) (Nat.add_le_add_right h2 6)
  exact Nat.add_le_add_right (Nat.mul_le_mul (Nat.add_le_add_right h1 1) (Nat.add_le_add_left h3 6)) 1

/-- Explicit polynomial bound in a numeric majorant S; formula-dependent
degrees and depth are syntactic constants, not supplied input. -/
theorem expanded_raw_budget (E F : Word) (N S : Nat) (hS : 2≤S)
    (hN : N≤S) (hE : E.length≤S) (hF : F.length≤S)
    (ν : NEnv listModel) (hν : ∀ j,(show Nat from ν j)≤S) (p : Formula) :
    let e:=expand E F N ν p
    (encodeCNF (rawCNF N (fanout e) (depth e) e)).length≤rawBound N (S^fanDegree p) (formulaDepth p) := by
  let e:=expand E F N ν p
  change _≤_
  have hw:=well_dimensions N (fanout e) (depth e) e (expand_atoms E F N ν p) (by omega) (by omega)
  exact Nat.le_trans (compile_raw_token_bound N (fanout e) (depth e) e hw)
    (rawBound_mono (fanout_exp_bound E F N S hS hN hE hF ν hν p) (depth_expand _ _ _ _ _))

open PaperI.Native PaperI.RankFormula PaperI.LiveProof

def nativePrefixSize (k : Kind) (q n t : Nat) :=
  (q+2)*width q+(t+1)*(wireCodec k q n t).size+1

def majorant (k : Kind) (q : Nat) (E F : Word) (t : Nat) :=
  2+q+width q+F.length+t+E.length+(mark F).length+nativePrefixSize k q F.length t

theorem prefix_raw_budget (k : Kind) (q : Nat) (E F : Word) (t : Nat) :
    (prefixCNF k q E F t).length≤rawBound (nativePrefixSize k q F.length t)
      ((majorant k q E F t)^fanDegree (validNativeTraceFormula k)) (formulaDepth (validNativeTraceFormula k)) := by
  unfold prefixCNF prefixExpr
  apply expanded_raw_budget
  all_goals unfold majorant nativePrefixSize
  all_goals try omega
  intro j
  simp [dynamicEnv]
  split <;> try omega
  split <;> try omega
  split <;> omega

theorem rawBound_input_mono {N N' B d : Nat} (hN : N≤N') :
    rawBound N B d≤rawBound N' B d := by
  unfold rawBound
  have h1 := Nat.mul_le_mul_left 3 (Nat.add_le_add_right hN (span B d))
  have h2 := Nat.mul_le_mul_left (B+2) (Nat.add_le_add_right h1 6)
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_left h2 6)) 1

theorem native_prefix_size_quad {k : Kind} {E F : Word} {C : Code} (hp : parseMarked k E=some C) (t : Nat) :
    nativePrefixSize k C.q F.length t≤21*(E.length+(mark F).length+t+4)^2 := by
  obtain ⟨W,hW⟩ := actual_packed_trace_exists (F:=F) (T:=t) hp
  have h := checked_packed_length_bound hW
  have hf := (valid_native_formula_exact hp).mpr hW
  have hlen := (dynamic_body_local k C.q F.length t E W (mark F)).mp hf.2
  unfold nativePrefixSize
  rw [← hlen.2.2.1]
  exact h

theorem native_majorant_quad {k : Kind} {E F : Word} {C : Code} (hp : parseMarked k E=some C) (t : Nat) :
    majorant k C.q E F t≤25*(E.length+(mark F).length+t+4)^2 := by
  let S:=E.length+(mark F).length+t+4
  have hn := native_prefix_size_quad (F:=F) hp t
  have hq : C.q≤E.length+1 := by simpa [traceMachine_valid hp,codeQ] using traceMachine_q_le k E
  have hw : width C.q≤C.q+2 := by unfold width;have := Nat.log2_le_self (C.q+1);omega
  have hF : (mark F).length=F.length+1 := by simp [mark]
  have hs : 1≤S := by dsimp [S];omega
  have h4 : 4*S≤4*S^2 := by
    apply Nat.mul_le_mul_left
    rw [Nat.pow_two]
    simpa using Nat.mul_le_mul_left S hs
  have hbase : 2+C.q+width C.q+F.length+t+E.length+(mark F).length≤4*S := by dsimp [S];omega
  change _≤25*S^2
  unfold majorant
  have hN : nativePrefixSize k C.q F.length t≤21*S^2 := by simpa [S] using native_prefix_size_quad (F:=F) hp t
  omega

/-- Fully explicit polynomial in the supplied machine/input/time lengths.
Both powers have fixed exponents obtained solely from the literal native
formula, and rawBound is a polynomial for fixed d. -/
theorem legal_prefix_polynomial_bound {k : Kind} {E F : Word} {C : Code} (hp : parseMarked k E=some C) (t : Nat) :
    let S:=E.length+(mark F).length+t+4
    (prefixCNF k C.q E F t).length≤rawBound (21*S^2)
      ((25*S^2)^fanDegree (validNativeTraceFormula k)) (formulaDepth (validNativeTraceFormula k)) := by
  dsimp only
  have h0:=prefix_raw_budget k C.q E F t
  have hN:=native_prefix_size_quad (F:=F) hp t
  have hB:=Nat.pow_le_pow_left (native_majorant_quad (F:=F) hp t) (fanDegree (validNativeTraceFormula k))
  exact Nat.le_trans h0 (Nat.le_trans (rawBound_mono hB (Nat.le_refl _)) (rawBound_input_mono hN))


#print axioms termDegree_pos
#print axioms pow_mono
#print axioms pow_plus_one
#print axioms pow_sum_le
#print axioms term_degree_bound
#print axioms fanDegree_pos
#print axioms fold_fan_bound
#print axioms fan_conj_le
#print axioms fan_disj_le
#print axioms fan_bit
#print axioms fan_known
#print axioms fanout_exp_bound
#print axioms flatten_length_le
#print axioms flatten_ofFn_le
#print axioms gate_clause_count
#print axioms gate_clause_size
#print axioms span_step_budget
#print axioms compile_clause_count
#print axioms compile_clause_size
#print axioms literal_token_length
#print axioms clause_token_bound
#print axioms raw_token_bound
#print axioms compile_raw_token_bound
#print axioms rawBound_mono
#print axioms expanded_raw_budget
#print axioms prefix_raw_budget
#print axioms rawBound_input_mono
#print axioms native_prefix_size_quad
#print axioms native_majorant_quad
#print axioms legal_prefix_polynomial_bound

end PaperI.PrefixBudget
