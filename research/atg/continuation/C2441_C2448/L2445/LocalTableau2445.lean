import LocalTruthTable2445

/-! Direct local-tableau CNF: witness prefix, chart, successive
rows, no auxiliary circuit-gate variables. Each local truth table has
fixed arity k for the given machine, and initialization arity one.
The remaining physical work is the fixed machine's actual selector
terms choosing ports and local rule outputs. -/
namespace ATG.PaperII.LocalTableau2445
open ATG.PaperII ATG.PaperII.LocalTruthTable2445 ATG.PaperII.HistoricalCook2429 Selector

def countVars (d F T : Nat) := d+1+(T+1)*F

def chart (d F T : Nat) : Fin (countVars d F T) :=
  ⟨0,by unfold countVars; omega⟩

def inputAddr {d F T : Nat} (j : Fin (d+1)) : Fin (countVars d F T) :=
  ⟨j.val,by unfold countVars;omega⟩

def rowAddr {d F T : Nat} (t : Fin (T+1)) (j : Fin F) : Fin (countVars d F T) :=
  ⟨d+1+t.val*F+j.val,by
    unfold countVars
    have h := Nat.mul_le_mul_right F (show t.val+1≤T+1 by omega)
    rw [Nat.add_mul,Nat.one_mul] at h
    omega⟩

structure LocalProgram (d F k : Nat) where
  initPort : Fin F → Fin (d+1)
  initBit : Fin F → Bool → Bool
  ports : Fin F → Fin k → Fin F
  localBit : Fin F → (Fin k → Bool) → Bool
  accept : Fin F

def initialCNF {d F k T : Nat} (P : LocalProgram d F k) : CNF :=
  (List.ofFn (fun j : Fin F =>
    ruleCNF (rowAddr (d:=d) (T:=T) 0 j)
      (fun _ : Fin 1=>inputAddr (F:=F) (T:=T) (P.initPort j))
      (fun b=>P.initBit j (b 0)))).flatten

def timeCNF {d F k T : Nat} (P : LocalProgram d F k) (t : Fin T) : CNF :=
  (List.ofFn (fun j : Fin F =>
    ruleCNF (rowAddr (d:=d) (T:=T) t.succ j)
      (fun i=> rowAddr (d:=d) (T:=T) t.castSucc (P.ports j i))
      (P.localBit j))).flatten

def tableauCNF {d F k : Nat} (P : LocalProgram d F k) (T : Nat) : CNF :=
  [[⟨(chart d F T).val,true⟩]] ++ initialCNF (T:=T) P ++
    (List.ofFn (timeCNF P : Fin T→CNF)).flatten ++
    [[⟨(rowAddr (d:=d) (Fin.last T) P.accept).val,true⟩]] ++
    [[⟨(countVars d F T)-1,true⟩,⟨(countVars d F T)-1,false⟩]]

def initial {d F k : Nat} (P : LocalProgram d F k) (input : Fin (d+1)→Bool) : Fin F→Bool :=
  fun j=>P.initBit j (input (P.initPort j))
def next {d F k : Nat} (P : LocalProgram d F k) (row : Fin F→Bool) : Fin F→Bool :=
  fun j=>P.localBit j (fun i=>row (P.ports j i))
def run {d F k : Nat} (P : LocalProgram d F k) (input : Fin (d+1)→Bool) : Nat → Fin F→Bool
  | 0=>initial P input
  | t+1=>next P (run P input t)

def satisfies (f : CNF) {N : Nat} (a : Fin N→Bool) : Prop :=
  f.all (fun c=>c.any (litTrue (List.ofFn a))) = true

theorem satisfies_append {N : Nat} (a : Fin N→Bool) (f g : CNF) :
    satisfies (f++g) a ↔ satisfies f a ∧ satisfies g a := by
  simp [satisfies,List.all_append]

theorem satisfies_rows {N m : Nat} (a : Fin N→Bool) (f : Fin m→CNF) :
    satisfies (List.ofFn f).flatten a ↔ ∀ i,satisfies (f i) a := by
  simp only [satisfies,List.all_eq_true]
  constructor
  · intro h i c hc
    exact h c (List.mem_flatten.mpr ⟨f i,List.mem_ofFn.mpr ⟨i,rfl⟩,hc⟩)
  · intro h c hc
    obtain ⟨xs,hxs,hc⟩:=List.mem_flatten.mp hc
    obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hxs
    exact h i c hc

theorem initial_exact {d F k T : Nat} (P : LocalProgram d F k)
    (a : Fin (countVars d F T)→Bool) :
    satisfies (initialCNF (T:=T) P) a ↔
    ∀ j, a (rowAddr (d:=d) (T:=T) 0 j)=
      P.initBit j (a (inputAddr (F:=F) (T:=T) (P.initPort j))) := by
  rw [initialCNF,satisfies_rows]
  constructor <;> intro h j
  · exact (ruleCNF_exact _ _ _ _).mp (h j)
  · exact (ruleCNF_exact _ _ _ _).mpr (h j)

theorem time_exact {d F k T : Nat} (P : LocalProgram d F k)
    (a : Fin (countVars d F T)→Bool) (t : Fin T) :
    satisfies (timeCNF P t) a ↔ ∀ j,
      a (rowAddr (d:=d) t.succ j)=P.localBit j (fun i=>
        a (rowAddr (d:=d) t.castSucc (P.ports j i))) := by
  rw [timeCNF,satisfies_rows]
  constructor <;> intro h j
  · exact (ruleCNF_exact _ _ _ _).mp (h j)
  · exact (ruleCNF_exact _ _ _ _).mpr (h j)

theorem rows_forced {d F k T : Nat} (P : LocalProgram d F k)
    (a : Fin (countVars d F T)→Bool)
    (h0 : satisfies (initialCNF (T:=T) P) a)
    (hs : ∀ t : Fin T,satisfies (timeCNF P t) a) :
    ∀ (t : Fin (T+1)) (j : Fin F),
      a (rowAddr (d:=d) t j) = run P (fun i=>a (inputAddr (F:=F) (T:=T) i)) t.val j := by
  have h : ∀ t : Nat,∀ ht : t<T+1,∀ j : Fin F,
      a (rowAddr (d:=d) ⟨t,ht⟩ j) = run P (fun i=>a (inputAddr (F:=F) (T:=T) i)) t j := by
    intro t
    induction t with
    | zero =>
      intro ht j
      exact (initial_exact P a).mp h0 j
    | succ t ih =>
      intro ht j
      let i : Fin T := ⟨t,by omega⟩
      have he := (time_exact P a i).mp (hs i) j
      change a (rowAddr (d:=d) ⟨t+1,ht⟩ j)=_ 
      have hie : i.succ = ⟨t+1,ht⟩ := Fin.ext rfl
      rw [hie] at he
      rw [he]
      change P.localBit j _=P.localBit j _
      congr 1
      funext h
      exact ih (by omega) (P.ports j h)
  intro t j
  exact h t.val t.isLt j

/-- Exact forward assignment of every row from the original certificate.
    Chart is input zero. All configuration slots are filled by the unique
    deterministic local run. -/
def extendRun {d F k T : Nat} (P : LocalProgram d F k) (input : Fin (d+1)→Bool)
    (a : Fin (countVars d F T)) : Bool :=
  if h : a.val<d+1 then input ⟨a.val,h⟩
  else if hF : 0<F then
    let p := a.val-(d+1)
    run P input (p/F) ⟨p%F,Nat.mod_lt _ hF⟩
  else false

theorem extend_input {d F k T : Nat} (P : LocalProgram d F k) (input : Fin (d+1)→Bool)
    (j : Fin (d+1)) :
    extendRun (T:=T) P input (inputAddr (F:=F) (T:=T) j) = input j := by
  simp [extendRun,inputAddr,j.isLt]

theorem extend_row {d F k T : Nat} (P : LocalProgram d F k) (input : Fin (d+1)→Bool)
    (t : Fin (T+1)) (j : Fin F) :
    extendRun (T:=T) P input (rowAddr (d:=d) t j) = run P input t.val j := by
  have hF : 0<F := Nat.zero_lt_of_lt j.isLt
  unfold extendRun
  rw [dif_neg (by simp [rowAddr];omega),dif_pos hF]
  have hp : (rowAddr (d:=d) t j).val-(d+1)=t.val*F+j.val := by simp [rowAddr];omega
  simp only [hp]
  have hdiv : (t.val*F+j.val)/F=t.val := by
    rw [Nat.mul_comm,Nat.add_comm,Nat.add_mul_div_left _ _ hF,Nat.div_eq_of_lt j.isLt]
    simp
  have hmod : (t.val*F+j.val)%F=j.val := by
    rw [Nat.mul_comm,Nat.add_comm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt j.isLt]
  rw [hdiv]
  congr 1
  exact Fin.ext hmod

theorem extend_initial {d F k T : Nat} (P : LocalProgram d F k)
    (input : Fin (d+1)→Bool) :
    satisfies (initialCNF (T:=T) P) (extendRun (T:=T) P input) := by
  apply (initial_exact _ _).mpr
  intro j
  rw [extend_row,extend_input]
  rfl

theorem extend_time {d F k T : Nat} (P : LocalProgram d F k)
    (input : Fin (d+1)→Bool) (t : Fin T) :
    satisfies (timeCNF P t) (extendRun (T:=T) P input) := by
  apply (time_exact _ _ _).mpr
  intro j
  rw [extend_row]
  simp only [extend_row,Fin.val_succ,run,next]
  rfl

private theorem unit_exact {N : Nat} (a : Fin N→Bool) (j : Fin N) (b : Bool) :
    satisfies [[⟨j.val,b⟩]] a ↔ a j=b := by
  simp only [satisfies,List.all_cons,List.any_cons,List.any_nil,Bool.or_false,List.all_nil,Bool.and_true]
  change litTrue (List.ofFn a) (lowerLit (j,b)) = true ↔ _
  exact lowerLit_ofFn _ _

theorem padding_exact {N : Nat} (a : Fin (N+1)→Bool) :
    satisfies [[⟨N,true⟩,⟨N,false⟩]] a := by
  exact by simpa [satisfies,padding] using pad_ofFn a

theorem tableau_sound {d F k : Nat} (P : LocalProgram d F k) (T : Nat)
    (a : Fin (countVars d F T)→Bool) (h : satisfies (tableauCNF P T) a) :
    a (chart d F T)=true ∧
      run P (fun i=>a (inputAddr (F:=F) (T:=T) i)) T P.accept = true := by
  simp only [tableauCNF,satisfies_append,satisfies_rows] at h
  have hchart := (unit_exact a (chart d F T) true).mp h.1.1.1.1
  have hlast := (unit_exact a (rowAddr (d:=d) (Fin.last T) P.accept) true).mp h.1.2
  have hf := rows_forced P a h.1.1.1.2 h.1.1.2 (Fin.last T) P.accept
  exact ⟨hchart,hf.symm.trans hlast⟩

theorem tableau_complete {d F k : Nat} (P : LocalProgram d F k) (T : Nat)
    (input : Fin (d+1)→Bool) (hchart : input 0=true) (hacc : run P input T P.accept=true) :
    satisfies (tableauCNF P T) (extendRun (T:=T) P input) := by
  simp only [tableauCNF,satisfies_append,satisfies_rows]
  refine ⟨⟨⟨⟨?_,extend_initial P input⟩,extend_time P input⟩,?_⟩,?_⟩
  · apply (unit_exact _ _ _).mpr
    have he : chart d F T = inputAddr (F:=F) (T:=T) (0 : Fin (d+1)) := rfl
    rw [he,extend_input]
    exact hchart
  · apply (unit_exact _ _ _).mpr
    rw [extend_row]
    exact hacc
  · let N := countVars d F T
    have hN : 0<N := by unfold N countVars;omega
    let b : Fin (N-1+1)→Bool := fun i=>extendRun (T:=T) P input ⟨i.val,by omega⟩
    have hb := padding_exact b
    have he : (List.ofFn b) = List.ofFn (extendRun (T:=T) P input) := by
      apply List.ext_get
      · simp [N,hN]
        omega
      · intro i hi hj
        simp only [List.get_eq_getElem,List.getElem_ofFn]
        rfl
    unfold satisfies at *
    rw [he] at hb
    exact hb

private theorem rule_names {k N : Nat} (out : Fin N) (port : Fin k→Fin N)
    (g : (Fin k→Bool)→Bool) (c : List Literal) (hc : c ∈ ruleCNF out port g) :
    ∀ l∈c,l.zeroBasedName+1≤N := by
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hc
  intro l hl
  rcases List.mem_cons.mp hl with rfl|hl
  · exact out.isLt
  · obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hl
    exact (port j).isLt

theorem tableau_width {d F k : Nat} (P : LocalProgram d F k) (T : Nat) :
    formulaWidth (tableauCNF P T)=countVars d F T := by
  let N := countVars d F T
  have hN : 0<N := by unfold N countVars;omega
  apply Nat.le_antisymm
  · apply width_le
    intro c hc l hl
    simp only [tableauCNF,List.mem_append,List.mem_singleton] at hc
    rcases hc with (((rfl|hc)|hc)|rfl)|rfl
    · simp at hl
      rw [hl]
      exact (chart d F T).isLt
    · obtain ⟨cs,hcs,hcc⟩ := List.mem_flatten.mp hc
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hcs
      exact rule_names _ _ _ _ hcc l hl
    · obtain ⟨cs,hcs,hcc⟩ := List.mem_flatten.mp hc
      obtain ⟨t,rfl⟩ := List.mem_ofFn.mp hcs
      obtain ⟨rs,hrs,hrr⟩ := List.mem_flatten.mp hcc
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hrs
      exact rule_names _ _ _ _ hrr l hl
    · simp at hl
      rw [hl]
      exact (rowAddr (d:=d) (Fin.last T) P.accept).isLt
    · simp at hl
      rcases hl with rfl|rfl <;> change N-1+1≤N <;> omega
  · have hc : [⟨N-1,true⟩,⟨N-1,false⟩] ∈ tableauCNF P T := by simp [tableauCNF,N]
    have h := literal_lt_width hc (show (⟨N-1,true⟩ : Literal) ∈ _ by simp)
    change N-1 < formulaWidth (tableauCNF P T) at h
    change N ≤ formulaWidth (tableauCNF P T)
    omega

theorem tableau_parser {d F k : Nat} (P : LocalProgram d F k) (T : Nat)
    (a : Fin (countVars d F T)→Bool) :
    RawParser.verify (encodeCNF (tableauCNF P T)) (List.ofFn a++[true])=true ↔
      satisfies (tableauCNF P T) a := by
  rw [marked_exact]
  simp [semanticVerify,tableau_width,satisfies]

theorem tableau_parser_sound {d F k : Nat} (P : LocalProgram d F k) (T : Nat)
    (a : Word) (h : RawParser.verify (encodeCNF (tableauCNF P T)) (a++[true])=true) :
    a.length=countVars d F T ∧
      run P (fun i=>readBits (countVars d F T) a (inputAddr (F:=F) (T:=T) i)) T P.accept=true := by
  have hlen : a.length=countVars d F T := by
    have hv := h
    rw [marked_exact,semanticVerify,Bool.and_eq_true,beq_iff_eq,tableau_width] at hv
    exact hv.1
  let x:=readBits (countVars d F T) a
  have hh : RawParser.verify (encodeCNF (tableauCNF P T)) (List.ofFn x++[true])=true := by
    rw [ofFn_readBits _ _ hlen]
    exact h
  exact ⟨hlen,(tableau_sound P T x ((tableau_parser P T x).mp hh)).2⟩

theorem tableau_parser_complete {d F k : Nat} (P : LocalProgram d F k) (T : Nat)
    (input : Fin (d+1)→Bool) (hchart : input 0=true) (hacc : run P input T P.accept=true) :
    RawParser.verify (encodeCNF (tableauCNF P T)) (List.ofFn (extendRun (T:=T) P input)++[true])=true :=
  (tableau_parser P T _).mpr (tableau_complete P T input hchart hacc)

#print axioms tableau_width
#print axioms tableau_parser
#print axioms tableau_parser_sound
#print axioms tableau_parser_complete
#print axioms extend_input
#print axioms extend_row
#print axioms extend_initial
#print axioms extend_time
#print axioms tableau_sound
#print axioms tableau_complete
#print axioms initial_exact
#print axioms time_exact
#print axioms rows_forced
end ATG.PaperII.LocalTableau2445
