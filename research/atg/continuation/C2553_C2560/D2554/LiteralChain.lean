import BinaryPVProof
namespace D2554.Literal
open ATG.BinaryPVFormation ATG.BinaryPVFOL ATG.BinaryPVBaseAxioms ATG.BinaryPVProof
noncomputable section

/-- The actual strict bounded existential is in the historical formed
    binary PV language. Parameters are source descriptor and paid cap;
    induction variable is a paid unary-prefix counter in the checker. -/
def goodAt {n:Nat} (c:Code 4) (p x s b:Term n) : Form n :=
  .and (.le p b) (.eq (.app c ![p,x,s,b]) one)

def tableBody (c:Code 4):Form 4 :=
  goodAt c (.var 0) (.var 1) (.var 2) (.var 3)

def table (c:Code 4):Form 3 := .some (tableBody c)
def initial (c:Code 4)(init:Code 2):Form 2 :=
  goodAt c (.app init ![.var 0,.var 1]) z (.var 0) (.var 1)

def appendLaw (c next:Code 4):Form 2 :=
  .all (.all (.imp
    (goodAt c (.var 0) (ms (.var 1) one) (.var 2) (.var 3))
    (goodAt c (.app next ![.var 0,.var 1,.var 2,.var 3]) (.var 1) (.var 2) (.var 3))))

def parent (c:Code 4):Form 3 :=
  subst (Fin.cases (ms (.var 0) one) (fun j=>Term.var j.succ)) (table c)

def strictPind (c:Code 4):Form 2 :=
  .imp (instanceOf (table c) z) (.imp (.all (.imp (parent c) (table c))) (.all (table c)))

def oneVal (M:Structure):M.Carrier := value M (one:Term 0) Fin.elim0
def zeroVal (M:Structure):M.Carrier := value M (z:Term 0) Fin.elim0

theorem one_value (M:Structure){n:Nat}(env:Env M n) :
    value M one env=oneVal M := by
  simp only [oneVal,one,succ,z,value]
  congr 1
  funext i
  congr 1
  funext j
  exact Fin.elim0 j

theorem zero_value (M:Structure){n:Nat}(env:Env M n) :
    value M z env=zeroVal M := by
  simp only [zeroVal,z,value]
  congr 1
  funext i
  exact Fin.elim0 i

theorem app4_value (M:Structure){n:Nat}(env:Env M n)(c:Code 4)(a b s t:Term n) :
    value M (.app c ![a,b,s,t]) env =
      M.func c ![value M a env,value M b env,value M s env,value M t env] := by
  change M.func c (fun i=>value M (![a,b,s,t] i) env)=_
  congr 1
  funext i
  cases i using Fin.cases with
  | zero=>rfl
  | succ i=>cases i using Fin.cases with
    | zero=>rfl
    | succ i=>cases i using Fin.cases with
      | zero=>rfl
      | succ i=>rw [Fin.eq_zero i];rfl

theorem app2_value (M:Structure){n:Nat}(env:Env M n)(c:Code 2)(a b:Term n) :
    value M (.app c ![a,b]) env =
      M.func c ![value M a env,value M b env] := by
  change M.func c (fun i=>value M (![a,b] i) env)=_
  congr 1
  funext i
  cases i using Fin.cases with
  | zero=>rfl
  | succ i=>rw [Fin.eq_zero i];rfl

theorem half_value (M:Structure){n:Nat}(env:Env M n)(a:Term n) :
    value M (ms a one) env=M.func .msp ![value M a env,oneVal M] := by
  rw [ms,app2_value,one_value]

theorem goodAt_sem (M:Structure){n:Nat}(env:Env M n)(c:Code 4)(p x s b:Term n) :
    Holds M env (goodAt c p x s b) ↔
      M.le (value M p env) (value M b env) ∧
        M.func c ![value M p env,value M x env,value M s env,value M b env]=oneVal M := by
  simp only [goodAt,Holds,app4_value,one_value]

theorem env4 (M:Structure)(env:Env M 2)(p x:M.Carrier) :
    extend p (extend x env)= ![p,x,env 0,env 1] := by
  funext i
  cases i using Fin.cases with
  | zero=>rfl
  | succ i=>cases i using Fin.cases with
    | zero=>rfl
    | succ i=>cases i using Fin.cases with
      | zero=>rfl
      | succ i=>rw [Fin.eq_zero i];rfl

/-- Literal semantic reading of the bounded existential, with genuine
    formed Code and actual finite de Bruijn contexts. -/
theorem table_sem (M:Structure)(c:Code 4)(env:Env M 2)(x:M.Carrier) :
    Holds M (extend x env) (table c) ↔
      ∃ p:M.Carrier,M.le p (env 1) ∧
        M.func c ![p,x,env 0,env 1] = oneVal M := by
  change (∃ p,Holds M (extend p (extend x env)) (tableBody c)) ↔ _
  simp only [tableBody,goodAt_sem,value,env4]
  rfl

/-- Object-model signed table induction: only the actual local checked
    append law is needed in addition to THIS strict Sigma1 PIND instance.
    No completed table or semantic correctness of arbitrary proofs assumed. -/
theorem table_from_local (M:Structure)(c next:Code 4)(init:Code 2)(env:Env M 2)
    (h0:Holds M env (initial c init))
    (hs:Holds M env (appendLaw c next))
    (hp:Holds M env (strictPind c)) :
    ∀ t:M.Carrier,Holds M (extend t env) (table c) := by
  have hb:Holds M env (instanceOf (table c) z) := by
    apply (holds_instance M _ _ _).mpr
    apply (table_sem M c env _).mpr
    refine ⟨M.func init ![env 0,env 1],?_⟩
    rw [initial,goodAt_sem,app2_value,zero_value] at h0
    simpa only [value,zero_value] using h0
  have hstep:Holds M env (.all (.imp (parent c) (table c))) := by
    intro x hx
    apply (table_sem M c env x).mpr
    have hpar : Holds M (extend (value M (ms (.var 0) one) (extend x env)) env) (table c) := by
      have he:envSub M (extend x env)
          (Fin.cases (ms (.var 0) one) (fun j=>Term.var j.succ)) =
          extend (value M (ms (.var 0) one) (extend x env)) env := by
        funext i
        cases i using Fin.cases <;> rfl
      have hh := (holds_subst M (table c) _ _).mp hx
      rwa [he] at hh
    obtain ⟨p,hp0,hp1⟩:= (table_sem M c env _).mp hpar
    have hh : value M (ms (.var 0) one) (extend x env)=M.func .msp ![x,oneVal M] := by
      rw [half_value]
      rfl
    have hpre:Holds M (extend p (extend x env))
        (goodAt c (.var 0) (ms (.var 1) one) (.var 2) (.var 3)) := by
      apply (goodAt_sem M _ _ _ _ _ _).mpr
      rw [half_value]
      simp only [value,env4]
      exact ⟨hp0,by simpa [hh] using hp1⟩
    have hnext:=hs x p hpre
    refine ⟨M.func next ![p,x,env 0,env 1],?_⟩
    rw [goodAt_sem,app4_value] at hnext
    simpa only [value,env4] using hnext
  exact hp hb hstep

#print axioms goodAt_sem
#print axioms table_sem
#print axioms table_from_local
end
end D2554.Literal
