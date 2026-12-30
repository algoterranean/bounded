import FullPAKernel2669
namespace ATG.PAResearch.L2677
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2669
set_option maxHeartbeats 1000000

-- Untyped postorder instruction. Natural operands are raw formula/term codes,
-- or the prior-line indices in the reversed proof list.
abbrev Line:=Nat × List Nat
def checkLine (prev:List DFormula) (line:Line):Option DFormula:=
  match line with
  | (0,[f])=>do
    let f ← decodeDF f
    pure (.imp f f)
  | (1,[f,g])=>do
    let f ← decodeDF f
    let g ← decodeDF g
    pure (.imp f (.imp g f))
  | (2,[f,g,h])=>do
    let f ← decodeDF f
    let g ← decodeDF g
    let h ← decodeDF h
    pure (.imp (.imp f (.imp g h)) (.imp (.imp f g) (.imp f h)))
  | (3,[f])=>do
    let f ← decodeDF f
    pure (.imp (.neg (.neg f)) f)
  | (4,[f])=>do
    let f ← decodeDF f
    pure (.imp f (.neg (.neg f)))
  | (5,[i])=>match prev[i]? with
    | some (.imp f g)=>pure (.imp (.neg g) (.neg f))
    | _=>none
  | (6,[i,j])=>match prev[i]?,prev[j]? with
    | some (.imp f g),some h=>if f=h then pure g else none
    | _,_=>none
  | (7,[t])=>do
    let t ← decodeTerm t
    pure (.eq t t)
  | (8,[f,s,t])=>do
    let f ← decodeDF f
    let s ← decodeTerm s
    let t ← decodeTerm t
    pure (.imp (.eq s t) (.imp (instAny f s) (instAny f t)))
  | (9,[i])=>PeanoAxioms[i]?
  | (10,[f])=>do
    let f ← decodeDF f
    pure (inductionSentence f)
  | (11,[i])=>do
    let f ← prev[i]?
    pure (.all f)
  | (12,[f,t])=>do
    let f ← decodeDF f
    let t ← decodeTerm t
    pure (.imp (.all f) (instAny f t))
  | (13,[f,g])=>do
    let f ← decodeDF f
    let g ← decodeDF g
    pure (.imp (.all (.imp f g)) (.imp (.all f) (.all g)))
  | (14,[f,g])=>do
    let f ← decodeDF f
    let g ← decodeDF g
    pure (.imp (.all (.imp (liftFormula f) g)) (.imp f (.all g)))
  | (15,[f,t])=>do
    let f ← decodeDF f
    let t ← decodeTerm t
    pure (.imp (instAny f t) (.ex f))
  | (16,[f])=>do
    let f ← decodeDF f
    pure (.imp (.neg (.all (.neg f))) (.ex f))
  | (17,[f])=>do
    let f ← decodeDF f
    pure (.imp (.ex f) (.neg (.all (.neg f))))
  | _=>none

-- An inverse-rank unary-op bound is not needed: decoding of every term
-- and formula operand is the exact historical Gödel decoder.
def checked (prev:List DFormula):Prop:=∀ (i:Nat) (f:DFormula), prev[i]?=some f→Nonempty (PAProof f)
noncomputable def checked_get {prev:List DFormula} {i:Nat} {f:DFormula} (h:checked prev) (hg:prev[i]?=some f):PAProof f :=
  Classical.choice (h i f hg)

theorem checkLine_sound {prev:List DFormula} (h:checked prev) (l:Line) {f:DFormula}
  (hf:checkLine prev l=some f):Nonempty (PAProof f):=by
  unfold checkLine at hf
  split at hf
  · rename_i x
    cases q:decodeDF x <;> simp [q] at hf
    subst f; exact ⟨.ident _⟩
  · rename_i a b
    cases qa:decodeDF a <;> cases qb:decodeDF b <;> simp [qa,qb] at hf
    subst f;exact ⟨.k _ _⟩
  · rename_i a b c
    cases qa:decodeDF a <;> cases qb:decodeDF b <;> cases qc:decodeDF c <;> simp [qa,qb,qc] at hf
    subst f; exact ⟨.s _ _ _⟩
  · rename_i a
    cases qa:decodeDF a <;> simp [qa] at hf
    subst f; exact ⟨.dn _⟩
  · rename_i a
    cases qa:decodeDF a <;> simp [qa] at hf
    subst f; exact ⟨.dn_intro _⟩
  · rename_i i
    split at hf
    · rename_i a b eq
      simp at hf
      subst f; exact ⟨.contra _ _ (checked_get h eq)⟩
    · simp at hf
  · rename_i i j
    split at hf
    · rename_i a b c qi qj
      split at hf
      · rename_i e
        simp at hf
        subst f; subst c
        exact ⟨.mp (checked_get h qi) (checked_get h qj)⟩
      · simp at hf
    · simp at hf
  · rename_i t
    cases ht:decodeTerm t <;> simp [ht] at hf
    subst f; exact ⟨.refl _⟩
  · rename_i a s t
    cases ha:decodeDF a <;> cases hs:decodeTerm s <;> cases ht:decodeTerm t <;> simp [ha,hs,ht] at hf
    subst f; exact ⟨.eq_sub _ _ _⟩
  · exact ⟨.peano _ (List.mem_of_getElem? hf)⟩
  · rename_i a
    cases ha:decodeDF a <;> simp [ha] at hf
    subst f; exact ⟨.induction _⟩
  · rename_i i
    cases hi:prev[i]? <;> simp [hi] at hf
    subst f; exact ⟨.all_intro (checked_get h hi)⟩
  · rename_i a t
    cases ha:decodeDF a <;> cases ht:decodeTerm t <;> simp [ha,ht] at hf
    subst f; exact ⟨.all_elim _ _⟩
  · rename_i a b
    cases ha:decodeDF a <;> cases hb:decodeDF b <;> simp [ha,hb] at hf
    subst f; exact ⟨.all_distrib _ _⟩
  · rename_i a b
    cases ha:decodeDF a <;> cases hb:decodeDF b <;> simp [ha,hb] at hf
    subst f; exact ⟨.all_shift _ _⟩
  · rename_i a t
    cases ha:decodeDF a <;> cases ht:decodeTerm t <;> simp [ha,ht] at hf
    subst f; exact ⟨.ex_intro _ _⟩
  · rename_i a
    cases ha:decodeDF a <;> simp [ha] at hf
    subst f; exact ⟨.ex_dual _⟩
  · rename_i a
    cases ha:decodeDF a <;> simp [ha] at hf
    subst f; exact ⟨.ex_dual_rev _⟩
  · simp at hf

def runLines (prev:List DFormula):List Line→Option (List DFormula)
  | []=>some prev
  | l::ls=>do
    let f ← checkLine prev l
    runLines (f::prev) ls

theorem runLines_sound {prev out:List DFormula} (h:checked prev) {ls:List Line}
  (hr:runLines prev ls=some out):checked out:=by
  induction ls generalizing prev with
  | nil => simp [runLines] at hr; subst out;exact h
  | cons l ls ih=>
    cases he:checkLine prev l <;> simp [runLines,he] at hr
    rename_i f
    apply ih (prev:=f::prev) _ hr
    intro i g hg
    cases i with
    | zero=>simp at hg;subst g; exact checkLine_sound h l he
    | succ i=>exact h i g (by simpa using hg)

def checkProof (ls:List Line) (c:Nat):Bool:=
  match runLines [] ls with
  | some (f::_)=>decide (gnumDF f=c)
  | _=>false

theorem checkProof_sound {ls:List Line} {f:DFormula} (h:checkProof ls (gnumDF f)=true):
    Nonempty (PAProof f):=by
  unfold checkProof at h
  split at h
  · rename_i out g gs he
    have hg:gnumDF g=gnumDF f:=of_decide_eq_true h
    have hg':g=f:=by
      have :=congrArg decodeDF hg
      simpa only [decodeDF_gnumDF,Option.some.injEq] using this
    subst g
    exact runLines_sound (prev:=[]) (by simp [checked]) he 0 f rfl
  · simp at h

#print axioms checkLine_sound
#print axioms runLines_sound
#print axioms checkProof_sound
end ATG.PAResearch.L2677
