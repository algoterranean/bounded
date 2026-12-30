import PlusKernel2709
namespace ATG.PAResearch.L2709
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2669 ATG.PAResearch.L2677 ATG.PAResearch.L2701
set_option maxHeartbeats 3000000
def checkedPlus (prev:List DFormula):Prop:=∀ (i:Nat) (f:DFormula), prev[i]?=some f→Nonempty (PAProofPlus f)
noncomputable def checkedPlus_get {prev:List DFormula} {i:Nat} {f:DFormula} (h:checkedPlus prev) (hg:prev[i]?=some f):PAProofPlus f :=
  Classical.choice (h i f hg)

theorem checkLinePlus_sound {prev:List DFormula} (h:checkedPlus prev) (l:Line) {f:DFormula}
  (hf:checkLinePlus prev l=some f):Nonempty (PAProofPlus f):=by
  by_cases ht:l.1=18
  · unfold checkLinePlus at hf
    rw [if_pos ht] at hf
    unfold classicalBody at hf
    split at hf
    · unfold ATG.PAResearch.L2693.map2O at hf
      cases ha:ATG.PAResearch.L2693.fArg 0 (prev,l.2) <;>
        cases hb:ATG.PAResearch.L2693.fArg 1 (prev,l.2) <;> simp [ha,hb] at hf
      subst f; exact ⟨.classicalC _ _⟩
    · contradiction
  · rw [checkLinePlus_old prev l ht] at hf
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
        subst f; exact ⟨.contra _ _ (checkedPlus_get h eq)⟩
      · simp at hf
    · rename_i i j
      split at hf
      · rename_i a b c qi qj
        split at hf
        · rename_i e
          simp at hf
          subst f; subst c
          exact ⟨.mp (checkedPlus_get h qi) (checkedPlus_get h qj)⟩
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
      subst f; exact ⟨.all_intro (checkedPlus_get h hi)⟩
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

def runLinesPlus (prev:List DFormula):List Line→Option (List DFormula)
  | []=>some prev
  | l::ls=>do
    let f ← checkLinePlus prev l
    runLinesPlus (f::prev) ls

theorem runLinesPlus_sound {prev out:List DFormula} (h:checkedPlus prev) {ls:List Line}
  (hr:runLinesPlus prev ls=some out):checkedPlus out:=by
  induction ls generalizing prev with
  | nil => simp [runLinesPlus] at hr; subst out;exact h
  | cons l ls ih=>
    cases he:checkLinePlus prev l <;> simp [runLinesPlus,he] at hr
    rename_i f
    apply ih (prev:=f::prev) _ hr
    intro i g hg
    cases i with
    | zero=>simp at hg;subst g; exact checkLinePlus_sound h l he
    | succ i=>exact h i g (by simpa using hg)

def checkProofPlus (ls:List Line) (c:Nat):Bool:=
  match runLinesPlus [] ls with
  | some (f::_)=>decide (gnumDF f=c)
  | _=>false

theorem checkProofPlus_sound {ls:List Line} {f:DFormula} (h:checkProofPlus ls (gnumDF f)=true):
    Nonempty (PAProofPlus f):=by
  unfold checkProofPlus at h
  split at h
  · rename_i out g gs he
    have hg:gnumDF g=gnumDF f:=of_decide_eq_true h
    have hg':g=f:=by
      have :=congrArg decodeDF hg
      simpa only [decodeDF_gnumDF,Option.some.injEq] using this
    subst g
    exact runLinesPlus_sound (prev:=[]) (by simp [checkedPlus]) he 0 f rfl
  · simp at h


#print axioms checkLinePlus_sound
#print axioms runLinesPlus_sound
#print axioms checkProofPlus_sound
end ATG.PAResearch.L2709
