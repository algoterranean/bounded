import LengthModel3446

namespace G3486
open G3446 ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATG.BinaryPVFOL ATG.BinaryPVGrammarBits ATG.BinaryPVLiteralGrammar
noncomputable section
set_option maxHeartbeats 3000000

def fullMagnitude (P:Structure):Model where
  Num:=P.Carrier
  Str:=P.Carrier
  zero:=smallZero P
  one:=smallOne P
  add:=plus P
  mul:=times P
  length:=L P
  le:=P.le
  bit:=fun a b=>P.func bitCode ![b,a]=smallOne P

def extendNum {P:Structure}{H:SmallFacts P}(n:NEnv (lenModel P H)):NEnv (fullMagnitude P):=
  fun i=>(n i).val

theorem evalTerm_extend {P:Structure}{H:SmallFacts P}
    (n:NEnv (lenModel P H))(s:SEnv (lenModel P H))(t:NTerm):
    evalTerm (fullMagnitude P) (extendNum n) s t=
      (evalTerm (lenModel P H) n s t).val := by
  induction t with
  | zero | one | var | length=>rfl
  | add t u ht hu=>
    change plus P (evalTerm (fullMagnitude P) (extendNum n) s t) (evalTerm (fullMagnitude P) (extendNum n) s u) = _
    rw [ht,hu];rfl
  | mul t u ht hu=>
    change times P (evalTerm (fullMagnitude P) (extendNum n) s t) (evalTerm (fullMagnitude P) (extendNum n) s u) = _
    rw [ht,hu];rfl

theorem extend_push {P:Structure}{H:SmallFacts P}(n:NEnv (lenModel P H))(a:(lenModel P H).Num):
    extendNum (ATG.TwoSorted.push a n)=ATG.TwoSorted.push a.val (extendNum n):=by
  funext i;cases i <;> rfl

-- No big-model comprehension or induction: old bounded formula truth
-- is absolute for free numerical parameters in the length image.
theorem bounded_magnitude_absolute {P:Structure}{H:SmallFacts P}(p:Formula):
    ∀ (n:NEnv (lenModel P H))(s:SEnv (lenModel P H)),
      Eval (fullMagnitude P) (extendNum n) s p ↔ Eval (lenModel P H) n s p := by
  induction p with
  | falsum | truth | strEq=>intros;rfl
  | eq a b=>
    intro n s
    simp only [Eval,evalTerm_extend]
    exact ⟨Subtype.ext,fun h=>congrArg Subtype.val h⟩
  | le a b | bit a b=>
    intro n s
    simp only [Eval,evalTerm_extend]
    rfl
  | not p ih=>intro n s;exact not_congr (ih n s)
  | and p q hp hq=>intro n s;exact and_congr (hp n s) (hq n s)
  | or p q hp hq=>intro n s;exact or_congr (hp n s) (hq n s)
  | implies p q hp hq=>intro n s;exact imp_congr (hp n s) (hq n s)
  | allLE t p ih=>
    intro n s
    simp only [Eval,evalTerm_extend]
    constructor
    · intro h x hx
      have hh:=h x.val hx
      rw [←extend_push n x] at hh
      exact (ih _ _).mp hh
    · intro h x hx
      let y:(lenModel P H).Num:=⟨x,H.down x _ hx (evalTerm (lenModel P H) n s t).property⟩
      have hh:Eval (lenModel P H) (ATG.TwoSorted.push y n) s p:=h y hx
      have he:Eval (fullMagnitude P) (extendNum (ATG.TwoSorted.push y n)) s p:=(ih _ _).mpr hh
      rw [extend_push n y] at he
      exact he
  | someLE t p ih=>
    intro n s
    simp only [Eval,evalTerm_extend]
    constructor
    · rintro ⟨x,hx,hp⟩
      let y:(lenModel P H).Num:=⟨x,H.down x _ hx (evalTerm (lenModel P H) n s t).property⟩
      have he:Eval (fullMagnitude P) (extendNum (ATG.TwoSorted.push y n)) s p:=by rw [extend_push n y];exact hp
      exact ⟨y,hx,(ih _ _).mp he⟩
    · rintro ⟨y,hy,hp⟩
      have he:Eval (fullMagnitude P) (extendNum (ATG.TwoSorted.push y n)) s p:=(ih _ _).mpr hp
      rw [extend_push n y] at he
      exact ⟨y.val,hy,he⟩

theorem big_bounded_paid {P:Structure}{H:SmallFacts P}(p:Formula)
    (n:NEnv (fullMagnitude P))(s:SEnv (fullMagnitude P))
    (hn:∀i,small P (n i)):
    Eval (fullMagnitude P) n s p↔Eval (lenModel P H) (fun i=>⟨n i,hn i⟩) s p :=
  @bounded_magnitude_absolute P H p (fun i=>⟨n i,hn i⟩) s

#print axioms evalTerm_extend
#print axioms extend_push
#print axioms bounded_magnitude_absolute
#print axioms big_bounded_paid
end
end G3486
