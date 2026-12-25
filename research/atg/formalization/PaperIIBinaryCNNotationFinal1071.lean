import PaperIIBinaryCNNotationCore1071

namespace ATG.PaperII.BinaryCNNotationFinal1071
open ATG.PaperII.BinaryCNShift1071 ATG.PaperII.BinaryCNCompare1071 ATG.PaperII.BinaryCNTerm1071
open ATG.PaperII.BinaryCNGates1071 ATG.PaperII.BinaryCNBase1071 ATG.PaperII.BinaryCNNotation1071 ATG.PaperII.BinaryCNNotationCore1071
open ATG.BinaryPVCut ATG.BinaryPVGrammarBits
open ATG.GrammarVPVSorted ATG.GrammarVPVSchemes ATG.GrammarVPVFormation
open ATG.GrammarVPVFormedPower ATG.GrammarVPVLanguage ATG.GrammarVPVAxiomSchemas
open ATG.GrammarVPVCodedSubstitution ATG.GrammarVPVBase
open ATG.CanonicalStrings ATG.NonstandardStrings
noncomputable section
set_option maxHeartbeats 1800000

theorem bound_exact {n:Nat}(B:ATG.BinaryPVFormation.Code (n+1))(b:C (n+1))(br:Rep B b)
    (y j t z:Nat)(x:ATG.BinaryPVFormation.Args n)(hz:z≤ev B (bp (pre y t) x)):
    z.bits.length≤(capBound b).op.run (extend j (args (bp y x))) := by
  rw [capBound,bpow_run]
  change z.bits.length ≤ (2+(bsum (fun (l:Fin (n+1))=>Base.sizeVar l.succ)).op.run (extend j (args (bp y x))))^_
  rw [bsum_run]
  have h := (realizeCode b).bound (args (bp (pre y t) x))
  change ((realizeCode b).run (args (bp (pre y t) x))).val.length≤_
    at h
  rw [br _] at h
  apply (Nat.size_le_size hz : z.size≤(ev B (bp (pre y t) x)).size) |>.trans ?_ |> (fun h=> by simpa only [Nat.size_eq_bits_len] using h)
  rw [←Nat.size_eq_bits_len]
  apply h.trans
  apply Nat.pow_le_pow_left _ _
  apply Nat.add_le_add_left
  apply Finset.sum_le_sum
  intro l _
  cases l using Fin.cases with
  | zero=>
    change (pre y t).bits.length≤y.bits.length
    rw [Nat.size_eq_bits_len,Nat.size_eq_bits_len]
    exact Nat.size_le_size (pre_le _ _)
  | succ l=>rfl

theorem trunc_exact (a t:Nat)(h:a.bits.length≤t):truncate (str a) t=str a := by
  apply Subtype.ext
  change trim (a.bits.take t)=a.bits
  rw [List.take_of_length_le h,trim_of_canon _ (bits_canon _)]

theorem notation_rep {n:Nat}(G:ATG.BinaryPVFormation.Code n)(H0 H1:ATG.BinaryPVFormation.Code (n+2))(B:ATG.BinaryPVFormation.Code (n+1))
    (g:C n)(h0 h1:C (n+2))(b:C (n+1))(gr:Rep G g)(h0r:Rep H0 h0)(h1r:Rep H1 h1)(br:Rep B b):
    Rep (.notation G H0 H1 B) (notationCode g h0 h1 b) := by
  intro X
  let y := X 0
  let x := ATG.BinaryPVFormation.tail X
  have hx : bp y x=X := by funext l;cases l using Fin.cases <;> rfl
  let r := ATG.BinaryPVFormation.recValue (ev G) (ev H0) (ev H1) (ev B) x
  have hr : ∀ j≤y.size,(realizeCode (loop g h0 h1 b)).run (extend j (args (bp y x)))=str (r (pre y j)) := by
    intro j
    induction j with
    | zero=>
      intro _
      change (realizeCode (wrap (baseT g b))).run (args (bp y x))=_
      rw [wrap_exact,base_exact G B g b gr br,pre_zero]
      unfold r
      rw [ATG.BinaryPVFormation.recValue]
      simp
    | succ j ih=>
      intro hj
      change truncate ((realizeCode (wrap (stepT h0 h1 b))).run
        (extendSort Ty.str ((realizeCode (loop g h0 h1 b)).run (extend j (args (bp y x)))) (extend j (args (bp y x))))) ((capBound b).op.run (extend j (args (bp y x))))=_
      rw [ih (by omega),wrap_exact]
      change truncate (eval (stepEnv y j (r (pre y j)) x) (realizeTerm (stepT h0 h1 b))) _=_
      rw [step_exact H0 H1 B h0 h1 b h0r h1r br]
      have hh : r (pre y (j+1))=ATG.BinaryPVFormation.capValue
          ((if pre y (j+1)%2=0 then ev H0 else ev H1) (bp (r (pre y j)) (bp (pre y j) x))) (ev B (bp (pre y (j+1)) x)) := by
        unfold r
        rw [ATG.BinaryPVFormation.recValue,dif_neg (pre_pos y j (by omega)),pre_half y j (by omega)]
      rw [←hh]
      apply trunc_exact
      apply bound_exact B b br y j (j+1) _ x
      exact ATG.BinaryPVFormation.recValue_bound _ _ _ _ _ _
  rw [←hx]
  change ((realizeCode (notationCode g h0 h1 b)).run (args (bp y x))).val=(r y).bits
  rw [notationCode,wrap_exact]
  have he : (fun l=>eval (args (bp y x)) (realizeTerm ((Fin.cases (motive:=fun j=>CTerm (n+1) (SS (n+1)) (prepend (SS (n+1)) j)) (clen (.var 0)) CTerm.var) l)))=
      extend y.size (args (bp y x)) := by
    funext l
    cases l using Fin.cases with
    | zero=>exact Nat.size_eq_bits_len y
    | succ l=>rfl
  change ((realizeCode (loop g h0 h1 b)).run _).val=_
  rw [he,hr _ (by omega),pre_final]
  rfl

#print axioms bound_exact
#print axioms notation_rep
end
end ATG.PaperII.BinaryCNNotationFinal1071
