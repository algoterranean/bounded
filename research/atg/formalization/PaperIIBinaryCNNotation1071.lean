import Mathlib.Tactic.FinCases
import PaperIIBinaryCNGates1071
import PaperIIBinaryCNPrimitives1071

namespace ATG.PaperII.BinaryCNNotation1071
open ATG.PaperII.BinaryCNShift1071 ATG.PaperII.BinaryCNCompare1071 ATG.PaperII.BinaryCNTerm1071
open ATG.PaperII.BinaryCNGates1071 ATG.PaperII.BinaryCNBase1071
open ATG.BinaryPVCut ATG.BinaryPVGrammarBits
open ATG.GrammarVPVSorted ATG.GrammarVPVSchemes ATG.GrammarVPVFormation
open ATG.GrammarVPVFormedPower ATG.GrammarVPVLanguage ATG.GrammarVPVAxiomSchemas
open ATG.GrammarVPVCodedSubstitution ATG.GrammarVPVBase
open ATG.CanonicalStrings ATG.NonstandardStrings
noncomputable section
set_option maxHeartbeats 1600000

def pre (y j:Nat):Nat:=y/2^(y.size-j)
theorem pre_zero (y:Nat):pre y 0=0 := Nat.div_eq_of_lt (Nat.lt_size_self y)
theorem pre_final (y:Nat):pre y y.size=y := by simp [pre]
theorem pre_le (y j:Nat):pre y j≤y := Nat.div_le_self _ _
theorem pre_half (y j:Nat)(h:j<y.size):pre y (j+1)/2=pre y j := by
  unfold pre
  rw [Nat.div_div_eq_div_mul,←Nat.pow_succ]
  congr 2; omega
theorem pre_pos (y j:Nat)(h:j<y.size):pre y (j+1)≠0 := by
  have hy : y≠0 := by intro hh; subst y; simp at h
  have hh : 2^(y.size-1)≤y := by
    exact Nat.le_of_not_gt (fun hl=>by
      have := Nat.size_le.mpr hl
      omega)
  have hd : 2^(y.size-(j+1))≤y := (Nat.pow_le_pow_right (by decide) (by omega)).trans hh
  exact Nat.ne_of_gt (Nat.div_pos hd (Nat.pow_pos (by decide)))

def subT {k:Nat}{ctx:Fin k→Ty}(a b:CTerm k ctx .num):CTerm k ctx .num := .app subCode ![a,b]
def prefixT {k:Nat}{ctx:Fin k→Ty}(y:CTerm k ctx .str)(j:CTerm k ctx .num):CTerm k ctx .str :=
  dropT (subT (clen y) j) y

theorem prefixT_exact {k:Nat}{ctx:Fin k→Ty}(x:Env ctx)
    (y:CTerm k ctx .str)(j:CTerm k ctx .num)(a i:Nat)
    (hy:eval x (realizeTerm y)=str a)(hj:eval x (realizeTerm j)=i):
    eval x (realizeTerm (prefixT y j))=str (pre a i) := by
  have hsub : eval x (realizeTerm (subT (clen y) j))=a.size-i := by
    change (realizeCode subCode).run (fun l=>eval x (realizeTerm (![clen y,j] l)))=_
    have he : (fun l=>eval x (realizeTerm (![clen y,j] l)))=![a.size,i] := by
      funext l
      fin_cases l
      · change (eval x (realizeTerm (clen y)))=a.size
        change (eval x (realizeTerm y)).val.length=_
        rw [hy];exact Nat.size_eq_bits_len _
      · exact hj
    rw [he,sub_exact]
  change (realizeCode dropCode).run (fun l=>eval x (realizeTerm ((Fin.cases (motive:=fun l=>CTerm k ctx (Mix l)) (subT (clen y) j) (fun _=>y)) l)))=_
  have he : (fun l=>eval x (realizeTerm ((Fin.cases (motive:=fun l=>CTerm k ctx (Mix l)) (subT (clen y) j) (fun _=>y)) l)))=extend (a.size-i) (fun _=>str a) := by
    funext l
    cases l using Fin.cases with
    | zero=>exact hsub
    | succ l=>rw [Fin.eq_zero l];exact hy
  rw [he]
  apply Subtype.ext
  exact drop_exact _ _

def capT {k:Nat}{ctx:Fin k→Ty}(a b:CTerm k ctx .str):CTerm k ctx .str := .app gateCapCode ![a,b]
def chooseT {k:Nat}{ctx:Fin k→Ty}(v a b:CTerm k ctx .str):CTerm k ctx .str := .app chooseCode ![v,a,b]

theorem capT_exact {k:Nat}{ctx:Fin k→Ty}(x:Env ctx)(a b:CTerm k ctx .str)(u v:Nat)
    (ha:eval x (realizeTerm a)=str u)(hb:eval x (realizeTerm b)=str v):
    eval x (realizeTerm (capT a b))=str (ATG.BinaryPVFormation.capValue u v):=by
  change (realizeCode gateCapCode).run (fun l=>eval x (realizeTerm (![a,b] l)))=_
  have he : (fun l=>eval x (realizeTerm (![a,b] l)))=![str u,str v] := by
    funext l
    fin_cases l
    · exact ha
    · exact hb
  rw [he,gateCap_exact]

theorem chooseT_exact {k:Nat}{ctx:Fin k→Ty}(x:Env ctx)(t a b:CTerm k ctx .str)(u v w:Nat)
    (ht:eval x (realizeTerm t)=str u)(ha:eval x (realizeTerm a)=str v)(hb:eval x (realizeTerm b)=str w):
    eval x (realizeTerm (chooseT t a b))=str (if u%2=1 then w else v):=by
  change (realizeCode chooseCode).run (fun l=>eval x (realizeTerm (![t,a,b] l)))=_
  have he : (fun l=>eval x (realizeTerm (![t,a,b] l)))=![str u,str v,str w] := by
    funext l
    fin_cases l
    · exact ht
    · exact ha
    · exact hb
  rw [he,choose_exact]

#print axioms pre_half
#print axioms pre_pos
#print axioms prefixT_exact
#print axioms capT_exact
#print axioms chooseT_exact
end
end ATG.PaperII.BinaryCNNotation1071
