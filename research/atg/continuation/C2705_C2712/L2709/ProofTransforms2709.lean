import PlusNumericExact2709
namespace ATG.PAResearch.L2709
open PNP.Meta.PA Primrec ATG.PAResearch.L2677 ATG.PAResearch.L2701 ATG.PAResearch.L2669
set_option maxHeartbeats 2000000

-- Successful lookup is unchanged when older lines are appended.
theorem lookup_append_some {xs tail:List DFormula} {i:Nat} {f:DFormula}
    (h:xs[i]?=some f):(xs++tail)[i]?=some f:=by
  have hi:i<xs.length:=List.getElem?_eq_some_iff.mp h |>.1
  simpa [List.getElem?_append_left hi] using h

theorem oldLine_prefix {prev tail:List DFormula} {l:Line} {f:DFormula}
    (h:checkLine prev l=some f):checkLine (prev++tail) l=some f:=by
  unfold checkLine at h ⊢
  split at h
  · exact h
  · exact h
  · exact h
  · exact h
  · exact h
  · rename_i i
    split at h
    · rename_i a b he
      rw [lookup_append_some he]
      exact h
    · simp at h
  · rename_i i j
    split at h
    · rename_i a b c hi hj
      rw [lookup_append_some hi,lookup_append_some hj]
      exact h
    · simp at h
  · exact h
  · exact h
  · exact h
  · exact h
  · rename_i i
    cases he:prev[i]? with
    | none=>simp [he] at h
    | some f=>rw [lookup_append_some he];simpa [he] using h
  · exact h
  · exact h
  · exact h
  · exact h
  · exact h
  · exact h
  · exact h

theorem plusLine_prefix {prev tail:List DFormula} {l:Line} {f:DFormula}
    (h:checkLinePlus prev l=some f):checkLinePlus (prev++tail) l=some f:=by
  by_cases ht:l.1=18
  · simp only [checkLinePlus,ht,if_pos] at h ⊢
    -- classicalBody only reads the literal operand list, not prior lines.
    exact h
  · rw [checkLinePlus_old _ _ ht] at h ⊢
    exact oldLine_prefix h

theorem runPlus_prefix {prev out tail:List DFormula} {ls:List Line}
    (h:runLinesPlus prev ls=some out):
    runLinesPlus (prev++tail) ls=some (out++tail):=by
  induction ls generalizing prev with
  | nil=>simp [runLinesPlus] at h;subst out;rfl
  | cons l ls ih=>
    cases he:checkLinePlus prev l <;> simp [runLinesPlus,he] at h
    rename_i f
    have he':checkLinePlus (prev++tail) l=some f:=plusLine_prefix he
    simp only [runLinesPlus,he',Option.bind_some]
    exact ih h

theorem runPlus_length {prev out:List DFormula} {ls:List Line}
    (h:runLinesPlus prev ls=some out):out.length=prev.length+ls.length:=by
  induction ls generalizing prev with
  | nil=>simp [runLinesPlus] at h;subst out;simp
  | cons l ls ih=>
    cases he:checkLinePlus prev l <;> simp [runLinesPlus,he] at h
    rename_i f
    have hh:=ih h
    simp at hh ⊢
    omega

def mergeLines (p q:List Line):List Line:=p++q++[(6,[q.length,0])]

theorem mergeLines_correct {p q:List Line} {f g:DFormula}
    (hp:checkProofPlus p (gnumDF (.imp f g))=true)
    (hq:checkProofPlus q (gnumDF f)=true):
    checkProofPlus (mergeLines p q) (gnumDF g)=true:=by
  unfold checkProofPlus at hp hq
  split at hp
  · rename_i _ a r hp'
    split at hq
    · rename_i _ b s hq'
      have ha:a=.imp f g:=by
        have e:=congrArg decodeDF (of_decide_eq_true hp)
        simpa only [decodeDF_gnumDF,Option.some.injEq] using e
      have hb:b=f:=by
        have e:=congrArg decodeDF (of_decide_eq_true hq)
        simpa only [decodeDF_gnumDF,Option.some.injEq] using e
      subst a;subst b
      have hqpre:runLinesPlus ((.imp f g)::r) q=some (f::s++(.imp f g::r)):=by
        simpa using (runPlus_prefix (tail:=.imp f g::r) hq')
      have hrun:runLinesPlus [] (p++q)=some (f::s++(.imp f g::r)):=by
        rw [runPlus_append,hp'];exact hqpre
      have hlen:=runPlus_length hq'
      have hl:q.length=s.length+1:=by simp at hlen;omega
      have hm:checkLinePlus (f::s++(.imp f g::r)) (6,[q.length,0])=some g:=by
        rw [hl]
        simp [checkLinePlus,checkLine]
      have hfinal:=runPlus_add_line hrun hm
      unfold mergeLines checkProofPlus; rw [hfinal]; simp
    · simp at hq
  · simp at hp

def mergeCodes (p q:Nat):Nat:=
  Encodable.encode (mergeLines (Denumerable.ofNat (List Line) p) (Denumerable.ofNat (List Line) q))

theorem mergeLines_PR:Primrec₂ mergeLines:=
  (list_append.comp (list_append.comp fst snd)
    (list_cons.comp (Primrec.pair (const 6) (list_cons.comp (list_length.comp snd) (const [0]))) (const []))).to₂
theorem mergeCodes_PR:Primrec₂ mergeCodes:=
  (Primrec.encode.comp (mergeLines_PR.comp ((Primrec.ofNat (List Line)).comp fst)
    ((Primrec.ofNat (List Line)).comp snd))).to₂

theorem mergeCodes_correct {p q:Nat} {f g:DFormula}
    (hp:numericProofPlus p (gnumDF (.imp f g))=true)
    (hq:numericProofPlus q (gnumDF f)=true):
    numericProofPlus (mergeCodes p q) (gnumDF g)=true:=by
  simp [numericProofPlus,checkNumericPlus_exact] at hp hq
  have h:=mergeLines_correct hp hq
  simpa [numericProofPlus,mergeCodes,checkNumericPlus_exact] using h

#print axioms plusLine_prefix
#print axioms runPlus_prefix
#print axioms mergeLines_correct
#print axioms mergeCodes_PR
#print axioms mergeCodes_correct
end ATG.PAResearch.L2709
