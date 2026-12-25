import PaperISparseRecord1074
import TwoSortedProof

/-! Closed literal sparse H_s and T_s. The reference table is a fixed
word, inserted as an exact literal bounded string identity rather than
an external predicate. Separate candidate and reference metadata clocks. -/
namespace PaperI.SparseSyntax1074
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.TransitionProof
open PaperI.SparseRecord1074 PaperI.SparseCutTrace1073
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

def literalBits (w:Bits)(j:Nat):Formula:=
  match w with
  | []=>.truth
  | b::r=>.and (if b then .bit (natTerm j) 0 else .not (.bit (natTerm j) 0)) (literalBits r (j+1))
def literalWord (w:Bits):Formula:=.and (.eq (.length 0) (natTerm w.length)) (literalBits w 0)

def markedGuard:Formula:=
  .someLE (.length 0) (.and (.eq (.length 0) (.add (.var 0) .one)) (.bit (.var 0) 0))
def positive:Formula:=.not (.eq (.var 0) .zero)

def powTerm (n:NTerm):Nat→NTerm
  | 0=>.one
  | d+1=>.mul n (powTerm n d)

def baseTerm:NTerm:=.add (.var 4) (.add .one .one)
def clockTerms (s a:Nat):Formula:=
  .and (.eq (.var 5) (.mul (.var 7) (powTerm baseTerm s))) (.eq (.var 6) (powTerm baseTerm a))

def candidateN:NSub:=fun j=>.var (if j=0 then 0 else if j=1 then 1 else if j=2 then 4 else 5)
def referenceN:NSub:=fun j=>.var (if j=0 then 2 else if j=1 then 3 else if j=2 then 4 else 6)
def candidateS:SSub:=fun j=>if j=0 then 3 else if j=1 then 1 else 2
def referenceS:SSub:=fun j=>if j=0 then 4 else if j=1 then 0 else 2

def cand (p:Formula):Formula:=subBound candidateN candidateS p
def ref (p:Formula):Formula:=subBound referenceN referenceS p

def common (s a:Nat):Formula:=.and (clockTerms s a) (.and (cand record) (ref record))
def yesAgree:Formula:=.and (.implies (cand (flag true)) (ref (flag true))) (.implies (ref (flag true)) (cand (flag true)))
def failMatrix (s a:Nat):Formula:=.and (common s a) (.and (ref terminal) (.or (.not (cand terminal)) (.not yesAgree)))
def totalMatrix (s a:Nat):Formula:=.and (common s a) (.and (ref terminal) (.and (cand terminal) yesAgree))

def outerN (j:Nat):NTerm:=.var (min j 7)
def outerS (j:Nat):Nat:=min j 4

def someNum : Nat→FullFormula→FullFormula
  | 0,p=>p
  | i+1,p=>.someN (someNum i p)

def Hbody (s a:Nat):FullFormula:=
  .allS (.allN (.implies (.bounded positive)
    (.someS (.someS (.someS (someNum 7 (.bounded (subBound outerN outerS (failMatrix s a)))))))))

def Tbody (s a:Nat):FullFormula:=
  .someS (.someN (.and (.bounded positive)
    (.allS (.implies (.bounded markedGuard)
      (.someS (.someS (someNum 7 (.bounded (subBound outerN outerS (totalMatrix s a))))))))))

def H (s a:Nat)(R:Bits):FullFormula:=.someS (.and (.bounded (literalWord R)) (Hbody s a))
def T (s a:Nat)(R:Bits):FullFormula:=.someS (.and (.bounded (literalWord R)) (Tbody s a))

def nEnv (M:Model)(q b r w n t u c:M.Num):NEnv M:=fun j=>
  if j=0 then q else if j=1 then b else if j=2 then r else if j=3 then w else if j=4 then n else if j=5 then t else if j=6 then u else c
def sEnv (M:Model)(E Z F R W:M.Str):SEnv M:=fun j=>
  if j=0 then W else if j=1 then Z else if j=2 then F else if j=3 then E else R
def dynNEnv (M:Model)(q b n t:M.Num):NEnv M:=fun j=>if j=0 then q else if j=1 then b else if j=2 then n else t
def dynSEnv (M:Model)(E Z F:M.Str):SEnv M:=fun j=>if j=0 then E else if j=1 then Z else F
def Guard (M:Model)(F:M.Str):Prop:=∃ n:M.Num,M.le n (M.length F)∧M.length F=M.add n M.one∧M.bit n F

def Lit (M:Model)(R:M.Str)(w:Bits):Prop:=Eval M (fun _=>M.zero) (fun _=>R) (literalWord w)
def Verdict (M:Model)(q b n t:M.Num)(E Z F:M.Str)(v:Bool):Prop:=
  Eval M (dynNEnv M q b n t) (dynSEnv M E Z F) (flag v)
def ValidRecord (M:Model)(q b n t:M.Num)(E Z F:M.Str):Prop:=
  Eval M (dynNEnv M q b n t) (dynSEnv M E Z F) record
def Term (M:Model)(q b n t:M.Num)(E Z F:M.Str):Prop:=
  Verdict M q b n t E Z F true ∨ Verdict M q b n t E Z F false
def powM (M:Model)(x:M.Num):Nat→M.Num
  | 0=>M.one
  | d+1=>M.mul x (powM M x d)
def clk (M:Model)(n c:M.Num)(d:Nat):M.Num:=M.mul c (powM M (M.add n (M.add M.one M.one)) d)
def rclk (M:Model)(n:M.Num)(a:Nat):M.Num:=powM M (M.add n (M.add M.one M.one)) a

def Failure (M:Model)(s a:Nat)(E F R:M.Str)(c:M.Num):Prop:=
  ∃ q b r w n:M.Num,∃ Z W:M.Str,
    ValidRecord M q b n (clk M n c s) E Z F ∧
    ValidRecord M r w n (rclk M n a) R W F ∧
    Term M r w n (rclk M n a) R W F ∧
    (¬Term M q b n (clk M n c s) E Z F ∨
      ¬(Verdict M q b n (clk M n c s) E Z F true↔Verdict M r w n (rclk M n a) R W F true))

def Success (M:Model)(s a:Nat)(E F R:M.Str)(c:M.Num):Prop:=
  ∃ q b r w n:M.Num,∃ Z W:M.Str,
    ValidRecord M q b n (clk M n c s) E Z F ∧
    ValidRecord M r w n (rclk M n a) R W F ∧
    Term M r w n (rclk M n a) R W F ∧
    Term M q b n (clk M n c s) E Z F ∧
    (Verdict M q b n (clk M n c s) E Z F true↔Verdict M r w n (rclk M n a) R W F true)

theorem litBits_env (M:Model)(w:Bits)(j:Nat)(n n':NEnv M)(s s':SEnv M)(h:s 0=s' 0):
    Eval M n s (literalBits w j)↔Eval M n' s' (literalBits w j):=by
  have hn:∀ k,evalTerm M n s (natTerm k)=evalTerm M n' s' (natTerm k):=by
    intro k;induction k <;>simp_all [natTerm,evalTerm]
  induction w generalizing j with
  | nil=>rfl
  | cons b r ih=>cases b <;>simp [literalBits,Eval,h,ih,hn]

theorem lit_env (M:Model)(w:Bits)(n n':NEnv M)(s s':SEnv M)(h:s 0=s' 0):
    Eval M n s (literalWord w)↔Eval M n' s' (literalWord w):=by
  have hn:∀ j,evalTerm M n s (natTerm j)=evalTerm M n' s' (natTerm j):=by
    intro j;induction j <;>simp_all [natTerm,evalTerm]
  simp [literalWord,Eval,evalTerm,hn,h,litBits_env M w 0 n n' s s' h]

theorem pow_eval (M:Model)(x:NTerm)(ν:NEnv M)(σ:SEnv M)(d:Nat):
    evalTerm M ν σ (powTerm x d)=powM M (evalTerm M ν σ x) d:=by
  induction d <;>simp_all [powTerm,powM,evalTerm]

theorem cand_eval (M:Model)(q b r w n t u c:M.Num)(E Z F R W:M.Str)(p:Formula):
    Eval M (nEnv M q b r w n t u c) (sEnv M E Z F R W) (cand p)↔
      Eval M (dynNEnv M q b n t) (dynSEnv M E Z F) p:=by
  rw [cand,eval_subBound]
  have hN:subNEnv M (nEnv M q b r w n t u c) (sEnv M E Z F R W) candidateN=dynNEnv M q b n t:=by
    funext j
    by_cases h0:j=0 <;>by_cases h1:j=1 <;>by_cases h2:j=2 <;>simp [subNEnv,nEnv,candidateN,dynNEnv,evalTerm,h0,h1,h2]
  have hS:subSEnv M (sEnv M E Z F R W) candidateS=dynSEnv M E Z F:=by
    funext j
    by_cases h0:j=0 <;>by_cases h1:j=1 <;>simp [subSEnv,sEnv,candidateS,dynSEnv,Function.comp_def,h0,h1]
  rw [hN,hS]

theorem ref_eval (M:Model)(q b r w n t u c:M.Num)(E Z F R W:M.Str)(p:Formula):
    Eval M (nEnv M q b r w n t u c) (sEnv M E Z F R W) (ref p)↔
      Eval M (dynNEnv M r w n u) (dynSEnv M R W F) p:=by
  rw [ref,eval_subBound]
  have hN:subNEnv M (nEnv M q b r w n t u c) (sEnv M E Z F R W) referenceN=dynNEnv M r w n u:=by
    funext j
    by_cases h0:j=0 <;>by_cases h1:j=1 <;>by_cases h2:j=2 <;>simp [subNEnv,nEnv,referenceN,dynNEnv,evalTerm,h0,h1,h2]
  have hS:subSEnv M (sEnv M E Z F R W) referenceS=dynSEnv M R W F:=by
    funext j
    by_cases h0:j=0 <;>by_cases h1:j=1 <;>simp [subSEnv,sEnv,referenceS,dynSEnv,Function.comp_def,h0,h1]
  rw [hN,hS]

theorem fail_eval (M:Model)(s a:Nat)(q b r w n t u c:M.Num)(E Z F R W:M.Str):
    Eval M (nEnv M q b r w n t u c) (sEnv M E Z F R W) (failMatrix s a)↔
      (t=clk M n c s∧u=rclk M n a) ∧
      ValidRecord M q b n t E Z F ∧ ValidRecord M r w n u R W F ∧
      Term M r w n u R W F ∧ (¬Term M q b n t E Z F∨
        ¬(Verdict M q b n t E Z F true↔Verdict M r w n u R W F true)):=by
  simp only [failMatrix,common,clockTerms,yesAgree,Eval,cand_eval,ref_eval,terminal,ValidRecord,Term,Verdict,
    evalTerm,pow_eval,baseTerm,nEnv,clk,rclk,iff_def]
  tauto

theorem total_eval (M:Model)(s a:Nat)(q b r w n t u c:M.Num)(E Z F R W:M.Str):
    Eval M (nEnv M q b r w n t u c) (sEnv M E Z F R W) (totalMatrix s a)↔
      (t=clk M n c s∧u=rclk M n a) ∧
      ValidRecord M q b n t E Z F ∧ ValidRecord M r w n u R W F ∧
      Term M r w n u R W F ∧ Term M q b n t E Z F∧
      (Verdict M q b n t E Z F true↔Verdict M r w n u R W F true):=by
  simp only [totalMatrix,common,clockTerms,yesAgree,Eval,cand_eval,ref_eval,terminal,ValidRecord,Term,Verdict,
    evalTerm,pow_eval,baseTerm,nEnv,clk,rclk,iff_def]
  tauto

#print axioms litBits_env
#print axioms lit_env
#print axioms pow_eval
#print axioms cand_eval
#print axioms ref_eval
#print axioms fail_eval
#print axioms total_eval
end
end PaperI.SparseSyntax1074
