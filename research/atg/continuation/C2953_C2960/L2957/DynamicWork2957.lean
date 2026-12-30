import PaperILiveProof
namespace ATG.PAResearch.NativeDynamic2957
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.LiveProof
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

-- Generic literal-model semantics of the actual historical physical
-- layout and local transition. No assumption that internal numbers
-- are standard Nat. Arithmetic association follows the source terms.
def num (M:Model):Nat→M.Num
  | 0=>M.zero
  | n+1=>M.add (num M n) M.one

theorem evalNumeral (M:Model)(n:NEnv M)(s:SEnv M)(k:Nat):
    evalTerm M n s (natTerm k)=num M k:=by
  induction k with
  | zero=>rfl
  | succ k ih=>change M.add (evalTerm M n s (natTerm k)) M.one=M.add (num M k) M.one
               rw [ih]

def sc (M:Model)(x:M.Num):M.Num:=M.add x M.one
def ltI (M:Model)(x y:M.Num):Prop:=M.le x y∧x≠y
def rowSizeI (M:Model)(q n T:M.Num):M.Num:=
  M.add (M.add (M.add (M.add q (num M 2)) (M.add n (num M 2)))
    (M.mul (num M 5) (sc M T))) (M.mul (num M 10) (sc M T))
def rowBaseI (M:Model)(q b n T i:M.Num):M.Num:=
  M.add (M.mul (M.add q (num M 2)) b) (M.mul i (M.add (rowSizeI M q n T) M.zero))
def headAtI (M:Model)(q b n T i j h:M.Num):M.Num:=
  M.add (rowBaseI M q b n T i)
    (M.add (M.add (M.add q (num M 2)) (M.add n (num M 2)))
      (M.add (M.mul j (sc M T)) h))
def cellAtI (M:Model)(q b n T i j x:M.Num):M.Num:=
  M.add (rowBaseI M q b n T i)
    (M.add (M.add (M.add (M.add q (num M 2)) (M.add n (num M 2)))
      (M.mul (num M 5) (sc M T)))
      (M.mul (num M 2) (M.add (M.mul j (sc M T)) x)))
def codeRowI (M:Model)(q b r:M.Num):M.Num:=
  M.add (sc M q) (M.mul r (M.add b (num M 22)))
def actionAtI (M:Model)(q b r j:M.Num):M.Num:=
  M.add (codeRowI M q b r) (M.add b (M.mul (num M 2) j))

def pairAtI (M:Model)(W:M.Str)(a v:M.Num):Prop:=
  (v=M.zero∧¬M.bit a W∧¬M.bit (sc M a) W)∨
  (v=M.one∧¬M.bit a W∧M.bit (sc M a) W)∨
  (v=num M 2∧M.bit a W∧¬M.bit (sc M a) W)
def moveI (M:Model)(old new act:M.Num):Prop:=
  (act=M.zero∧((old=M.zero∧new=M.zero)∨old=sc M new))∨
  (act=M.one∧old=new)∨(act=num M 2∧new=sc M old)

def workUpdateI (M:Model)(q b n T i j old wr:M.Num)(W:M.Str):Prop:=
  ∀x,M.le x T→
    (x=old→pairAtI M W (cellAtI M q b n T (sc M i) j x) wr)∧
    (x≠old→(M.bit (cellAtI M q b n T i j x) W↔M.bit (cellAtI M q b n T (sc M i) j x) W)∧
      (M.bit (sc M (cellAtI M q b n T i j x)) W↔
        M.bit (sc M (cellAtI M q b n T (sc M i) j x)) W))
def workI (M:Model)(q b n T i r:M.Num)(E W:M.Str):Prop:=
  ∀j,M.le j (num M 5)→ltI M j (num M 5)→
    ∃old,M.le old T∧M.bit (headAtI M q b n T i j old) W∧
    ∃new,M.le new T∧M.bit (headAtI M q b n T (sc M i) j new) W∧
    ∃wr,M.le wr (num M 2)∧pairAtI M E (actionAtI M q b r j) wr∧
    ∃mv,M.le mv (num M 2)∧pairAtI M E (actionAtI M q b r (M.add (sc M (num M 5)) j)) mv∧
    moveI M old new mv∧workUpdateI M q b n T i j old wr W

def stepEnvI (M:Model)(q b n T i r:M.Num):NEnv M
  | 0=>q | 1=>b | 2=>n | 3=>T | 4=>i | _=>r
def stringsI (M:Model)(E W F:M.Str):SEnv M
  | 0=>E | 1=>W | _=>F

-- Exact old dynNextWork, including other tapes, head updates and every
-- written/unchanged bit. The formula's actual redundant <= and < guards
-- are retained, rather than silently applying a standard-Nat theorem.
theorem dynNextWorkExact (M:Model)(q b n T i r:M.Num)(E W F:M.Str):
    Eval M (stepEnvI M q b n T i r) (stringsI M E W F) (nextWorkFormula .decision)↔
      workI M q b n T i r E W:=by
  simp [nextWorkFormula,dynNextWork,existsN,all,iff,imp,lt,twoBitValue,sameBit,
    moveRelation,leftMove,Eval,evalTerm,stepEnvI,stringsI,free,eq,le,bit,
    PaperI.NativeFormula.and,PaperI.NativeFormula.or,PaperI.NativeFormula.not,add,mul,zero,one,succ,
    numeral,evalNumeral,push,dynAction,dynCodeRow,dynHead,dynCell,dynBase,
    dynRowSize,dynRankSize,dynOutBase,dynCellBase,dynHeadBase,dynT,dynB,dynN,dynQ,dynK,
    tapes,fields,workI,workUpdateI,ltI,rowSizeI,rowBaseI,headAtI,cellAtI,codeRowI,actionAtI,
    pairAtI,moveI,sc,← iff_iff_implies_and_implies]

#print axioms evalNumeral
#print axioms dynNextWorkExact
end ATG.PAResearch.NativeDynamic2957
