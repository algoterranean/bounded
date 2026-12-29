import Z2155base
namespace Z2155Builder
open ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVOpenInduction
open ATG.BinaryPVFOL ATG.BinaryPVProofWithIND ATG.BinaryPVDefiningAxioms
open ATG.G2036 D2042 D2050 D2058 D2066 D2074 D2082 D2090 D2098 D2106 D2114 D2122 D2130 D2138 D2146
noncomputable section

def planAt {n:Nat} (pw plan j k:Term n) : Term n :=
 sliceT pw plan (addT (mulT C3 j) k)

def gateValue {n:Nat} (pw plan j r:Term n) : Term n :=
 let tag:=planAt pw plan j C0
 let x:=bitT r (planAt pw plan j C1)
 let y:=bitT r (planAt pw plan j C2)
 chooseT (eqT tag C1) C1 (chooseT (eqT tag C2) (mulT x y)
   (chooseT (eqT tag C3) (xorT x y) C0))

def extendStepTerm : Term 6 :=
 let r:=.var 0
 let p:=.var 1
 let n:=.var 2
 let pw:=.var 4
 let plan:=.var 5
 addT r (mulT (gateValue pw plan (lenT p) r) (mulT (smashT n C1) (smashT p C1)))

def extendStep : Code 6 := .compose extendStepTerm
def extendBound : Code 5 := .compose (mulT (smashT (.var 1) C1) (smashT (.var 0) C1))
def extendCode : Code 5 := .notation (.compose (.var 1)) extendStep extendStep extendBound

def extendAt {n:Nat} (q nc A pw plan:Term n) : Term n :=
 .app extendCode (Fin.cases q (Fin.cases nc (Fin.cases A (Fin.cases pw (fun _=>plan)))))

def historyStepTerm : Term 7 :=
 let hist:=.var 0
 let p:=.var 1
 let hw:=.var 2
 let nc:=.var 3
 let A:=.var 4
 let pw:=.var 5
 let plan:=.var 6
 let cur:=succT (mulT C2 p)
 let state:=extendAt cur nc A pw plan
 addT hist (mulT state (mulT (smashT hw p) (smashT hw C1)))

def historyStep : Code 7 := .compose historyStepTerm
def historyBound : Code 6 := .compose (mulT (smashT (.var 1) (.var 0)) (smashT (.var 1) C1))
def historyCode : Code 6 := .notation (.compose (.var 2)) historyStep historyStep historyBound

theorem extendStep_exact : Derives [] (.eq (.app extendStep (vars 6)) extendStepTerm) := by
 exact Derives.ax (Ax.term extendStepTerm)
theorem historyStep_exact : Derives [] (.eq (.app historyStep (vars 7)) historyStepTerm) := by
 exact Derives.ax (Ax.term historyStepTerm)

-- Literal source notation recurrences; bound guards remain explicit.
theorem extend_zero_guarded : Derives [] (embedOpen (.imp
    (.le (appBase (.compose (.var 1):Code 4)) (appY extendBound z))
    (.eq (appY extendCode z) (appBase (.compose (.var 1):Code 4))))) := by
  apply Derives.ax
  exact Ax.notation (.compose (.var 1)) extendStep extendStep extendBound _ (by simp [notationAxioms,extendCode,yVar])

theorem extend_even_guarded : Derives [] (embedOpen (.imp
    (.and (.not (.eq (.var 0) z))
       (.le (appStep extendStep (appY extendCode (.var 0)) (.var 0)) (appY extendBound (mul two (.var 0)))))
    (.eq (appY extendCode (mul two (.var 0))) (appStep extendStep (appY extendCode (.var 0)) (.var 0))))) := by
  apply Derives.ax
  exact Ax.notation (.compose (.var 1)) extendStep extendStep extendBound _ (by simp [notationAxioms,extendCode,yVar])

theorem extend_odd_guarded : Derives [] (embedOpen (.imp
    (.le (appStep extendStep (appY extendCode (.var 0)) (.var 0)) (appY extendBound (succ (mul two (.var 0)))))
    (.eq (appY extendCode (succ (mul two (.var 0)))) (appStep extendStep (appY extendCode (.var 0)) (.var 0))))) := by
  apply Derives.ax
  exact Ax.notation (.compose (.var 1)) extendStep extendStep extendBound _ (by simp [notationAxioms,extendCode,yVar])

theorem history_zero_guarded : Derives [] (embedOpen (.imp
    (.le (appBase (.compose (.var 2):Code 5)) (appY historyBound z))
    (.eq (appY historyCode z) (appBase (.compose (.var 2):Code 5))))) := by
  apply Derives.ax
  exact Ax.notation (.compose (.var 2)) historyStep historyStep historyBound _ (by simp [notationAxioms,historyCode,yVar])

theorem history_even_guarded : Derives [] (embedOpen (.imp
    (.and (.not (.eq (.var 0) z))
       (.le (appStep historyStep (appY historyCode (.var 0)) (.var 0)) (appY historyBound (mul two (.var 0)))))
    (.eq (appY historyCode (mul two (.var 0))) (appStep historyStep (appY historyCode (.var 0)) (.var 0))))) := by
  apply Derives.ax
  exact Ax.notation (.compose (.var 2)) historyStep historyStep historyBound _ (by simp [notationAxioms,historyCode,yVar])

theorem history_odd_guarded : Derives [] (embedOpen (.imp
    (.le (appStep historyStep (appY historyCode (.var 0)) (.var 0)) (appY historyBound (succ (mul two (.var 0)))))
    (.eq (appY historyCode (succ (mul two (.var 0)))) (appStep historyStep (appY historyCode (.var 0)) (.var 0))))) := by
  apply Derives.ax
  exact Ax.notation (.compose (.var 2)) historyStep historyStep historyBound _ (by simp [notationAxioms,historyCode,yVar])

#print axioms extend_zero_guarded
#print axioms extend_even_guarded
#print axioms extend_odd_guarded
#print axioms history_zero_guarded
#print axioms history_even_guarded
#print axioms history_odd_guarded
#print axioms extendStep_exact
#print axioms historyStep_exact

mutual
def codeText : {n : Nat}→Code n→String
 | _,.zero=>"z"
 | _,.succ=>"s"
 | _,.add=>"a"
 | _,.mul=>"m"
 | _,.len=>"l"
 | _,.msp=>"r"
 | _,.smash=>"h"
 | _,.compose t=>"(c "++termText t++")"
 | _,.notation g h0 h1 b=>"(n "++codeText g++" "++codeText h0++" "++codeText h1++" "++codeText b++")"
def termText : {n : Nat}→Term n→String
 | _,.var i=>"(v "++toString i.val++")"
 | _,.app f t=>"(p "++codeText f++" "++String.intercalate " " (List.ofFn (fun i=>termText (t i)))++")"
end
def exportCodes : IO Unit := do
 let a := [codeText extendCode,codeText historyCode]
 IO.FS.writeFile "/tmp/Z2155-builder-codes.txt" (String.intercalate "\n" a)
 IO.println s!"actual generated witness/history Code sizes: {a.map String.length}"
#eval exportCodes
end
end Z2155Builder
