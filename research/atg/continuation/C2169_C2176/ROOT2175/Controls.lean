namespace ROOT2175Controls
open ATG.BinaryPVFormation ATG.G2036 ROOT2167 ROOT2175 D2138Controls
def knext : Code 1 := .compose (succT (.var 0))
def kid : Code 1 := .compose (.var 0)
def kzero : Code 1 := .compose C0
def keven : Code 1 := .compose (mulT C2 (mspT (.var 0) C1))
def rok : Code 2 := .compose C1
def rno : Code 2 := .compose C0
def rup : Code 2 := .compose (lessT (.var 0) (.var 1))
def rdown : Code 2 := .compose (lessT (.var 1) (.var 0))
def madd : Code 2 := .compose (addT (.var 0) (.var 1))
#eval let ks := [knext,kid,kzero,keven]; let rs := [rok,rno,rup,rdown]
      (ks.all fun k => rs.all fun r => (List.range 32).all fun x =>
        let y := eagerCode k #[x]
        let p := fixedCode k
        let s := safeCode p k r
        let got := eagerCode s #[x]
        let accept := y != x && eagerCode k #[y] == y && eagerCode r #[x,y] != 0
        (eagerCode p #[x] == (if y == x then 1 else 0)) &&
          got == (if accept then y else x) && eagerCode s #[got] == got &&
          (List.range 8).all fun w =>
            eagerCode (mapCode p k r madd) #[x,w] == (if got == x then w else x+w),
        4*4*32,4*4*32*8)
#eval (eagerCode (safeCode (fixedCode knext) knext rok) #[5],
       eagerCode (safeCode (fixedCode keven) keven rdown) #[5],
       eagerCode (safeCode (fixedCode keven) keven rup) #[5])
end ROOT2175Controls
