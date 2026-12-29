namespace ROOT2167Controls
open ATG.BinaryPVFormation ATG.G2036 ROOT2167 D2138Controls

def p0 : Code 1 := .compose C0
def p1 : Code 1 := .compose C1
def peven : Code 1 := .compose (negT (bitT (.var 0) C0))
def podd : Code 1 := .compose (bitT (.var 0) C0)
def knext : Code 1 := .compose (succT (.var 0))
def kid : Code 1 := .compose (.var 0)
def kzero : Code 1 := .compose C0
def rok : Code 2 := .compose C1
def rno : Code 2 := .compose C0
def rup : Code 2 := .compose (lessT (.var 0) (.var 1))

#eval let ps := [p0,p1,peven,podd]; let ks := [knext,kid,kzero]; let rs := [rok,rno,rup]
      (ps.all fun p => ks.all fun k => rs.all fun r =>
        (List.range 20).all fun x =>
          let y := eagerCode k #[x]
          let expect := if eagerCode p #[x] != 0 then x
            else if eagerCode p #[y] != 0 && eagerCode r #[x,y] != 0 then y else x
          let got := eagerCode (safeCode p k r) #[x]
          got == expect && eagerCode (safeCode p k r) #[got] == got, 4*3*3*20)
#eval (eagerCode (safeCode peven knext rok) #[5],
       eagerCode (safeCode peven knext rno) #[5],
       eagerCode (safeCode peven knext rok) #[6])
def madd : Code 2 := .compose (addT (.var 0) (.var 1))
#eval let ps := [p0,p1,peven,podd]; let ks := [knext,kid,kzero]; let rs := [rok,rno,rup]
      (ps.all fun p => ks.all fun k => rs.all fun r =>
        (List.range 10).all fun x =>
          (List.range 3).all fun w =>
            let y := eagerCode k #[x]
            let accept := eagerCode p #[x] == 0 && eagerCode p #[y] != 0 && eagerCode r #[x,y] != 0
            eagerCode (mapCode p k r madd) #[x,w] == (if accept then x+w else w), 4*3*3*10*3)
end ROOT2167Controls
