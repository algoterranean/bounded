import Clock
open PaperI PaperI.Native ROOT2151
#eval let wp := makePaidClock 2 2 1
      let wt := makePaidClock 2 2 1
      let D := 3 * (1+1+1+3)
      let w := makePaidClock 2 365 D
      (checkPackedClock 2 2 1 wp, checkPackedClock 2 2 1 wt,
       checkPackedClock 2 365 D w,w.length,
       checkPackedClock 2 365 D (w.dropLast ++ [false]))
#eval let D := 2*(2+1+3)
      let w := makePaidClock 3 27 D
      (checkPackedClock 3 27 D w,w.length)
