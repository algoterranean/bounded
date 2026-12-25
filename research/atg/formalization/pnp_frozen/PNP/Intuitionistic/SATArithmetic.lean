import PNP.Intuitionistic.CertificateAdequacy

/-! A fully expanded first-order arithmetic presentation of the SAT sentence.

All final atoms are equations or inequalities of Buss-language terms. In
particular Init, Step, Halt, and V are formulas, not new predicate symbols.
The syntax/boundedness and pointwise realizability-adequacy theorems below
are checked. Machine/format faithfulness and the polynomial-time simulation
bridges are NOT established by these syntactic theorems.

Encoding details and the matching verifier are documented in
`doc/plan/intuitionistic_arithmetic_encoding.md`.
-/
namespace PNP.Intuitionistic.SATArithmetic

open Formula
local infix:50 " ≐ " => Formula.eq
local infix:50 " ≼ " => Formula.le
local infixr:35 " ⋏ " => Formula.conj
local infixr:30 " ⋎ " => Formula.disj
local infixr:25 " ⟹ " => Formula.imp

def fresh (terms : List ATerm) : Nat :=
  (terms.flatMap ATerm.vars).foldl max 0 + 1

/-- These are finite AST builders, not higher-order formula constructors. -/
def existsN (avoid : List ATerm) (count : Nat) (body : (Nat → ATerm) → Formula) : Formula :=
  let start := fresh avoid
  (List.range count).foldr (fun i A => .ex (start + i) A)
    (body (fun i => .var (start + i)))

def boundedN (avoid : List ATerm) (bound : ATerm) (count : Nat)
    (body : (Nat → ATerm) → Formula) : Formula :=
  let start := fresh (bound :: avoid)
  (List.range count).foldr (fun i A => bEx (start + i) bound A)
    (body (fun i => .var (start + i)))

def forallLt (avoid : List ATerm) (bound : ATerm) (body : ATerm → Formula) : Formula :=
  let v := fresh (bound :: avoid)
  bAll v bound (lt (.var v) bound ⟹ body (.var v))

def ands : List Formula → Formula := List.foldr Formula.conj Formula.top
def ors : List Formula → Formula := List.foldr Formula.disj Formula.bot

/-- Polynomial pairing; unused natural numbers are invalid tuple codes. -/
def pairT (a b : ATerm) : ATerm := (a + b) * (a + b) + a
def configT (q L R : ATerm) : ATerm := pairT q (pairT L R)

/-- A power of two is exactly a binary-length boundary between adjacent numbers. -/
def pow2 (i p : ATerm) : Formula :=
  boundedN [i, p] p 1 fun q =>
    p ≐ q 0 + 1 ⋏ (.len (q 0) ≐ i) ⋏ (.len p ≐ i + 1)

/-- Little-endian numeric bit index, with zero beyond the highest bit. -/
def bit (z i b : ATerm) : Formula :=
  (b ≼ 1) ⋏ ((.len z ≼ i ⋏ b ≐ 0) ⋎
    boundedN [z, i, b] (2 * z + 2) 4 fun u =>
      ands [pow2 i (u 0), z ≐ u 1 * u 0 + u 2,
        lt (u 2) (u 0), u 1 ≐ 2 * u 3 + b])

/-- A width-d field at numeric index i. The graphs are used where both
the field offset and width are covered by the supplied finite array. -/
def field (z i d value : ATerm) : Formula :=
  boundedN [z, i, d, value] (2 * z + 2) 4 fun u =>
    ands [pow2 (i * d) (u 0), pow2 d (u 1),
      z ≐ (u 2 * u 1 + value) * u 0 + u 3,
      lt (u 3) (u 0), lt value (u 1)]

def machineHeader (e m start table : ATerm) : Formula :=
  ands [e ≐ pairT m (pairT start table), 1 ≼ m, 2 ≼ start,
    start ≼ m + 1, .len table ≐ 3 * m * (.len (m + 2) + 4) + 1]

def rowValid (table m i : ATerm) : Formula :=
  boundedN [table, m, i] (table + m + 2) 4 fun u =>
    ands [field table i (.len (m + 2) + 4) (u 0),
      u 0 ≐ 16 * u 1 + 4 * u 2 + u 3,
      u 1 ≼ m + 1, u 2 ≼ 2, u 3 ≼ 2]

def machineValid (e : ATerm) : Formula :=
  boundedN [e] e 3 fun u =>
    machineHeader e (u 0) (u 1) (u 2) ⋏
      forallLt [e, u 0, u 1, u 2] (3 * u 0) (rowValid (u 2) (u 0))

/-- Input `1w` becomes a base-four right stack, first input bit at its low end.
Tape symbols are blank=0, input zero=1, input one=2. -/
def inputDigit (x R n p i : ATerm) : Formula :=
  boundedN [x, R, n, p, i] (x + R + 2) 5 fun z =>
    ands [z 0 + i + 1 ≐ n, bit x (z 0) (z 1),
      pow2 (2 * i) (z 2),
      R ≐ (4 * z 3 + (z 1 + 1)) * z 2 + z 4,
      lt (z 4) (z 2)]

def inputStack (x R : ATerm) : Formula :=
  boundedN [x, R] (4 * (x + R + 2)) 2 fun u =>
    ands [1 ≼ x, u 0 + 1 ≐ .len x, pow2 (2 * u 0) (u 1), lt R (u 1),
      forallLt [x, R, u 0, u 1] (u 0) (inputDigit x R (u 0) (u 1))]

def init (e x c : ATerm) : Formula :=
  boundedN [e, x, c] (e + x + c + 2) 4 fun u =>
    inputStack x (u 3) ⋏
      ((machineValid e ⋏ machineHeader e (u 0) (u 1) (u 2) ⋏
          c ≐ configT (u 1) 0 (u 3)) ⋎
       ((machineValid e).neg ⋏ c ≐ configT 2 0 (u 3)))

def halt (c b : ATerm) : Formula :=
  b ≼ 1 ⋏ boundedN [c, b] c 2 (fun u => c ≐ configT b (u 0) (u 1))

def tapeAction (L tail write dir next L' R' : ATerm) : Formula :=
  ors [dir ≐ 0 ⋏
      boundedN [L, tail, write, dir, next, L', R'] (L + 2) 2 (fun u =>
        ands [L ≐ 4 * u 0 + u 1, u 1 ≼ 2, L' ≐ u 0,
          R' ≐ 4 * (4 * tail + write) + u 1]),
    dir ≐ 1 ⋏ L' ≐ 4 * L + write ⋏ R' ≐ tail,
    dir ≐ 2 ⋏ L' ≐ L ⋏ R' ≐ 4 * tail + write]

/-- Invalid program codes loop. Valid halting configurations are absorbing. -/
def rowAction (e c c' m L tail q L' R' row : ATerm) : Formula :=
  boundedN [e, c, c', m, L, tail, q, L', R', row] 2 2 (fun z =>
    row ≐ 16 * q + 4 * z 0 + z 1 ⋏ tapeAction L tail (z 0) (z 1) q L' R')

def step (e c c' : ATerm) : Formula :=
  ((machineValid e).neg ⋏ c' ≐ c) ⋎
  (machineValid e ⋏ boundedN [e, c, c'] (e + c + c' + 2) 13 fun u =>
    ands [machineHeader e (u 0) (u 1) (u 2),
      c ≐ configT (u 3) (u 4) (u 5), c' ≐ configT (u 9) (u 10) (u 11),
      ((u 3 ≼ 1 ⋏ c' ≐ c) ⋎
       ands [u 3 ≐ u 6 + 2, u 3 ≼ u 0 + 1, u 5 ≐ 4 * u 7 + u 8, u 8 ≼ 2,
         field (u 2) (3 * u 6 + u 8) (.len (u 0 + 2) + 4) (u 12),
         rowAction e c c' (u 0) (u 4) (u 7) (u 9) (u 10) (u 11) (u 12)])])

def verifierRow (n state index seen clauseOK allOK openClause : ATerm) : ATerm :=
  let base := n + 8
  state + base * (index + base * (seen + base *
    (clauseOK + base * (allOK + base * openClause))))

def verifierRowGraph (n row state index seen clauseOK allOK openClause : ATerm) : Formula :=
  ands [state ≼ 5, index ≼ n, seen ≼ n, clauseOK ≼ 1, allOK ≼ 1, openClause ≼ 1,
    row ≐ verifierRow n state index seen clauseOK allOK openClause]

/-- Six parser modes: boundary, tag-0, tag-1, positive-unary-name,
negative-unary-name, finished. There is no transition out of finished. -/
def literalUpdate (n m assignment digit before after state index seen clauseOK allOK : ATerm) : Formula :=
  boundedN [n, m, assignment, digit, before, after, state, index, seen, clauseOK, allOK]
    (n + 8) 4 (fun z =>
      let litOK := (state ≐ 3 ⋏ z 1 ≐ 1) ⋎ (state ≐ 4 ⋏ z 1 ≐ 0)
      ands [z 0 + index + 1 ≐ m, bit assignment (z 0) (z 1),
        ((index ≐ seen ⋏ z 2 ≐ seen + 1) ⋎ (lt index seen ⋏ z 2 ≐ seen)),
        (((clauseOK ≐ 1 ⋎ litOK) ⋏ z 3 ≐ 1) ⋎
          (clauseOK ≐ 0 ⋏ litOK.neg ⋏ z 3 ≐ 0)),
        after ≐ verifierRow n 0 0 (z 2) (z 3) allOK 1])

def verifierStep (n m assignment digit before after : ATerm) : Formula :=
  boundedN [n, m, assignment, digit, before, after] (n + 8) 6 fun u =>
    let state := u 0
    let index := u 1
    let seen := u 2
    let clauseOK := u 3
    let allOK := u 4
    let openClause := u 5
    let out (s j seen' clause' all' open' : ATerm) :=
      after ≐ verifierRow n s j seen' clause' all' open'
    verifierRowGraph n before state index seen clauseOK allOK openClause ⋏
    digit ≼ 1 ⋏ ors [
      state ≐ 0 ⋏ digit ≐ 0 ⋏ out 1 index seen clauseOK allOK openClause,
      state ≐ 0 ⋏ digit ≐ 1 ⋏ out 2 index seen clauseOK allOK openClause,
      state ≐ 1 ⋏ digit ≐ 0 ⋏ out 0 0 seen 0 (allOK * clauseOK) 0,
      state ≐ 1 ⋏ digit ≐ 1 ⋏ out 3 0 seen clauseOK allOK 1,
      state ≐ 2 ⋏ digit ≐ 0 ⋏ out 4 0 seen clauseOK allOK 1,
      state ≐ 2 ⋏ digit ≐ 1 ⋏ openClause ≐ 0 ⋏ out 5 0 seen clauseOK allOK 0,
      (state ≐ 3 ⋎ state ≐ 4) ⋏ digit ≐ 1 ⋏ out state (index + 1) seen clauseOK allOK 1,
      (state ≐ 3 ⋎ state ≐ 4) ⋏ digit ≐ 0 ⋏ index ≼ seen ⋏ lt index m ⋏
        literalUpdate n m assignment digit before after state index seen clauseOK allOK]

def certificateBound (x v : ATerm) : ATerm :=
  let z := x + v + 16
  .smash (.smash z z) (.smash z z)

def verifierEdge (x assignment n m course i : ATerm) : Formula :=
  let width := 8 * (.len (n + 8) + 1)
  boundedN [x, assignment, n, m, course, i] (course + x + assignment + 16) 4 fun z =>
    ands [field course i width (z 0), field course (i + 1) width (z 1),
      z 3 + i + 1 ≐ n, bit x (z 3) (z 2),
      verifierStep n m assignment (z 2) (z 0) (z 1)]

def verifierFinal (x assignment n m course : ATerm) : Formula :=
  let width := 8 * (.len (n + 8) + 1)
  boundedN [x, assignment, n, m, course] n 1 (fun seen =>
    field course n width (verifierRow n 5 0 (seen 0) 0 1 0))

def verifierCourse (x assignment n m : ATerm) : Formula :=
  let width := 8 * (.len (n + 8) + 1)
  boundedN [x, assignment, n, m] (certificateBound x assignment) 1 fun c =>
    ands [field (c 0) 0 width (verifierRow n 0 0 0 0 1 0),
      verifierFinal x assignment n m (c 0),
      forallLt [x, assignment, n, m, c 0] n fun i =>
        verifierEdge x assignment n m (c 0) i]

/-- CNF tokens: 00 closes a clause, 01 1^j 0 is positive variable j,
10 1^j 0 is negative variable j, and 11 terminates the word. New variable
indices must first appear in the order 0,1,...; thus assignment order is
precisely order of first occurrence, and every index is at most input length. -/
def verifier (x assignment : ATerm) : Formula :=
  boundedN [x, assignment] (x + assignment + 16) 2 fun u =>
    let n := u 0
    let m := u 1
    ands [1 ≼ x, 1 ≼ assignment, n + 1 ≐ .len x, m + 1 ≐ .len assignment,
      2 ≼ n, m ≼ n, verifierCourse x assignment n m]

def beta (A B i r : ATerm) : Formula :=
  lt r (1 + (i + 1) * B) ⋏
    existsN [A, B, i, r] 1 (fun q => A ≐ q 0 * (1 + (i + 1) * B) + r)

def power (u k t : ATerm) : Formula :=
  existsN [u, k, t] 2 fun s =>
    ands [beta (s 0) (s 1) 0 1, beta (s 0) (s 1) k t,
      forallLt [u, k, t, s 0, s 1] k fun i =>
        existsN [u, k, t, s 0, s 1, i] 2 fun r =>
          ands [beta (s 0) (s 1) i (r 0), beta (s 0) (s 1) (i + 1) (r 1),
            r 1 ≐ u * r 0]]

def runWithin (e x t b : ATerm) : Formula :=
  existsN [e, x, t, b] 5 fun u =>
    ands [u 0 ≼ t, beta (u 1) (u 2) 0 (u 3), init e x (u 3),
      beta (u 1) (u 2) (u 0) (u 4), halt (u 4) b,
      forallLt [e, x, t, b, u 0, u 1, u 2, u 3, u 4] (u 0) fun i =>
        existsN [e, x, t, b, u 1, u 2, i] 2 fun c =>
          ands [beta (u 1) (u 2) i (c 0), beta (u 1) (u 2) (i + 1) (c 1),
            step e (c 0) (c 1)]]

def sat (x : ATerm) : Formula :=
  existsN [x] 1 fun v => ands [1 ≼ v 0, .len (v 0) ≼ .len x, verifier x (v 0)]

def good (e k x : ATerm) : Formula :=
  existsN [e, k, x] 2 fun u =>
    ands [u 0 + 1 ≐ .len x, power (u 0 + 2) k (u 1),
      ((runWithin e x (u 1) 1 ⋏ sat x) ⋎ (runWithin e x (u 1) 0 ⋏ (sat x).neg))]

def fail (e k x : ATerm) : Formula := 1 ≼ x ⋏ (good e k x).neg

def goodMatrix : Formula := good (.var 0) (.var 1) (.var 2)
def failMatrix : Formula := fail (.var 0) (.var 1) (.var 2)
def sentence : Formula := .all 0 (.all 1 (.ex 2 failMatrix))

set_option maxRecDepth 10000 in
theorem init_bounded : (init (.var 0) (.var 1) (.var 2)).isBounded = true := by decide

set_option maxRecDepth 10000 in
theorem step_bounded : (step (.var 0) (.var 1) (.var 2)).isBounded = true := by decide

set_option maxRecDepth 10000 in
theorem halt_bounded : (halt (.var 0) (.var 1)).isBounded = true := by decide

set_option maxRecDepth 10000 in
theorem verifier_bounded : (verifier (.var 0) (.var 1)).isBounded = true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem good_certificate : Certificate goodMatrix :=
  certificate_of_check goodMatrix (by decide)

theorem good_adequate (ρ : NEnv) : goodMatrix.truth ρ ↔ Realizable goodMatrix ρ :=
  good_certificate.adequate ρ

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem fail_certificate : Certificate failMatrix :=
  certificate_of_check failMatrix (by decide)

theorem fail_adequate (ρ : NEnv) : failMatrix.truth ρ ↔ Realizable failMatrix ρ :=
  fail_certificate.adequate ρ

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem sentence_closed : sentence.freeVars = [] := by decide

end PNP.Intuitionistic.SATArithmetic
