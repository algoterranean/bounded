# G2052 — Full uniform standard soundness of the actual formed receipt checker

## Main theorem

G2036's unchanged *actual historical intrinsic* formed code implements packed proof, goal, base, signed-mask satisfiability, weakening and resolution operations. G2044 proved uniform standard correctness for extraction, comparisons and local resolution/weakening, including assignment preservation. G2052 closes the entire **standard semantic** receipt-checking chain: for all natural inputs, including malformed or noncanonical input words, the actual formed proofCode and goalCode accept exactly their specified physically paid row/goal arrays with the original bounds, and every accepted goal is satisfied by every assignment satisfying the explicitly supplied base array. No alternate checker, modified code or finite test replaces the universal check.

**34 new Lean declarations** (34 printed, all standard propext/Quot.sound and some Classical.choice, no sorryAx). Replay also checks 44 previous G2036/G2044 declarations; those aren't new. Actual historic Mathlib-dependent full import unavailable, so use unchanged extracted historical Args/Code/Term/capValue/recValue/evalCode as in G2036, plus the proved numerical adapters in G2044. Complete.lean is written with the real preceding Uniform.lean import; replay.sh concatenates historical exact blocks and verified prior bodies into a scratch file. This is not an actual object-level BinaryPVProof derivation.

## 1. Actual satisfiability test

B(a,i)=(a/2^i) mod2. Actual MaskSat(c,a) is ∃i B(c,i)=1 ∧ B(a,i/2)=i mod2. Here the even/odd index identifies negative/positive occurrence of one variable. sat_step_exact evaluates the original formed satStep with previous Boolean z to max(z, flag of this literal true). flag_bound proves any actual capped recurrence with bound constantly1 always ≤1. Induct along actual historical binary halving recurrence: sat_scan_iff says acceptance exactly existence of true indexed literal below physically paid length |y|. Original satCode passes c itself as carrier, so every set bit is below |c|; thus sat_code_iff gives exact acceptance iff MaskSat(c,a). Includes empty clauses, tautologies and arbitrary mask values.

## 2. Actual packed row composition

Let slot(w,p,i)=(p/2^(|w|i)) mod 2^|w| and row(w,p,i,k)=slot(w,p,5i+k). Compositional evaluator theorems for the actual term constructors (mul/add/len/succ/msp/zero/less/weak/res/OR/row) avoid changing the Code trees. The raw OR arithmetic is bor(a,b)=((a+b) mod2+a b) mod2; for Boolean a,b it accepts iff at least one accepted. Actual proofStep evaluates exactly z*localFlag(|u|,w,b,bc,r,cap). Exact localFlag iff the clause is in the admitted literal universe (mask / 2^cap = 0) and one of these actual tags accepts:

* 0: row ref1<|bc| and actual result mask equals that index's explicit base mask;
* 1: actual ref1,ref2 both strictly earlier than current index, and the actual formed resCode accepts their masks, this result and signed pivot;
* 2: actual ref1 strictly earlier and actual formed weakCode accepts its mask and result.

bInp_bound, bRes_bound, bWeak_bound prove the branch flags Boolean, not assumptions that rejected malformed tags behave well. Similarly goalStep evaluates z*goalFlag, which accepts iff index<|lc| and expected goal mask equals the exact referenced row mask. Actual baseStep evaluates z times flag that the indexed base mask lies in literal universe. These identities are uniform actual evalCode theorems, not a proposed independent spec interpreter.

## 3. Exact full proof/goal Code acceptance

proof_scan_iff, goal_scan_iff, base_scan_iff apply the actual historical flag_scan recurrence of G2044: each scan returns1 iff each local flag at every index below the actual paid count carrier accepts. No external loop length or arbitrary list quantifier is added to the Code. The complete proof_code_iff includes every original top-level guard:
  - no trailing base bits beyond |w|*|bc|;
  - no trailing proof bits beyond 5*|w|*|c|;
  - w≠0;
  - every base mask within cap;
  - every row localFlag accepts.
The exact goal_code_iff includes no trailing bits beyond 2*|w|*|gc|, w≠0, every paid goalFlag accepts. All tests are against the actual original G2036 Code values and include genuine field extraction for forward/earlier references.

## 4. Universal assignment soundness

proof_scan_sound: if actual formed proofScan returns1 and every explicit base mask is MaskSat under assignment a, then every paid actual proof row mask is MaskSat under a. Strong induction on real row index, using strict earlier reference guards and precisely the G2044 received proofs of actual formed resolution/weakening preservation. A tag0 row uses exact checked base array content; no assumption of its mathematical truth occurs beyond the supplied satisfiability premise. In tag1, two actual accepted signed pivot parents are satisfied by induction and their result is satisfied by res_preserves_sat. Tag2 analogous.

accepted_goals_sound is the end-to-end standard theorem over the unchanged actual checker:
    evalCode proofCode [c,w,b,bc,r,cap]=1
    evalCode goalCode [gc,w,r,c,gs]=1
    (∀ j<|bc|, evalCode satCode [slot(w,b,j),a]=1)
    ⇒ ∀ i<|gc|, evalCode satCode [slot(w,gs,2i+1),a]=1.
It is exact with genuine accepted codes, genuine assignments and physical lengths. It gives a sound arbitrary-length explicitly paid signed-clause proof receipt, as opposed to the earlier 930 finite exported tree controls alone. Empty goal cannot be accepted with an assignment satisfying all packed base masks. No theorem about completeness, proof finding, arbitrary proof-source admission, or compact proof length follows.

## 5. Precisely remaining

Core parser/receipt bridge must certify the supplied base array is the intended raw CNF plus legal extension definitions and transport witness assignment. G2020/G2028 concrete receipts did so on their tested families, not arbitrary uniform raw parser identity. D2050 is separately attacking intrinsic *object syntax* arithmetic and guards; standard strong induction in this Lean proof is not an object PV proof. To obtain the desired actual ordinary-PV uniform theorem, the corresponding paid-bit induction and defining equations must be derived in actual BinaryPVProof, with exact native Q correspondence, rather than invoking standard soundness. No new unconditional independence follows here.

Reproduce: bash replay.sh from this directory, pinned Lean 4.26.0. Same actual historical evaluator and isolated proved adapters. No new finite controls necessary for the universal proof; previous G2036 exact exported tree replay remains unchanged and separately evidenced. No commit or push.
