# E605 — Genuine PV bit helper and formed first-append range proofs

Loop 46, endpoint-directed native-symbol authentication. Dependencies L596 actual Jeřábek numeric base, L604 exact Def.2.2 formation/source schema checker, Z609 independent source/proof verifier, R598 proposed native first-row bit terms, Z32a original native W. This cycle supplies actual bounded native helper proofs from **genuine PV source matrices**, with literal checked finite propositional refutations. It authenticates the Bit598 range/decomposition theorem and range of the newly **formed** Qprefix604-based FirstAppendHi604/Lo604 terms. The Qprefix604 header-scan semantics, old Qprefix598/FirstAppendHi598/Lo598 provenance, full original W/streaming observer equivalence and common bad-type SAT implication are still unproved here.

## 1. Exact source formation for a binary digit

Use Emil Jeřábek, [*The strength of sharply bounded induction* (2006), Def.2.1 and Def.2.2, pp.2–3](https://users.math.cas.cz/~jerabek/papers/t02.pdf#page=2), the independently reviewed numeric base matrices in `arithmetic596_basis.json`, and L604's checked finite symbol declarations. Write 0,1,2 as 0,S0,SS0; msp(x,i)=floor(x/2^i) in the standard model. The actual msp next-shift source matrix states that with z=msp(x,i), u=msp(x,S(i)), either z=2u or z=S(2u). We use precisely that disjunction, not an unproved general statement that every Boolean-valued function is bounded by one.

L604 forms the actual term symbols G604(x)=0, H0604(x,y,z)=0, H1604(x,y,z)=1, B604(x,y)=1, then LSBRec604(x,y) by genuine guarded binary notation recursion using these four constituents. Bit598(x,i) is the actual term-composition LSBRec604(0,msp(x,i)). The Def.2.2 equations are used in their **guarded** literal form (bound axiom, guarded base, guarded even step with nonzero half, guarded odd step), not asserted as automatic unguarded recurrences.

We prove the universal actual bit theorem

    forall x,i [
       (Bit598(x,i)=0 OR Bit598(x,i)=1)
       AND msp(x,i)=add(mul(2,msp(x,S(i))),Bit598(x,i)) ].

Detailed proof. From actual le0(0), leS(0,0) and equality congruence derive 0!=1 (the latter relation makes 1<=0 false, while 0<=0 true). Actual le0(1) and leS(1,0) then derive 0<=1 and 1<=1. These discharge the constant RHS bounds of the actual LSB guards. Apply the source mspS disjunction to z,u:

* z=2u and u=0: actual mul0(2) gives z=0; actual G/B equations make the LSB base guard hold and LSBRec604(0,0)=0.
* z=2u and u!=0: actual H0/B equations and 0<=1 make the guarded even step hold, hence LSBRec604(0,2u)=0.
* z=S(2u): actual H1/B equations and 1<=1 make the guarded odd step hold, hence LSBRec604(0,S(2u))=1.

Bit598's actual defining composition and equality congruence give its indicated 0/1 value. Actual add0(2u) and addS(2u,0) convert the parity cases to the displayed decomposition. No induction, general parity bound, or opaque characteristic-function compiler is required for this local theorem.

In ordinary standard arithmetic these equations yield exactly the low bit of msp(x,i), as required by the intended R598 bit parameter. The corresponding internal relation to the usual arithmetic odd-digit predicate additionally follows from ordinary natural arithmetic uniqueness of division/parity (Jeřábek §3 discussion, Lemma A.4) or simply cancellation/distinct-successor arithmetic. This cycle's explicit machine-replayed proof certifies the displayed range/decomposition theorem; we do not label a larger unperformed compilation of every original BIT use authenticated on that basis.

## 2. Actual literal proof certificate, not a trusted SAT answer

`experiments/ground_stage/bit605.py` constructs a proof-only finite equality CNF from 8 exact L596 source-axiom instances and 14 exact L604 checked Def.2.2 instances, on two fresh proof parameters c and i605. Source schema matrices, substitutions, formation codes and hashes are recorded. Include the explicit **negated conjunction goal as a proof assumption**, not an arithmetic axiom. It builds the literal E597 equality/congruence and formula gates, without ordinary numerical evaluation of these free parameters. Proof input: 29 named terms, 459 variables, 11164 clauses.

The RUP proof has six additions: not 0=1; the two even/zero and even/nonzero case exclusions under the negated goal; odd-case exclusion; even-case exclusion; final empty clause. Producer uses indexed literal unit propagation, not a SAT oracle. Each learned clause is certified by a sequence of actual unit reasons (literal and earlier clause ID) under negation of the learned clause, ending at an actual falsified clause. The replay checker independently verifies every referenced clause is unit at that step and the conflict false; it also regenerates exact source/formation premise substitutions, input clause/variable hashes and the goal. It records the full actual proof in `bit605_certificate.json`, with 972 checked unit reasons. RUP replay is a literal propositional proof certificate: each RUP clause is derived by unit resolution under its negated assumptions and finite propositional discharge. It uses no unproved first-order theorem assertions beyond the checked source and formation premises.

Because c and i605 are fresh proof-only constants absent from the universal source schemas, substitution of actual equality atoms and genuine source instances yields a bare PV proof of the local goal under free inputs; discharge the sole negated goal and universally generalize both fresh inputs. Conjunction projection gives each individual range/decomposition theorem. This is the same finite literal proof-to-theory direction as E485, here on genuine source schemas and checked formation axioms, not on an assumed source theorem. Z609 independently reconstructed the 22 actual premise matrices, full input CNF 29/459/11164, checked all six RUP additions and 972 unit reasons, and reviewed the generalization and exact source/proof scope. This is machine-checked **local propositional proof and source-instance substitution** plus independent source authentication, not a complete first-order PV proof checker.

Proof artifacts:
- `bit605.py`, `bit605_certificate.json` (replay via `python bit605.py verify`).
- `make_bit605_records.py`, `bit605_theorem_basis.json` (universal range/decomp projections with raw proof-certificate SHA binding).
- `bit605_formation_library.json`: extends actual formation by parameterized term compositions AppendHi605(x,q), AppendLo605(x,q), using literally the offset q+1+len(q+1)+10 and its successor; q is just supplied parameter, no claimed header scan.
- `bit605_ground_review_proposed.json`: six actual ground records: range/decomp at (c,0),(c,1) and two actual parameterized composition definitions at c,q=0 (no assertion Qprefix(c)=0). Z609 independently reviewed them and wrote `bit605_ground_review609.json`.
- `bit605_offset_conditional.json`: four distinctly conditional instances at the older unformed Qprefix598-based offset terms. Their universal Bit lemma is now proved, but actual substituted Qprefix598 and its old intended semantics are not authenticated. They are not silently upgraded into the reviewed manifest.

## 3. Actual newly formed first-append helper ranges

L604 independently formed the new Header604 numerical program symbols including Qprefix604, FirstAppendHi604 and FirstAppendLo604 by actual Def.2.2 declarations (formation checked independently by Z609). Their composition definitions use the literal offset

    i(c)=Qprefix604(c)+1+len(Qprefix604(c)+1)+10,
    FirstAppendHi604(c)=Bit598(c,i(c)),
    FirstAppendLo604(c)=Bit598(c,S(i(c))).

Unlike older proposed Qprefix598, the new Qprefix604 is now an actual **formed PV function symbol**; consequently these substitutions into the universal Bit theorem are legitimate regardless of whether the intended prefix-count guard invariants have been proved. Formation alone does NOT prove Qprefix604 counts the actual unary header ones in a marked native table. It also does not prove equality of old/new named header symbols. These semantic/compiler equivalences must be addressed separately.

A second finite proof now certifies the universal actual formed helper ranges. `append605.py` builds a proof-only input from the two actual Bit range theorem instances at formed offset i(x) and S(i(x)), plus the two actual term-composition axioms for FirstAppendHi604(x), FirstAppendLo604(x), on fresh x=c. The source Bit proof certificate SHA and exact formed symbol schemas are bound to these records. Explicitly assume negation of the conjunction of the two desired ranges, then derive each range gate by RUP under the actual composition/equality clauses and finish empty. The literal proof has 18 terms, 177 vars, 2501 clauses, three RUP additions and 83 checked unit reasons. Replay passes. Generalize the sole fresh constant. Ordinary equality transfer of Bit digit decomposition itself gives the additional actual offset decomposition instances directly.

Artifacts:
- `append605.py`, `append605_certificate.json` (exact local proof and replay);
- `append605_theorem_basis.json`: combined actual formation library 604/605 plus Bit source theorem projections and newly proved FirstAppend604 range schemas, raw proof certificate hashes;
- `append605_ground_review_proposed.json`: six actual **formed** c-dependent theorem instances, Bit range/decomp at the actual Qprefix604 offsets and the two FirstAppend604 value ranges. Independent Z609 source/formation/CNF/RUP replay passed; registry `append605_ground_review609.json` ready. These may be added to a reviewed arithmetic/helper stage; they must remain separate from the older **conditional Qprefix598** native roots.

The new Bit/append proofs repair the actual bit range helper problem under the newly formed vocabulary. They do not retroactively repair the earlier mixed stage's omitted bit ranges or prove its conditional Wrun realization. Root's conditional range-completeness diagnostic extension remains only conditional. To use the original D600 opposing-first-emission argument via the newly formed header symbols, one must prove actual header prefix semantics and its exact tape-order offset connection, then the original W/streaming observer agreement, with actual candidate and validity proof. Those are concrete missing provenance obligations, not a generic abstract uniform function representation claim.

## 4. Endpoint status and exact next blocker

We now have actual machine-replayed proof certificates for the elementary bit operations appearing in the true native verifier specification, with reviewed source instantiation and fresh-parameter generalization. The resulting actual formed ground roots are no longer mere standard arithmetic observations; they have an explicit finite PV proof route. The full original verifier function (streaming or canonical trace), actual marker/header parser equivalence, original no-witness predicate and cofinal universal proof enumeration remain to be authenticated. Only reviewed roots with genuine fixed language symbols can enter an authenticated finite bad-type stage. A passing literal SAT assignment or rank separator for the current reviewed/conditional stage still supplies no all-stage theorem. Original P≠NP⇒bare PV₁ nonproof remains open.
