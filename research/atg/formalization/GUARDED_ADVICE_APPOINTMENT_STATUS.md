# Cycle1044 — exact finite numeric advice and genuine terminal appointment seed

Six new pinned Lean 4.26.0 modules, 31 theorem audits, all final
source checks successful with no errors/warnings/sorryAx. See
GUARDED_ADVICE_APPOINTMENT_AXIOMS.txt. Only Lean standard classical
axioms (or none). This addresses Paper I lem:appointments and
thm:parity; the full final theorem is still outstanding.

## Main checked result

GuardedAdviceAvoidance.actual_uniform_advice_avoidance:
for every finite list of actual advice-augmented guarded programs,
every sufficiently large hard input scale admits an actual word
X for which NO listed term, for ANY selection of its bounded numeric
appointments, produces the complete genuine opposite-prime residue
record. This is not an assumption of arbitrary finite avoidance.
It is proved by compiling the full finite candidate/tuple portfolio
to the existing guarded modular gate family and applying its actual
unlike-prime lower bound at the chosen subpower scale.

GuardedAdviceAppointment.genuine_advice_appointment_seed:
instantiates the fair simultaneous seed theorem from Cycle1043 with
the actual advice-augmented program enumeration and the actual raw
prefix CNF family of the fixed modular native scanner, evaluated via
the genuine terminal YES record predicate. Produces a genuine
coordinate sequence of hard generators and common bounded numeric
appointment lists, whose budget grows, every specified omission holds
eventually, and every separately enumerated actual candidate code
receives its genuine three-way terminal boundary eventually. No
ambient YES bit or certificate is itself added as a shallow function.
eval_appointed_candidate also proves that the earlier finite prefix
used at the appointment gives exactly the candidate value under the
whole appointed number sequence, avoiding circularity.

## Actual source and proof components

1. GuardedAdviceEncoding (9): actual packed layout of r header bits,
   r independent data bits, k one-hot advice fields of width T+1
   where T=1+24r, final marker. Each field encodes one actual number
   <=T; the physical layout length is 2r+2+k(T+1). Actual GProgram
   bounded selector/comprehension decoders recover exactly r,
   the canonical original data, T and each valid numeric advice.
2. GuardedAdvicePrograms (3): actual recursively closed AProgram
   grammar extends GProgram solely by advice j numeric constructors.
   Every term has finite support; finite-support semantic invariance,
   exact lowering to fixed existing GProgram on the packed word
   and polynomial bound under explicit host capacity are kernel checked.
   All actual guarded native prefix, prime prefix, finite selection,
   comprehension and ordinary term operations retained.
3. GuardedAdviceFamily (8): actual leaf substitution on mixed gates.
   Independent data reads remain data reads; all advice/header/marker
   reads become literal constants for the fixed coordinate advice.
   The gate tree is uniform in the assignments and depth, polynomial
   fan bound, and small-gate cap are unchanged by substitution.
   Actual output equivalence on sufficient host capacity. For small
   out-of-budget scales the family uses an explicit empty fallback.
4. GuardedAdviceEnumerate (5): choice space exactly (T+1)^k,
   surjective tuple enumeration with every component bounded, and
   polynomial growth for fixed k. Ordinary OR over the entire choice
   family, actual bounded modular prefix record checker and final
   true residue-zero flag implemented as a genuine GProgram.
   checkedAdviceFamily_exact verifies precisely the existential
   bounded tuple output success semantics; no guessed witness bits.
5. GuardedAdviceAvoidance (3): eventual host capacity for every
   fixed k at manuscript guarded scale r=2^(t^B)+q and host=2^(t^L),
   B<L. actual_uniform_advice_avoidance combines all fixed term
   families with exact tuple enumeration and the existing actual
   guarded modular separation. Contradicts exact MOD_q computation
   if the portfolio covers all X at a sufficiently large scale.
6. GuardedAdviceAppointment (3): full actual AProgram enumeration,
   actual fixed scanner raw prefix CNF family, fair seed as explained
   above, finite support equality of actual full assigned value.

## Remaining obligations

The actual seed is constructed, not yet its advice-enriched named
hull. Extend GuardedAmbientHull/Model's existing closure and
bounded-absoluteness proof to AProgram with arbitrary appointed
coordinate number sequences. Obtain V0 plus prime prefix and all
separately fixed permitted subpower grants. Link the actual selected
coordinate raw prefix CNFs to their represented bounded compiler,
ordinary SAT verifier equivalence, initial and one-row trace closure.
Then apply the Cycle1043 actual terminal appointment contradiction
and close the literal UDec/TD sentences. This cycle uses the
previously checked standard raw prefix CNF generator in the ambient
appointment; it does NOT assume that its entire semantic SAT
relation is absolute or that its output is already represented.
The fully unrestricted S_<1 schema still requires its exact
resource-cap mapping. No main parity/SAT independence theorem
is claimed yet.

## Reproduce

Pinned Mathlib project, dependency build directories containing
GuardedPortfolioLower, GuardedFamilyLower, GuardedResourcePrograms,
PaperIAppointmentFair, PaperIPrefixCNF, PaperIIIModNative and prior
dependencies. Order:

    for m in GuardedAdviceEncoding GuardedAdvicePrograms GuardedAdviceFamily GuardedAdviceEnumerate GuardedAdviceAvoidance GuardedAdviceAppointment; do
      lake env lean --root="FORMALIZATION" -o "BUILD/$m.olean" "FORMALIZATION/$m.lean" || exit
    done

Source SHA256:
af4df5befd5ca28d7e98c4b820b9b825898a146356a1bc39969aa10b90ba3c30  GuardedAdviceEncoding.lean
a7a520b65edef7962da21ba20bfa40cc835ef04a5d8be16cc20329a5c7bfc024  GuardedAdvicePrograms.lean
5abaf9484c150bd578cf13b8c0421d287485516c8e52b16891821494d215c630  GuardedAdviceFamily.lean
3bcb191e86d7cf55486de67152fa58679e842073b4c4cd6c5fbe3d224122fdde  GuardedAdviceEnumerate.lean
9a2fe79bb7c325dd16e52ed90171d1a9b5d8d7182121b47664949cc4011ad7d2  GuardedAdviceAvoidance.lean
7fd28010bf0bffb6b8466bb40af9b3f6e47d39e6f1b75b94bf0bbcfe62f2aca5  GuardedAdviceAppointment.lean
