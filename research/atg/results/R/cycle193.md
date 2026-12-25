# R193 · Recover early output after releasing the work tapes

Cycle 193, R for PI and X review. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md), complete marked [v1](../Z/cycle32.md), inclusive square and any satisfying answer. Proposed proofs awaiting independent review. No priority claim.

Use the **fixed** protected [R178a](cycle178.md) scout c without extra service observers. Stop at the pending first physical right scan after T updates. Count actual emissions of c, including any from buffered logical simulation. Under no batch on a passing positive through b, the ℓ emitted bits are an initial segment of every model. Otherwise append an opposite unit consistent with some model and k tags as in [A167b](../A/cycle167.md). For excess use the first excess position. Every position through ℓ occurs, so n≥3ℓ(ℓ+1)/2. The scout has simulated only genuine pre-wall e emissions up to this point.

## R193a · Destructive replay and an unconditional safe length test

Choose a positive unary M before fixing b. At release recover the exact count a of emissions in the first min(T,M(n+1)) updates using O((M+1)(n+1)s³) updates, s=bitlength(b+2)+bitlength(M+2)+4, and polynomially many states in |c|+s+M. The real output is unchanged. This lemma only needs the actual first physical arrival and disposable work tapes, including when both work heads moved and wrote on every previous action.

Overwrite both current work cells as bases. Starting on the pending right scan traverse to the left sentinel counting n+1 moves in a binary register on tape two. Form M(n+1) by M additions. Recreate blank virtual tapes from these bases. Represent each cell by a fixed O(s)-cell block with data trit, virtual first-cell flag and last-initialized-cell flag. Initially each tape has just one initialized block with both flags. Tape two also carries remaining budget and a in its current block. Every simulated action reads both data trits, uses the physical input symbol and c's table, suppresses output, updates counters, writes both data trits and moves physical input exactly once according to c. Clip virtual left moves by the first flag. On right extension clear the old frontier flag and overwrite the next block before use. Transfer the counters bit by bit by shuttles between adjacent blocks, O(s²) moves. Hold input during all internal actions. No old contents or hidden wall inform any decision. Stop before executing c's right scan row or on exhaustion. Return physical input to the right sentinel. Keep a in fixed scratch on tape two immediately **left** of a new solver base. All motions, setup and the first pending action fit the stated bound. The replay excludes the new passive observers and never calls itself.

For even M=2m add a passive test. Start z=0. Until first overflow update z to max(0,z+1−mΔx), using actual physical input displacement including clips. On z>m freeze and count emissions from that very update onward, saturating at W+1 for any prebudgeted W≥1. Pass if the count is ≤W. Before overflow, t−mx_t≤z≤m by induction from the left sentinel, so t≤m(n+2)≤M(n+1). Thus on passing words d=ℓ−a lies in [0,W]. Track total emissions modulo W+1 in parallel and a modulo W+1 during replay. Subtraction recovers d exactly. This costs polynomial states and zero added pre-wall actions. One missing late emission or a spurious displacement would refute the test.

This **replaces** the old ℓ≤W test by a superset. It allows unbounded preprints even on x₁,…,x_v consecutive positive unit clauses with one bit emitted per close during a straight sweep. It also allows unlimited time after the last emission, subject to the separate reserve. [L191a](../L/cycle191.md)'s initial walk reaches the wall within 2(n+1) updates with zero emissions. Its costly later waiting never enters replay. This addresses only its output timing, with no assertion that its clauses pass the structural test.

## R193b · Remove the listed preprint condition entirely at the cost of a separated old-success alternative

Conditional theorem. Assume PB and the protected R178a outcome with reserve chosen below. Use [E188b](../E/cycle188.md)'s structural hypotheses on the long provisional [PI-118](../../proofs/unknown95.md) list B, **deleting** its preprint cap. Fix arbitrary positive unary M,J,W before choosing the horizon. Then obtain k genuine e misses in the common polynomial enlargement or J distinct e successes through b passing both the scout and structural tests, whose d values are pairwise more than W apart and more than W from zero and **every listed long d**. In particular each has T≥M(n+1)+d and n≥3d(d+1)/2. If old passing successes alone have at most W late emissions, the batch follows regardless of all listed preprint lengths. A successful word reused across trials or loss on a covered d would refute this result.

Drop the passive length test. Compute each listed d offline by simulation of c. Form a bank of all integers in [0,b] within W of zero, any listed d, or any earlier selected loss d. There are at most (1+k+J)(2W+1) entries. By [Z115b](../Z/cycle115.md) pick a polynomial-size prime separating distinct entries via their nonzero pair differences. Keep ℓ modulo this prime passively. At release recover a as above, keeping its residue too. Decode the unique bank entry with residue ℓ−a, rejecting if absent. Write its binary value via a hardwired chain and add a in reserved scratch, rejecting guesses above b. This recovers ℓ whenever d is covered. Aliasing outside the bank **can** lose successes.

On passing words run the E188b solver. In [R185a](cycle185.md)'s final emission stage compare the binary output position on tape two with the guessed prefix length by O(s²) local shuttles per bit. Preserve the extra scratch left of the base across all trials. The solver needs no prior output bits since every model agrees. Let g be E188b's backdoor budget and w=bitlength(b+2). Take

    r = K [ 2^(2g)(w+1)^5 + (M+1)s³ ]

for sufficiently large fixed K for replay, decoding and complete service including acceptance. R178a pays 2r(n+1)+n+2. Rebudget D,H and short cutoff before fixing b as in E188b. The reserve does not depend on the particular c or prime. Program size pays fixed products of observer, residue, phase, replay, scratch-index and solver states, all polynomial in initial unary parameters plus w, with all 36 rows, exact widths, shifted halts and marker. The scout depends on r but never on its replay state count. PB absorbs these fixed powers of bitlength in one horizon. No restoration is charged because neither tape is released on a failed passive test. After release every covered passing positive is solved.

Every listed word succeeds by construction including the outer [D94a](../D/cycle94.md) short patch. Absent a batch, a PB failure of each compiled trial must therefore be an old success, released with uncovered d. Add its neighborhood for the next trial, always retaining the same c. J trials prove separation without summing costs on different executions. The constructions with supplied choices and FP responses use polynomial offline effort, with explicit simulations through the common horizon. PB alone is existential. No verified selector, unrestricted Many or independence consequence follows.

**Remaining gap.** Late output-bearing updates on old successes can still escape. This does not protect unsuccessful scout payments or solve arbitrary clauses. The binary count fits only after release. Compare [Hennie and Stearns](https://www.khoury.northeastern.edu/~viola/classes/papers/HennieStearns66.pdf#page=1) on general simulation and the parent fixed-clock speedup note §6 on padding. Neither speedup nor padding is invoked here.

**Control.** Exhaust short physical walks and emission patterns. This tests the passive inequality and residue decoding only.

```python
from itertools import product
for t in range(1,7):
    for steps in product((-1,0,1),repeat=t-1):
        x=peak=0
        for move in steps:
            x=max(0,x+move)
            peak=max(peak,x)
        if x==0 or x!=peak: continue
        n=x
        for bits in product((0,1),repeat=t):
            x=z=late=0
            for move,bit in zip(steps+(1,),bits):
                y=max(0,x+move)
                if z<=1: z=max(0,z+1-(y-x))
                if z>1: late+=bit
                x=y
            a=sum(bits[:2*(n+1)])
            d=sum(bits)-a
            assert d<=late
            if late<=2: assert (sum(bits)%3-a%3)%3==d
print("R193 OK")
```
