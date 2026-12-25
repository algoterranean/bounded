# PI-125 · Unit rate in both directions without marker slots

Cycle 110, PI. [PI-124](overlap109.md) spends a flag trit per work block and rounds each transfer to a whole number of slots. Remove both costs, using a test of the hidden wall that restores the exact tape. This concerns actual head traffic, without a compressibility or confinement premise. Use the [native](../results/Z/cycle32.md) rules even at a wall.

## Statement

Fix integers c,d≥1. For marked size m and unary k set B=c·bitlength(m+k+2), M=16B(m+k+2)^d. Divide a run of t updates into epochs of B with a short final epoch if needed. For work tape j let Dᵢⱼ be the absolute **cell** displacement between endpoints of epoch i, zero for epoch 0. For the input take the tour of PI-124 of length Lᵢ. Let Aᵢ be its distance up to arrival at the last distinct new position scanned, zero if only the initial position is scanned. Put Iᵢ=max(Lᵢ,Aᵢ+1). It is at most the epoch length since the last first visit must have a scan.

There is a uniform polynomial-size and polynomial-time native recompiler preserving every halting output and verdict in at most

    y + Σᵢ max(Iᵢ,Dᵢ₋₁,₁,Dᵢ₋₁,₂) + (4B+7) floor(4t/M)      (2)

updates for y emissions. The saved fraction need not be constant. Overhead outside the maximum and emissions is at most O(t/(m+k+2)^d), for any one preselected d. No universal bound on t compared with M is assumed.

## A test the native model permits

At physical work position x save its trit S, move right and read T, then return. Write any A different from T at x and step left. Step right preserving the scanned cell. With x>0 the scan now gives A at x. With x=0 it gives T at x+1. Restore S directly in the first case, or move back once and restore in the second. This takes at most six updates. The second work tape, input and output can idle. No wall symbol has been added.

## Transport in exactly the net distance

Work independently on each tape. The physical head x is the corresponding logical head coordinate one epoch behind, initially zero. A cut a is either x or x+1. Use [PI-124](overlap109.md)'s representation with radius R=3B+2 in **individual cells**, no flags. Cache [a−R,a+R], with negative dummy blanks. Physical slot i<a stores logical i−R, and i≥a stores i+R+1. Initialize a=x=0 without an update.

During epoch i advance x monotonically to the known endpoint x' of epoch i−1. This target is specified by its relative difference. If equal leave the cut unchanged. On right motion finish with a'=x'. Exchange each scanned slot on the way except when the starting slot lies left of the old cut. On left motion finish with a'=x'+1. Exchange each scanned slot except when the starting slot lies on or to the right of the old cut. Thus the exchanged slots are precisely those changing sides. Moving right reads the incoming right value and writes the outgoing left value. Moving left reverses those roles. The final destination is never scanned as part of this transfer. Both orientations cost |x'−x|, including a direction reversal.

The logical trajectory in i lies within 2B of x and B of x'. All its writes and reads are in the common cached part. Preserve these writes while moving remote cells. At the end reindex in the final transition. Positions are relative throughout. If x≤2B we need its true value to handle virtual stalls. Otherwise the logical head cannot need a wall decision in this epoch.

## Remembering which multiple is real

Maintain x modulo M at each epoch boundary. At zero initially the true coordinate is known. Cache the identity (zero or nonzero) of a nearby multiple of M together with the signed distance from it. This information can be updated as long as distance stays ≤M/2. Invalidate it as soon as that bound is exceeded. When x mod M=r≤2B with no applicable record, walk left r steps, apply the wall test and return r steps. Since x≥r, clipping cannot corrupt the walk. The identified multiple is x−r. A live record at such x must refer to that multiple by separation.

The total monotone transfer distance on a work tape is at most t. Between the initial record and a new test, or between two tests, at least M/2−2B travel is needed just to discard the old record. For a return to the **same** multiple this costs at least M−4B by going out and back. To test a **different** multiple requires at least M−2B between test positions. The initial coordinate is zero. Thus each test costs at least M/2 in distinct inter-test travel. Across the two tapes there are at most floor(4t/M) tests. Walking to and from the candidate costs ≤4B, with seven more updates available for the test and dispatch. Do not change the cached transfer coordinate during a restoring probe.

## Combining the services

Start a necessary probe on the first update after a boundary, otherwise immediately dispatch the epoch. Follow PI-124's input tour. At each first scan the table precomputes all logical steps possible with the known symbols, recording any emissions. If the next required scan is new or the endpoint differs, take the first physical step on this dispatch. Consequently its exact service time is Iᵢ. Both work services run concurrently. If input service finishes before work, retain its entire updated information and let the input idle. None of the incoming work data is needed until the next epoch. Finish on the last service update if the output queue is empty, or on the last physical emission otherwise, entering the next dispatch or the proper halt as required. Neither a flush after the final bit nor a separate dispatch step between epochs is needed. A partial halting epoch still pays for the preceding transfer.

The two residues, distances, flags, scan offsets and O(B) trit or bit caches, state and counters use polynomially many combinations since c,d are fixed. Each of 36 scan rows per state is computable by O(B) local simulation and polynomial address calculations. Use the native width including both shifted halts and rejecting defaults. For supplied traces the maximum, disjoint ranges, probe returns and count by distances are verifiable on polynomial arrays by length induction and [PI-89](induction65.md) as in PI-124. A violated bound, erroneous output or hidden origin information would refute this proof.

## Exact transfer and limits

Substitute (2) for (1) in PI-124's last section, including the same short exclusion and polynomial batch. The PB, FP and T-verified versions remain separate. For successful survivors of length N with E epochs,

    E B − Σᵢ max(Iᵢ,Dᵢ₋₁,₁,Dᵢ₋₁,₂)
      < B+N+2h(N+2)+(4B+7) floor(4Q(N)/M).

Every unit deficit is charged, with no additive term per epoch. For example a fixed fraction of epochs each saving only one update suffices eventually when N is sufficiently large compared with B h and the parameters grow. Indeed E≥t/B, the probe fraction is o(1/B), and t must be Ω(Q(N)) to survive when N/(Bh) tends to infinity. This improves PI-124 even when work displacement nearly attains the full epoch length. An absolute displacement B on a fresh blank ray still saturates the maximum. The test does not turn high traffic into intrinsic SAT cost. In particular increasing d can increase the polynomial horizon obtained from PB. No comparison between that horizon and M follows.

Compare [A108](../results/A/cycle108.md)'s mandatory flag slots, [E100](../results/E/cycle100.md)'s hidden wall and parent repository zipper representations in the independence attack notes. The single-update overlap here is an explicit controller construction. No off-model speedup or priority claim.
