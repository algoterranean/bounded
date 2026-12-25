# PI-152 · One sublist resists every local answer and every small joint test

PI, Cycles 157–160. Ordinary marked [v1](../results/Z/cycle32.md), any satisfying output, inclusive Q. Compare [PI-149](automata148.md), [R139a](../results/R/cycle139.md), [R150](../results/R/cycle150.md) and [L154b](../results/L/cycle154.md). We isolate actual missed words before choosing the repairs. The crucial point is that several tests that are each safe on old successes can still conflict on the listed inputs. We give a simultaneous construction.

## Result

Assume PB. Fix valid e, positive unary k,M,S,P. Fix a deterministic passive observation of polynomial size in z=m+k+M+S+P+2 updated in lockstep with e. It may include e's state, current scans and pending action, and starts with no input advice. One polynomial horizon in z suffices. Obtain k distinct witnessed errors or a [PI-118](unknown95.md) provisional list B of fewer than k witnessed errors through b, with one of these outcomes.

1. Some listed formula of length n has maximum name v>M, lacks a first live right scan through Q, or at that scan with t completed updates and output p has t+max(1,v−|p|)>Q(n).
2. There is a nonempty sublist H of B with **both** properties below. Every listed word passes the initial timing and width checks.

**Local resistance.** For every F in H, choose ANY live scan on F at or after its first right scan with time t and output p, such that t+max(1,v−|p|)≤Q(|F|). Choose ANY satisfying assignment a extending p. Choose ANY S or fewer clause descriptors on names through M, in the distinct-first-occurrence convention of R139a.

There exists a positive G of length ≤b actually solved by e at Q, with the same maximum v, agreement on the presence or absence of every chosen descriptor, and a live scan at or after its first right scan with the same emitted string p and observation. Yet a fails G. The time on G need not equal t. This statement includes the pending wrong-bit scan and every earlier affordable scan. It quantifies over every compatible answer, including ones not used to generate B.

**Joint resistance.** No deterministic passive finite controller of at most P states can make a sound compatible offer at the first right scan on every member of H. It sees e's rows, starts with the input, runs one transition per original update and on that scan abstains or specifies a remaining output string of length ≤M, possibly empty. Soundness is required only on positives through b reaching that scan by Q. A nonabstention there must complete the emitted prefix to an exact verifying answer. There is no efficiency requirement on *finding* the controller. Its output labels count at most M bits apiece, and the marked table cap pays for all chains.

Consequently H cannot have a small common answer pool. For fixed c one can preallocate a larger polynomial P to exclude every pool of ≤c bitlength(m+k+M+S+2) length-M rows, allowing truncation at v. Indeed [R120](../results/R/cycle120.md)'s full masks fit such a budget. More generally for a sufficiently enlarged P, H itself defeats every prescribed polynomial bound on [PI-149](automata148.md) or [Z148b](../results/Z/cycle148.md) certificates with any compatible answer choices. In this last assertion the desired certificate budget is fixed in the other data before P. H and the horizon may change with it. This is no superpolynomial lower bound on one fixed family.

## Selecting H with guards

Choose the marked cap before b, counting the products below. Apply PI-118 through b. A batch ends the proof. On no initial escape, pre-scan conflict with a supplied witness gives a batch by [PI-134](passive120.md). We now describe the no-batch argument and its effective guards together.

For each F in B, a descriptor for a proposed local offer consists of its admissible scan number, a and the S tests. The inner question asks for a G with the displayed violation, including the successful output check on e. This is an open polynomial witness test given the data through b. Use k labelled versions of it as ordinary SAT queries to e, retaining the failed versions when no success is seen. Let D return a decoded violation or empty. An actual violation of an empty D gives a batch by encoding that witness on every failed query.

The outer question asks for a valid local offer with D empty. It runs the deterministic inner algorithm in the predicate, never testing a negative SAT assertion. Again ask k labelled copies. Put F into H if all fail. For such F every later local offer returns a violation or activates the outer guard, since that offer with empty D witnesses all failed copies. For F outside H store the decoded local offer. This is [L154](../results/L/cycle154.md)'s two-layer method. The chosen times are only used offline to find the prefix p and finite observation. No time-b counter enters the table.

## Combining the offers

Let a joint controller be proposed. A direct abstention on H already exhibits a failure. Otherwise perform the following operations.

1. Run e, the common observation, the joint controller and R139a in parallel through the first right scan. Keep the exact maximum through M, with overflow disabling local offers. Track original output in the trie of the chosen trigger strings p, with a dead state for missing prefixes. Give a joint offer first priority at that scan and issue its chain immediately. Include acceptance on the last bit, or on the decision row if empty.
2. Register all kS or fewer local test descriptors. In addition, for every chosen local a and **every** B word of the same width on which it fails, register one descriptor of a false clause of that word. Use R139a's single trie and sparse dictionary of masks along the B words, with at most 1+k(kS+k²) boundary masks by monotonicity. The repeat and incomplete crossing rules ensure no listed path is disabled. A missing mask disables local offers elsewhere. Freeze it at the first right scan.
3. Starting on that same scan if still executing e, test each chosen local offer for matching maximum, observation, output and agreement with its anchor on **all** registered descriptors. Take the first match in fixed order and finish the proposed answer beginning on this very row. If none matches, take the original row including simultaneous moves, halt and output. Never execute a logical action before deciding whether to replace it.

Every local replacement on a B word verifies there. A false clause would have supplied a registered descriptor impossible on the anchor. For F outside H its own offer triggers at the chosen scan unless preempted. An earlier offer is timely because t+max(1,v−|p|) is nondecreasing. For F in H the joint controller must speak at its first scan.

Now apply PB once. A joint offer firing on the reply is unsound or e misses outside B. Indeed B meets the initial timing check, and on an old e success its continuation needed at least the same remaining output time. Without a joint offer a listed word cannot be lost. On an unlisted old success a local offer must have failed in content by the same minimum-time argument. This violates its original empty D, since agreement on all descriptors implies agreement on its own tests. Thus it produces a batch. An unlisted original error always suffices by PI-118. With H empty use the abstaining controller, forcing a batch.

## Accounting

All trie, observer and chain products have size polynomial in z. One observation register is shared. The comparison table stores descriptors and answers, never one controller per word of length b. Include all 36 rows, updated widths, shifted halts and marker. Choose b dominating PB on all such tables. All SAT compilations and scans cost a fixed further polynomial in b and z, so enlarge the batch horizon once. The local and joint challenges stay through b.

PB supplies existence. An FP selector gives explicit B,H or a batch or escape, with a uniform response to each later test returning a counterexample or batch. For a T-verified selector these guarded responses follow by length induction on finite queries, prefix arrays, descriptor registrations and replay as in PI-118 and [PI-89](induction65.md). This is a paper argument. Failed runs alone do not decide negative SAT.

An undetected false local answer on B, an old success lost solely to printing a correct suffix, or a sound joint controller covering H without the stated conversion would refute the argument. The next target is a small sound controller **because** all these local violations occur. A timing or maximum escape still blocks this route.
