# Independent recovery audit, 2026-12-30

## Provenance

Public checkout base is commit 2f081fc81de5ba320e460931657e0c70fee87d78, "Add Paper V summary and verification links to README". The locally restored remote-tracking refs origin/HEAD, origin/main and origin/paper5 match this commit. The current branch is brcp-pa-recovery; prior to saving this audit the only working-tree changes were the newly reconstructed recovery_20261230 directory. The tracked base has no paths for loops starting C2473, C2481, C2489, C2497 or C2505, and earlier reported local commit IDs a4739cf3, 76b0d7be, 3cb9af9d, d1989cbe, 1a444495, 5907d1e9 are all absent from the recovered repository's object database (checked with git cat-file, not a claim about inaccessible external storage). See base-check.log. No remote action from this audit.

The seven role/root recovery manifests all verify against current recreated files, 86 listed files total. These are new SHA256 seals for reconstructed content. The old hashes/original post-C2472 Git objects and exact original sealed proof folders were not obtained. All role READMEs/RECOVERY notes distinguish historical counts from new replay, identify missing source/interface claims, and do not claim bit-identical restoration. Some reconstructed Lean declarations/proof bytes happen to reproduce old names or quantitative counts; that is not evidence of original byte identity. No original old checksum comparison has been made.

## Fresh Lean replay (different from historical audit totals)

Pinned restored Lean 4.26.0. Independently reran actual recreated sources with fresh temporary olean outputs/dependencies. G's GradedTruth2484 used as dependency of FiniteReflection2500; L's actual public PaperII.lean was rebuilt before NativeRosterRecovered (its historical declarations are NOT counted below). Z rechecked again when its late Threshold2475 file appeared. D's own role replay is author self-replay, not independent.

| Role | Fresh printed principal axiom checks | Axiom-free |
|---|---:|---:|
| A | 32 | 12 |
| D | 16 | 4 |
| G | 20 | 2 |
| L | 25 | 2 |
| R | 23 | 3 |
| ROOT | 13 | 4 |
| Z | 25 | 6 |
| **Total** | **154** | **33** |

All passed; no sorryAx or unexpected axiom dependencies, only standard foundation axioms propext, Classical.choice, Quot.sound. Some harmless unused-variable warnings. Number counts explicit #print axioms, not every helper theorem declaration and not mathematical novelty. See lean-replay.log and z-final-replay.log. D, G etc contain representative cores only: earlier actual native PA internal graph/CRT/β source, complete ring-DAG checker source, original finite controls, and many other original modules were NOT recovered/replayed. The restored public base already contains through C2472; this audit does not redo the full archive or re-establish seven main conditional results from scratch.

Historical prior audit totals explicitly distinct: X2496 73 prints, X2504 64, X2512 47 (plus earlier individual counts in reconstructed Markdown). Historical finite control counts are preserved there as recollection, not claimed freshly run here.

## Fresh actual ER artifact replay

R recovery independently regenerated actual triangle modular-charge proof bytes. Reconstructed source and separately stored compressed/expanded proof artifacts were independently rechecked again in this audit, including gzip decompression. The independent triangle input generator X/check_charge_source.py uses no producer import: exact 45 guarded mod2/mod3 local forbidden-clause list matches all three recovered source fixtures. The proof checker confirms actual extension freshness, RUP unit hints, reverse conflict resolution, explicit weakening and terminal clause. Independently reexpanded RUP proof parsed objects equal the newly stored expanded ER proof parsed objects; this equality is to **recreated files only**, not lost original bytes.

| Fixture | RUP records | Explicit ER records | Actual conclusion |
|---|---:|---:|---|
| Direct mod p | 2,089 | 9,875 | empty clause |
| Lifted mod4 branch | 528 | 1,585 | selector unit [1], not entire refutation |
| Full lifted mod4/mod9 | 9,710 | 79,947 | empty clause |

All pass, see er-replay.log. Full lifted expansion: 72,874 ordinary binary resolutions and 4,544 weakenings. Direct expansion: 8,437 binary resolutions and 690 weakenings. Proof-relevance limitation from prior audit remains: powered scalar equations may be proved under an already refuted guard, not a faithful necessary balanced-tensor proof step. Lifted example larger, not evidence of general advantage or lower bound. These are real regenerated ER proofs for one actual graph fixture, not completed generic RingDag→historical EF bytecode, native PV soundness proof, universal receipt supply or general independence theorem.

## Mathematical scope

Recovered notes preserve explicit BRCP premises (valid literal packs, original computational GlobalSafety; ambient-soundness strictly stronger), normalized-scale obstruction conditional rather than obsolete ETH premise, restricted structured-roster solutions, exact-support vs feasible selected support distinction, EF certificate polarity and external vs internal degree/cost requirements. Oliveira 5.15 proof-completion and ω1/cap mechanisms remain conditional on actual missing PIND-preserving extension or proof-flow, not a solved open problem. Ordinary PA finite-indicator criteria and finite proof-dependent reduction do not establish local consistencies or exact named native BinaryTDec transfer. Representative reconstructed source verification does not strengthen those external claims. No original proof or new research result is claimed by this recovery audit. No push.
