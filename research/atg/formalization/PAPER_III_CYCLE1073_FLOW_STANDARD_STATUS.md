# Cycle 1073 — Paper III clause (4), actual standard integral flow/cut witness construction

Five new pinned Lean 4.26.0 owner-checked modules (41 printed theorem axiom sets, standard only; independent replay queued). All finite directed unit-capacity graphs with distinct source/sink and no entering source/no leaving sink, exactly FlowGraphValid scope. Interior self-loops and antiparallel arcs allowed.

- PaperIIIFlowStdAugment1073: actual Boolean unit-flow support preserving residual edge update: if original forward arc unused, insert; otherwise remove used backward arc. Exact integer divergence change +1 at start, -1 at end. Row/column weight sums equal actual finite cardinalities.
- PaperIIIFlowStdPath1073: a genuine simple residual path yields sequential actual edge updates. Earlier updates cannot affect either directed arc of a later path edge because path vertices are distinct. Prefix divergence telescopes; no fake flow.
- PaperIIIFlowStdCut1073: feasible augmentation raises source/sink value exactly one; interior conservation unchanged. For cut C, sum of divergences inside C equals crossing outgoing minus incoming weights (actual finite double-sum cancellation). If sink unreachable from source, all outward crossing original arcs used, all inward crossing flow arcs absent. The residual reachable set gives equality with actual capacity. Finite maximal feasible value found with Nat.findGreatest, bounded by number of vertices, so no augmenting path. Both standard_maxflow and standard_augment_or_cut verified.
- PaperIIIFlowStdPack1073: actual canonical packed edge matrices, onehot prefix count words, rectangular outgoing/incoming count tables with exact row recurrence, bounds, uniqueness. No external counting oracle.
- PaperIIIFlowStdAdapter1073: actual finite feasible relation yields literal FlowValid with packed tables; arbitrary supplied FlowValid yields exact feasible relation by induction on count rows, not assumed correctness. Actual flattened crossing-bit count equals nested edge capacity via finite row-major equivalence. Literal CutValid produced with represented cut, crossing word, and count record. The final standard FlowMax/FlowAug interface attachment is owned by formal757 separately.

This establishes standard finite witness existence at the manuscript's graph scope. Countermodels / literal theory independence are separate work by formal757; no unrestricted graph theorem or stronger theory assertion from these standard proofs alone.

Frozen source hashes:
5605bbddadfab59fee1ae11ef478e289190c7f68732cc46d8a24decf43ffbd1f  PaperIIIFlowStdAugment1073.lean
1c85f16eb138ede4b206ac7f4da77d873e734341c2f1030f41bcf0731b7f3bea  PaperIIIFlowStdPath1073.lean
e0f0f7afc7351dba5d3f79455be27cc32a91324650b4eb07e4a29d00cabd74d2  PaperIIIFlowStdCut1073.lean
41f73cb94b36a501718e7022e380e7be10362c49675f9b3581c1ba45e896c70c  PaperIIIFlowStdPack1073.lean
8d628c790ec6e935d9fc280ccbc9752f0360f3155d9b1abfbcd3d862d1394c38  PaperIIIFlowStdAdapter1073.lean
