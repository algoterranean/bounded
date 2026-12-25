# Cycle 1088 — literal coordinate query bit-pass verifier

## Checked implementation and resource theorem

Six new modules compile on Lean 4.26 pinned Mathlib. Twenty-eight theorems were checked with only ordinary propext/Classical.choice/Quot.sound (some fewer); no sorry. Includes actual formulas/algorithms, not externally stipulated polynomial output bounds.

- **PaperIVCoordinateBitSteps1088**: synchronous adder with one carry bit, actual two-bit reads and one output bit, one tick per bit plus halt; arithmetic correctness, no overflow, exact tick count; actual little-endian comparison with one-bit state; equality by two comparisons.
- **PaperIVCoordinateAccum1088**: actual repeated masked add on bit register streams, radix 2/3 scaling by two/three bit additions, repeated-power pass, register zero/one and padding. Exact numeric semantics and charged scan/return bounds in the pass model.
- **PaperIVCoordinateParsedVerify1088**: full chosen sum and all sum, power computation, two strict promise checks, equality, mask count, charged overhead. Exact C1087 branch acceptance with a polynomial bound from the arbitrary decoded query shape. The word serialization in its bridge theorem is the resulting register content, not a numeric implementation step.
- **PaperIVCoordinateRawParser1088**: actual unary header scans, width-bounded word scans, trailing rejection. The parser returns raw bit fields without computing binary words as naturals during execution. Numeric query equality and all-input cost ≤16(L+1)^2.
- **PaperIVCoordinateRawVerify1088**: composes raw parser, actual padding, bit arithmetic and mask check; exact match to C1087 verify for both radices, every query and mask including malformed. Cost ≤140(L+1)^2 in compositional synchronous bit-tape pass model, with L=raw input length.
- **PaperIVCoordinateFixedBitVerify1088**: actual fixed-length witness adapter; length pair-scan, exact raw parser, prefix take, all-zero tail scan, raw verify. Exact match to PaperIVFixedWitness1088.fixedVerify for every input/witness, and budget ≤180(L+1)^2 in this model. A wrong witness length short-circuits after ≤L+1 length ticks.

Important limitation: these are executable finite-control bit-pass transition recurrences composed with counted control, copy/zero-padding and return/rewind allowances. They are not an actual PNP single-tape machine implementation, nor a formal simulation of every control-tape/row dispatch into a fixed multitape transition table. The declared budget charges outer copy and row traversals but physical orchestration/native clock correctness remains distinct. Therefore these results strengthen the verified algorithmic verifier and do not by themselves close a theorem in the project's conventional P/NP machine class or all complexity metatheorems.

## Frozen source SHA-256
~~~
aabc4c93eb765d31403f4d2a19f3ce9c95f0d4cb3f1f60e3bbbd52ce0640b6e6  PaperIVCoordinateBitSteps1088.lean
f5cf92d6e8a19211240701e22adbbaacb92b9205b998db8c5839f8647bc37dd2  PaperIVCoordinateAccum1088.lean
ab5f62ab3617fed097f8a924dd000b2d766c556116641aeb7501977cc6e500a1  PaperIVCoordinateParsedVerify1088.lean
74f6162293f924cab10209c7a79260aa89b72718812d044e4e2d3220f174985e  PaperIVCoordinateRawParser1088.lean
f8e783e16b6bfa7a2366c102d64e911a6924745818264cda61685a756e08ccbd  PaperIVCoordinateRawVerify1088.lean
e944d6b2310129ad285020e9b11fd496a23945ff78cbf604b787a0517c5a32d1  PaperIVCoordinateFixedBitVerify1088.lean
~~~
