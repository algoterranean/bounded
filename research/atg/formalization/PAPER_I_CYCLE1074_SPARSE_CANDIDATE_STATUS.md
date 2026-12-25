# Cycle 1074 — exact actual sparse reference candidate query

Pinned Lean 4.26.0, three frozen owner-checked source modules (13 printed theorem axiom sets, standard axioms only, no sorryAx; independent replay queued).

- PaperISparseBoundedValue1074: actual native padded big-endian encoding always preserves unary input value, even when padding width cannot fit the shortest representation. Equality to supplied digits therefore iff exact native input unary length equals beValue. Finite bounded native least scan gives exact value when under cap. No exponential unary output from input digits alone.
- PaperISparseCandidateFields1074: original sparseIndex j recovered by previous actual jWord. Reverse physical ordinal tail of j produces original prescribed payload, not modified enumeration. Native left/right parse with malformed defaults. Real coefficient is < j+2, so boundedValue enumerates only j+2 unary candidates. Actual positive coefficient/default conditions reproduce candidate j exactly (valid positive coefficient, malformed readPair, valid zero coefficient).
- PaperISparseCandidateQuery1074: actual marked code word, original raw F, actual unary coefficient times literal polynomial clock (|F|+2)^s are packed into the original native accepting-machine query format. query_rep proves WRep total on all raw inputs, and query_exact gives exact original query on every distinguished F, for arbitrary fixed s. No assume-termination or artificial clock.

The subsequent use of this query in the original native reference R_s is owned by search758. This component proves the compiler/clock interface, not the full sparse lower-bound theorem by itself.

Frozen hashes:
c9ed0c791c0778bc9a6a771b1b2becc76b4072c9b847589fbd1fecfeb9f0f09b  PaperISparseBoundedValue1074.lean
f7190da79ca560ab6d6f2e2c2307d4aa4a8c3ecdd29252e0e4e21ed5d4cacaa2  PaperISparseCandidateFields1074.lean
691f703892893099225995fda95a06090360e6cd7f724e38e67de01f50db5759  PaperISparseCandidateQuery1074.lean
