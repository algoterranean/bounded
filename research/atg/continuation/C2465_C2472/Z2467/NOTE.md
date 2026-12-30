# Z2467 — actual uniform native search-shadow serialization

Closed the variable-code serialization interface of ROOT2463's checked native search-to-decision shadow. The historical native table emitter ControllerSearchBuffer supplies actual ordinal j/27, literal search-table row retrieval, destination and action extraction, unary row bound/header, and output move. This module changes the third tape write to exactly the old append action (including a literal zero on no output), as needed by the semantic shadow, rather than preserving the third scanned cell as the older buffer compiler did. The remaining four physical writes and all head moves match the exact eleven-field canonical shadow row.

The real native WRep program emits each translated row and flattens the full variable table, retaining the actual q header and final mark. It accepts the marked literal native search code directly as its argument, not a host-generated fixed table or an assumed compiler.

The exported serialize_rep and serialize_exact show actual native WRep and exact literal serialization of SearchShadow2463.shadowCode for every legal search code. serialize_parse additionally transfers actual successful native search parsing to actual decision shadow parsing, using canonical parser re-encoding and verified shadow legality.

12 checked theorem-axiom audits, Lean 4.26.0, standard axioms only, no sorryAx. The exact shadow-code output is available to D2466's explicit-paid-clock native interpreter. The decoder, candidate clock loop, verifier and complete BRCP positive-model body are separate obligations. No unconditional I3/U2 result asserted; no push.
