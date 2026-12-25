# PI1016 checked field-incidence kernels (separate from first three Rev941 papers)

Source: BilinearPath.lean, Mathlib v4.26.0 pinned, independent review in REVIEW_NEXT.md. 22 theorem declarations compile, all 22 axiom prints have only Lean foundations (propext, Classical.choice, Quot.sound or a subset). Actual generic Field structures and nonzero homogeneous coordinates, not abstract geometry hypotheses.

- v_zero, u_zero: at either projective-line boundary chart, force extreme coordinate of linked projective plane and exclude its zero-vector boundary.
- w2_nonzero, w0_nonzero, ends_nonzero: actual nonzero coordinate implications needed for normalization.
- link_power, link_ratio: actual homogeneous quadratic power identity and field-valued ratio, from the two incidence rows.
- bridge_v_zero_iff, bridge_u_zero_iff, bridge_ratio: exact chart propagation and scalar squaring on nonzero denominators.
- terminal_chart, terminal_ratio: terminal row with nonzero coefficient forces both line coordinates nonzero and terminal ratio squared equals coefficient.
- binary_terminal: using two actual distinct coefficient rows and a nonzero anchor line, every projective solution is on exactly the appropriate scalar branch, with the other anchor coordinate zero; excludes a spurious double-zero terminal.
- chain_power, terminal_tower: iterated power and actual finite chain root identity.
- homogeneous_path_root: actual finite full homogeneous path plus terminal row implies a root of degree 2^(n+1) binomial in the coordinate field. Proves nonzero denominators backward using a forward propagation contradiction, no assumed chart.
- pure_binary_path_root: purely binary terminal path yields a root of one of the two indicated binomials.

- lift_link, lift_bridge, lift_terminal: literal coordinate lifting from an actual root.
- path_exists_iff, pure_binary_path_exists_iff: bidirectional exact ordinary all-field existence equivalences, no chart premise on the homogeneous side.

Unmechanized: finite-field irreducibility/order valuation, multihomogeneous Chow/Bézout/regularity proof, generic acyclic capacity theorem, literal native field checkers and bounded arithmetic modeling. Therefore the rigorous independent prose proof of PI1016 is stronger than this current Lean file. No full formalized independence theorem or balanced search-complexity result is claimed.
