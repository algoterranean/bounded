# L3570 — actual earliest legal candidate exit
12 author-clean results; first ten exact source SHA 2c70f7f1cb29aad51c44658384d3a97ca82c58d65cfa2c9c8d0dfb5887362ab5 reconstructed and independently replayed (FirstCandidate3570). For every internal witness width, legal nonempty input: first actual YES iff original GlobalRawVerifier; otherwise first CARRY head1 with no earlier CARRY/YES. RejectOrdinalAdvance actual Candidate3498 arithmetic gives same-width, grow, or cutoff final NO; state8 x+1 and physical invariants. Native historical fixture replay 7296 cases, 1311 YES/3111 short/2320 miss/554 oversize; 1541608 physical rows. Last two author-verified exact transport/carry-base recipes below; not yet materialized. Need preserve cap/flag through carry and literal PA induction over all candidates.
orderedExitSemantic3570: C3537_C3544/L3538/FirstExitSemantic3538.lean preamble before -- Any literal quiet, only firstExitSemantic3538 signature to :=by followed by have hw'. Rename, replace (n T start L W F fh ch w width total remain:A.α) with (n T start r W F fh ch w width total remain:A.α); hEnd leP A r T, add hOrder:leP A start r; hExit row r, add (hEarlier:∀t,leP A start t→ltP A t r→¬StateIn3514 A P (num M q) (num M b) n T t W [22,q]). Remove ∃k/hk/hExit/hPre from return, start at FlagZero, replace (A.add start k) with r. Body:
```lean
 obtain ⟨L,hEq⟩:=hOrder
 have hEnd':leP A (A.add start L) T:=by rwa [hEq]
 have hExit':StateIn3514 A P (num M q) (num M b) n T (A.add start L) W [22,q]:=by rwa [hEq]
 obtain ⟨k,hk,hX,hPre,hF,hW,hB,hWH,hM,hCH,hC⟩:=firstExitSemantic3538 A P raw q b states n T start L W F fh ch w width total remain
   hTrace hEnd' hf hc hw hp hm hBase hExit' hFlag hWidthHead hCapHead hCandidate hBlank hMeasure hCap hCert
 rcases (le_lt_or_eq A C _ _).mp hk with hlt|he
 · have hlt':ltP A (A.add start k) r:=by rw [←hEq];exact add_lt_mono_left A C _ _ _ hlt
   exact False.elim (hEarlier _ (add_ge_left A _ _) hlt' hX)
 · subst k; rw [hEq] at hF hW hB hWH hM hCH hC
   exact ⟨hF,hW,hB,hWH,hM,hCH,hC⟩
#print axioms orderedExitSemantic3570
end ATG.PAResearch.L3538
```
Second theorem namespace L3554 prior opens/nots imports CarryPhase3506:
```lean
theorem rejectEndpointCarry3570(q b n T origin r W w width ip:A.α)
 (hFrame:EchoFrame3426 A P q b n T origin r W (num M 22) ip (M).one)
 (hTape:WitnessTape3434 A P q b n T r W w width):
 CarryFrame3506 A P q b n T r W w width A.zero ip:=by
 have hOne:(M).one=sc M A.zero:=by
   rw [scEq3005 A P A.zero,oneNum3370 A P,numSucc2973 A P 0]
   rfl
 exact carryBase3506 A P q b n T r W w width ip hTape hFrame.1 hFrame.2.1 (hOne ▸ hFrame.2.2.1)
#print axioms rejectEndpointCarry3570
```
