# D3348 — explicit arithmetic state grammar for historical QueryKernel

## Result and exact source

D3332's five-work → packed-grid two-work compiler and D3340's query-as-data adapter previously assigned *reachable* target labels by a Python worklist. That finite standard compiler did not provide an explicit arithmetic label index for arbitrary internal source codes. This cycle replaces that enumeration with a disjoint rectangular grammar, `indexed_kernel.py`, preserving actual physical operations. It is directly consumed by A3345's wrapper encoding. No dependence on proof of P=NP.

For a historical valid marked five-work source E with q>0 running states,

- source scan row index is (r=243(4s+a)+81b+27c+9d+3e+f<972q);
- source physical row length is (u=|q+1|+22), source row begins at (q+1+ru), and destination / eleven action fields are extracted from those literal E bit windows. `RowWindows` implements this actual extraction, after the original whole-code N.parse syntax check. No lookup by distinct action values.
- Partial-read context indexed by (121s+(3^i-1)/2+t), (0≤i<5,0≤t<3^i), where t is the accumulated i trits, because 1+3+9+27+81=121. Full choose slot uses (243s+t).
- Write context indexed by (5r+i), (0≤i<5), where r is **actual originating source scan row**, not destination state. On choose alone a tuple-compatible RowActions stores this ordinal; even if all source rows have identical destination and actions, tags retain their original provenance. The subsequent literal D3332 physical transition code uses the same tuple values, and retains the provenance until finish.

`names(q)` is the fixed list of 27 disjoint blocks, with the exact counts shown in the code. Their total oldCount=339477q+18. Query side L/D/R multiplies by 3, arrival count is 2(q+2), cleanup count 14, thus **coreCount(q)=1018433q+72**. Initial label START=0. No reachable-state BFS or dynamic deduplication. `IndexedKernel.encode_core/decode_core` and `ordinal_row` are literal arithmetic indexing and direct source-bit lookup. The wrapper can shift the whole core by its fixed static state count. Terminal YES/NO are outside the running core count.

### Finite grammar closure (external argument)

Every successor of a permitted old tag remains in the stated blocks or is terminal:
- init 0..16 ends rew(boundary0); boundary/right/append preserve s and append index 1..15; final append goes rew(beginread with i=0 and empty acc).
- find of track i starts a skip ≤14, with either at-read or at-write continuation. In at on zero, skip 14 to same continuation; at one goes rback/wback; other trit rejects. A skip decrements to zero then enters its bounded continuation. Rew preserves its permitted target until sentinel.
- rback→rhigh→rlow retains same indexed context; rlow accepts trit <3, appends one trit; if i<4 the partial context advances, else full choose. Reject otherwise. Choose only selects literal r and attaches provenance; write phases never change r.
- beginwrite/find/at/wback/whigh/wlow/wmark retain r,i. Move uses direction 0/2 and counter 14 down to 0; crossing left sentinel yields skip-set of length ≤14, crossing right rejects. Set rejects nonzero marker or sets it and rewinds to after. Stay and left clamp have the same final marker address. After advances i if i<4, else finish. Finish chooses boundary d when d<q, terminal otherwise, from actual parsed row.
- D3340 wrapper tags are core(side), arrive(left/right,destination) with d in boundary or signs, clear_find/clear_left(side,sign), qrew(sign). Their finite transition cases preserve the grammar. Off-invariant physical scans can terminate NO; the physical simulation/cleanup claim remains guarded by valid query interface.

Mixed-radix division/remainder recovers each block's index, and per-block decode/encode inverse follows from the disjoint ranges and actual ordinal carried in RowActions. The data representation used for the Python control labels is standard/external. It is **not a historical PA object-language code constructor or a theorem that its full physical computation exists in every nonstandard PA model**.

## Packed-grid macro invariant

`Macro3348.lean` checks same 15-cell column addresses as actual D3332, trit pair high/low and head flag. Address injectivity; exact read from high/low pair; final whigh/wlow + old-marker-clear + destination-marker-set preserves encoded source tape and head (including same-position stay/clamp); arbitrary different track unchanged. Thus five independent per-track updates preserve the source representation, provided the literal finite-state scans land on the appropriate addresses. This complements the external scanner/macro induction from D3332 and D3340; it is a Lean theorem about the update maps on Nat-indexed grids, not an arbitrary PA-model execution proof. `Ordinal3348.lean` checks literal scan bound/injectivity, partial-read bounds and extension, write slot inverse/bounds, exact core counts, action-window bounds and nonoverlap.

## Controls and checks

- 14 newly printed Lean principals, no sorryAx; standard axioms only. Ordinal 10, Macro 4. (Old marker arithmetic repeated as helpers but not counted.)
- Exact rectangular inverse across **all 1,018,505** q=1 labels with every source row identical, proving control tags do not silently coalesce ordinal provenance.
- Three actual historical source programs, q=1,2,1; 3,888 literal row-window extracts independently compared with original N.parse; 126,828 original QueryKernel vs rectangular successor/action comparisons over all 36 physical scan tuples per selected block-boundary/sampled ordinal; 18 actual physical macro executions/76 source steps on nonempty/empty query with arbitrary metadata offsets. Exact query data and source simulation, cleanup or live prefix, unchanged original raw head. This is not a full materialization of all target rows (rectangular descriptions are much larger than old reachable-state BFS).
- A3345 separately executes literal rectangular-wrapper bits on original mixed q4 witness test. No claim of full all-model syntax or receipt closure from these finite controls.

Replay with pinned Lean 4.26.0:

```sh
lean Ordinal3348.lean
lean Macro3348.lean
python -u controls.py
python -u inverse.py
sha256sum -c SHA256SUMS
```

No new independence theorem: this removes a concrete *standard finite compiler representation* obstacle in the PA PosFast(O) route. Remaining exact all-model bridge is to give literal arithmetic formulas for the block grammar/destination/action bits, prove totality of marked code-word construction and original historical validator, and internal physical bounded-run simulation for arbitrary internal e,d. Neither the original D equivalence in PA nor any D-independence follows from this cycle alone.
