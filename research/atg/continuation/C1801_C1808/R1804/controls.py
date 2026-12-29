import itertools, random
rng = random.Random(1804)
tables = 0
for r in range(1, 6):
    n = 2**r
    for k in range(1, 7):
        target = tuple(rng.randrange(2) for _ in range(2**k))
        for _ in range(12):
            rows = []
            choices = []
            for p in range(n):
                row = list(target)
                for j in rng.sample(range(2**k), rng.randrange(1, 2**k+1)):
                    row[j] ^= 1
                rows.append(row)
                choices.append(next(j for j in range(2**k) if row[j] != target[j]))
            for p, row in enumerate(rows):
                bits = [any((q == p) and ((choices[q] >> b) & 1) for q in range(n)) for b in range(k)]
                idx = sum(v << b for b,v in enumerate(bits))
                assert row[idx] != target[idx]
                tables += 1
patterns = 0
for count in range(1, 7):
    for target in itertools.product((0,1), repeat=count):
        for accepted in itertools.product((0,1), repeat=count):
            # Actual bit existence: one short certificate if accepted, none if not.
            records=[(q,) if q else () for q in accepted]
            bits = tuple(int(bool(r)) for r in records)
            mismatch=next((i for i,(a,b) in enumerate(zip(target,bits)) if a!=b), None)
            assert (mismatch is None) == (target == accepted)
            if mismatch is not None:
                assert accepted[mismatch] == 1-target[mismatch]
            patterns += 1
windows=0
for K in range(1, 12):
    for t in range(2, 12):
        for a in range(4, 9):
            m = 2**a
            M = m**t
            k = M**(2*K)
            assert 2*M+1 <= k
            assert (2*M)**K == 2**K * M**K
            assert M**K * M**K == k
            assert m**t <= M
            windows += 1
print(f'compact-table={tables} exact-polarity={patterns} integer-windows={windows} total={tables+patterns+windows}')
