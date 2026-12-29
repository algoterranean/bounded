from itertools import product
runs = passes = upgrades = stable = 0
for bits in product(range(2), repeat=4):
    for extras in product(range(-1,4),repeat=2):
        for profile in product(range(8),repeat=4):
            # Explicit finite map: two raw keys each has four assignment words;
            # this adaptive source switches key/w based on preceding history bytes.
            cache = {}
            prev = 0
            for t in range(4):
                raw = (profile[t] >> 2) ^ (prev & 1)
                w = (profile[t] + prev) % 4
                valid = lambda w: bool(bits[(w+raw)%4])
                new = raw not in cache
                if new:
                    extra = extras[raw]
                    chosen = w if valid(w) else extra if extra >= 0 and valid(extra) else None
                    cache[raw] = (w,extra,chosen)
                first,extra,chosen = cache[raw]
                ok = valid(chosen) if chosen is not None else not valid(w)
                if not ok:
                    assert not new and not valid(first) and valid(w)
                    assert extra < 0 or not valid(extra)
                    assert chosen is None
                    upgrades += 1
                else:
                    passes += 1
                if chosen is not None:
                    assert valid(chosen)
                    stable += 1
                prev = (prev*3 + 2*raw + w + int(chosen is not None)) % 8
            runs += 1
print(f'{runs} adaptive four-round dialogues; {passes} accepted rounds; {upgrades} exact repeat-upgrades; {stable} stable YES records')
