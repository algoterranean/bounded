"""Finite controls for A28. No full v1 compiler or asymptotic bound is tested."""
from itertools import product


def parity(mask, x):
    return (mask & x).bit_count() % 2


def check_fields():
    # Three two-bit index fields, output positions 1 to 3. Remove every
    # field containing a parity involving three input bits.
    cases = 0
    for masks in product((0, 1, 2, 3, 7), repeat=6):
        fields = list(zip(masks[::2], masks[1::2]))
        light = [(a, b) for a, b in fields if max(a.bit_count(), b.bit_count()) <= 2]
        lost = len(fields) - len(light)
        assert 3 * lost <= sum(v.bit_count() for v in masks)
        for x in range(8):
            def support(records):
                return {2 * parity(a, x) + parity(b, x) for a, b in records} - {0}
            full, cheap = support(fields), support(light)
            assert cheap <= full and len(full - cheap) <= lost
            cases += 1
    return cases


def check_affine():
    # One arbitrary parity constraint. Each block is a pair of
    # coordinates, each allowed to inspect only half the raw bits.
    cases = 0
    for mask1, mask2, c, x in product(range(16), range(16), range(2), range(16)):
        target = parity(mask1, x) ^ parity(mask2, x) ^ c
        mask = mask1 ^ mask2
        output = (parity(mask & 3, x) ^ c ^ 1, parity(mask & 12, x))
        assert output[0] ^ output[1] != target
        cases += 1
    return cases


def check_local():
    # Four independent hidden choices. Each selected block may also
    # change one of its four positions. Every concatenated draft fails.
    centers = (0, 15)
    survivor = next(x for x in range(16) if all((x ^ c).bit_count() > 1 for c in centers))
    goal = sum(survivor << (4 * i) for i in range(4))
    cases = 0
    for choices in product(centers, repeat=4):
        for noise in product((0, 1, 2, 4, 8), repeat=4):
            draft = sum((c ^ z) << (4 * i) for i, (c, z) in enumerate(zip(choices, noise)))
            assert draft != goal
            cases += 1
    return cases


print("A28 finite controls", check_fields(), check_affine(), check_local())
