"""Finite convention checks for Z28. Run with Python 3, no dependencies."""
from itertools import product

BLOCKS = ("000010100101011100101001", "000011100101010100101001")


def counter(bits):
    word = "".join(BLOCKS[b] for b in bits)
    head = 0
    for t, bit in enumerate(word):
        if t % 24 == 5 and bit == "1":
            head += 1
        if t % 24 == 23:
            assert head == sum(bits[: (t + 1) // 24])


def check(g, d, bits):
    size = g * (g + 1)
    row = bits[:g]
    edges = bits[g:]
    steps = list(row) + [2] * g
    expected = [row]
    for z in range(d):
        out = []
        for x in range(g):
            base = z * size + x * (g + 1)
            mode = edges[base]
            selected = edges[base + 1 : base + g + 1]
            operation = all if mode else any
            out.append(int(operation(v for v, b in zip(row, selected) if b)))
            steps += [3 + mode] + [5 + b for b in selected] + [2] * g + [7]
        steps += [8] * g + [9]
        row = tuple(out)
        expected.append(row)
    layer = g * (2 * g + 2) + g + 1
    assert len(steps) == 2 * g + d * layer
    word = "".join(BLOCKS[int(v)] for opcode in steps for v in f"{opcode:04b}")
    src, dst = [None] * g, [None] * g
    a = b = acc = mode = 0
    for r in range(len(steps) + 1):
        if r >= 2 * g and (r - 2 * g) % layer == 0:
            assert a == b == 0
            assert tuple(src) == expected[(r - 2 * g) // layer]
        if r == len(steps):
            break
        opcode = int(word[96 * r + 5 : 96 * (r + 1) : 24], 2)
        if opcode < 2:
            src[a] = opcode
            a += 1
        elif opcode == 2:
            a -= 1
        elif opcode < 5:
            acc = mode = opcode - 3
        elif opcode < 7:
            if opcode == 6:
                acc = acc & src[a] if mode else acc | src[a]
            a += 1
        elif opcode == 7:
            dst[b] = acc
            b += 1
        elif opcode == 8:
            b -= 1
        else:
            assert opcode == 9
            src, dst, a, b = dst, src, b, a
        assert 0 <= a <= g and 0 <= b <= g


if __name__ == "__main__":
    counts = circuits = 0
    for x in range(9):
        for bits in product(range(2), repeat=x):
            counter(bits)
            counts += 1
    for g in range(3):
        for d in range(3):
            for bits in product(range(2), repeat=g + d * g * (g + 1)):
                check(g, d, bits)
                circuits += 1
    print(f"Z28 checked {counts} counter inputs and {circuits} monotone circuits")
