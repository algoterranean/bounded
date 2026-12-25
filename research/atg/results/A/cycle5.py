"""Finite first-touch accounting control for model O. Python 3.10+, no dependencies."""
from itertools import product
from collections import Counter
import json

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

B = 2
TAGS = range(1 << B)
# One named variable forced to one. Gap codes 11 and 10 with a length header.
STREAM = "11101001110"
UNIT = "000010100101001"


def record(f, tag, index):
    i = format(index, 'b')
    assert 1 <= index <= 100 * (len(f) + 2)**2 and tag in TAGS
    return ("11" + "1"*B + "0" + format(tag, f'0{B}b') +
            "1"*len(f) + "0" + f + "1"*len(i) + "0" + i)


def test(key, positive):
    # The value of each tuple literal is its sign bit because x1 is true.
    args = "".join(("010" if bit == "1" else "011") + "100101" for bit in key)
    return "000110" + ("010" if positive else "011") + args + "111001"


def run(signs, tag, reverse, extra):
    text, dependencies, owner = {}, {}, {}

    def define(f, *tests):
        dependencies[f] = tests
        text[f] = UNIT + "".join(test(k, v) for k, v in tests)
        assert sum(len(k) for k, _ in tests)*9 <= len(text[f])
        assert len(set(text.values())) == len(text)

    def address(f, t, i):
        k = record(text[f], t, i)
        assert owner.setdefault(k, (f, t, i)) == (f, t, i)
        return k

    define("leaf")
    a = address("leaf", 0, 4)
    b = address("leaf", 1, 1)
    define("left", (a, signs[0]), (b, signs[1]), (a, signs[0]))
    define("right", (a, signs[2]), (b, signs[3]), ("10", True))
    c = address("left", 0, 1)
    d = address("right", 1, 4)
    define("top", (c, True), (d, False))
    define("spare", ("00", False))
    define("seed", (address("spare", 0, 1), False), ("", True))
    root = address("top", tag, 1)
    reads = [root, root, address("leaf", 2, 4)]
    if extra:
        reads.extend([c, d])
    if reverse:
        reads.reverse()

    # A resolved record denotes a complete stream, overriding it at pinned cells.
    pins, done, spoiled, touched, log = {}, {}, {}, {}, []
    changed = Counter()
    n = {f: len(t) for f, t in text.items()}

    def bulk(k):
        f, t, i = owner[k]
        return int(done[f] and i <= len(STREAM) and STREAM[i-1] == "1")

    def value(k):
        if k in pins:
            return pins[k]
        if k in owner and owner[k][0] in done:
            return bulk(k)
        return None

    def batch(native=(), seed=None):
        pending = set() if seed is None else {seed}
        trial = len(log)
        mass = cost = 0
        timeline = []
        budget = sum(map(len, native))
        start = 2*n[seed] if seed else budget
        previous = {k: value(k) for k in set(owner) | set(pins) if value(k) is not None}

        def fix(k, v):
            if value(k) is not None:
                assert value(k) == v
                return
            pins[k] = v
            if k in owner:
                f, t, _ = owner[k]
                assert f not in done and touched.setdefault(f, trial) == trial
                spoiled.setdefault(f, set()).add(t)
                pending.add(f)

        for k in native:
            fix(k, value(k) or 0)
        while pending:
            f = min(pending, key=lambda x: (-n[x], x))
            pending.remove(f)
            mass += n[f]
            row = dependencies[f]
            # Each conjunction has just the forced word 1. Check simultaneous
            # consistency before changing any pin, including repeated addresses.
            proposed = dict(row)
            ok = all(proposed[k] == v and value(k) in (None, v) for k, v in row)
            if ok:
                for k, v in row:
                    fix(k, v)
                    cost += len(k)
            done[f] = ok
            # Replacing preassigned bits by canonical data would break this pin.
            for k, v in pins.items():
                if k in owner and owner[k][0] == f and v != bulk(k):
                    changed[str(int(v))] += 1
            assert 9*cost <= mass
            assert 2*(mass + sum(n[x] for x in pending)) <= start + cost
            timeline.append([f, ok, mass, cost, sum(n[x] for x in pending)])
        assert 17*cost <= start and 17*mass <= 9*start
        assert all(value(k) == v for k, v in previous.items())
        assert all(f in done for f in touched)
        for f in done:
            if done[f]:
                assert all(value(k) == v for k, v in dependencies[f])
            else:
                assert any(value(k) not in (None, v) for k, v in dependencies[f])
        bad = sum((2*(B+n[f])+7)*len(spoiled[f]) for f in touched if touched[f] == trial)
        assert bad <= budget + cost
        log.append(dict(native_bits=budget, seed=seed, mass=mass,
                        tuple_bits=cost, spoiled_charge_floor=bad, steps=timeline))

    batch(reads)
    # Read the same completed records again under other tags. No new work.
    batch([address(f, t, i) for f in sorted(done) for t in TAGS for i in (1, 4)])
    assert not log[1]["steps"]
    batch(seed="seed")
    assert done.keys() == text.keys() and done["seed"] and pins[""]
    for f in done:
        for t in TAGS:
            if t not in spoiled.get(f, set()):
                assert all(value(k) == bulk(k) for k in
                           (address(f, t, i) for i in range(1, len(STREAM)+2)))
    return dict(sizes=n, batches=log, spoiled={f: sorted(v) for f, v in spoiled.items()},
                overwrite_would_break=dict(changed), resolved=done)


if __name__ == "__main__":
    counts = Counter()
    examples = {}
    for args in product(product((False, True), repeat=4), TAGS, (False, True), (False, True)):
        out = run(*args)
        counts["batches"] += len(out["batches"])
        counts["cases"] += 1
        counts["conflicting_parents"] += not out["resolved"]["right"]
        for bit in ("0", "1"):
            counts["lost_pin_" + bit] += out["overwrite_would_break"].get(bit, 0)
        if args == ((True, False, False, True), 0, False, False):
            examples["conflict"] = out
        if args == ((True, False, True, False), 3, True, True):
            examples["duplicate_and_blocked"] = out
    assert counts["conflicting_parents"] and counts["lost_pin_0"] and counts["lost_pin_1"]
    print(json.dumps(dict(counts=counts, examples=examples), indent=2, sort_keys=True))
