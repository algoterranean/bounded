"""Track A finite diagnostics. Use python3 -B batches.py. No external packages."""
from pathlib import Path
from itertools import product, combinations
from collections import Counter
from math import comb
import json
import sys

if not __debug__:
    raise RuntimeError("Assertions required")
sys.path.insert(0, str(Path(__file__).resolve().parents[2] / 'baseline' / 'Track_A'))
from checks import cnf, parse, V, W, table, pair, run, read_table


def m(q):
    return q + 1 + 36 * q * ((q + 1).bit_length() + 12)


def record(f, a):
    return '1' * len(a) + '0' + pair(f, a)


def scanner(hist):
    """An actual v1 archive-only table with no universal interpreter."""
    nodes = {'': 1}
    for f, a in hist:
        for i in range(1, len(f) + 1):
            nodes.setdefault(f[:i], 1 + len(nodes))
    strings = {i: w for w, i in nodes.items()}
    ans = dict(hist)
    tails = [a[i:] for a in ans.values() for i in range(1, len(a))]
    tail = {a: len(nodes) + 1 + i for i, a in enumerate(sorted(set(tails)))}
    outputs = {i: a for a, i in tail.items()}
    q = 1 + len(nodes) + len(tail)

    def transition(s, x, a, b):
        if s == 0:
            return 1, a, b, 2, 1, 1, 0
        if s in strings:
            w = strings[s]
            if x in (1, 2):
                return nodes.get(w + str(x - 1), q+1), a, b, 2, 1, 1, 0
            y = ans.get(w) if x == 3 else None
        else:
            y = outputs[s]
        if not y:
            return q + int(y is None), a, b, 1, 1, 1, 0
        return tail.get(y[1:], q), a, b, 1, 1, 1, int(y[0])+1

    code = table(q, transition)
    assert len(code) == m(q) and read_table(code)[0] == q
    return code, q


def answers(f):
    return [''.join(bits) for bits in product('01', repeat=parse(f)[1])
            if V(f, ''.join(bits))]


def feature(f):
    clauses, k = parse(f)
    count = Counter(i for clause in clauses for i in clause)
    return (tuple(tuple(abs(i) for i in c) for c in clauses),
            tuple((count[i], count[-i]) for i in range(1, k+1)))


def normalize(a, k):
    return a[:k].ljust(k, '0')


def distance(a, b):
    return sum(x != y for x, y in zip(a, b, strict=True))


def predict(hist):
    # One word fixed before selection. Missing positions vote zero.
    k = max((len(a) for _, a in hist), default=0)
    return ''.join(str(int(2 * sum(a[i:i+1] == '1' for _, a in hist) > len(hist)))
                   for i in range(k))


def diagnostic():
    h = 35
    u = 1 << (h // 7)
    menu = [cnf([c]) for c in ([1, 1], [1, -1], [4], [-1, 1], [-1, -1], [1, 1, 1])]
    hist, rows = [], []
    for j in range(u*u):
        e, q = scanner(hist)
        pre = predict(hist)
        attempts = []
        for f in menu:
            valid = answers(f)
            for a in valid:
                ok, out, steps = run(e, f)
                win = W(e, pair(f, a))
                assert win == (not (ok and V(f, out))) == (f not in dict(hist))
                attempts.append([f, a, steps, ok, out, win])
                if win:
                    break
            if win:
                break
        else:
            raise AssertionError("menu exhausted")
        n, k = len(f), len(a)
        old = [(g, b) for g, b in reversed(hist) if len(g) == n]
        sig = feature(f)
        read = 0
        chosen = None
        for d, (g, b) in enumerate(old, 1):
            read += len(record(g, b))
            if sig == feature(g):
                chosen = d
                break
        visits = chosen or len(old)
        post = old[chosen-1][1] if chosen else ''
        def score(p):
            w = normalize(p, k)
            return dict(word=w, chosen_distance=distance(w, a),
                        minimum=min(distance(w, b) for b in valid))
        archive = sum(len(record(*r)) for r in hist)
        rows.append(dict(h=h, u=u, step=j+1, m=len(e), q=q, family_m=m(2 << (4*h)),
            n=n, witness=a, witness_bits=k, archive_before_bits=archive,
            preprocess_table_rows=36*q, preprocess_majority_votes=len(hist)*len(pre),
            selection_attempts=attempts, selection_assignment_checks=sum(
                1 << parse(g)[1] for g in menu[:menu.index(f)+1]),
            selection_transitions_one_run_per_attempt=sum(x[2] for x in attempts),
            selection_code_bits_one_decode_per_attempt=len(e)*len(attempts),
            before=score(pre), after=score(post), reverse_rank=chosen,
            feature_bits_scanned=n+visits*n, lookup_read_bits=read,
            lookup_address_bits=2*h*(visits+int(chosen is None)),
            score_comparisons_bits=2*k*(1+len(valid)), stopped=n >= u))
        if n >= u:
            break
        hist.append((f, a))
        assert archive + len(record(f, a)) <= 1 << (h//2)
    assert rows[-1]['stopped'] and any(r['reverse_rank'] == 2 for r in rows)
    return rows


def short_mock():
    # Exact u² calls. Indexed data structure stands in for the archive only.
    h = 56
    u = 1 << (h//7)
    archive, seen, samples = bytearray(), set(), []
    cost = Counter()
    for j in range(u*u):
        f = cnf([[1, -1] + [1 if j >> i & 1 else -1 for i in range(16)]])
        a = str(j % 2)
        assert len(f) < u and f not in seen and V(f, a) and V(f, str(1-j%2))
        r = record(f, a)
        cost.update(dict(selection_signs=18, verify_bits=2*(len(f)+len(a)),
                         archive_write_bits=len(r), membership_tests=1))
        if j in (0, 1, u-1, u, u*u-1):
            samples.append(dict(call=j+1, n=len(f), witness=a, witness_bits=len(a),
                archive_before_bits=len(archive), latest_rank=1 if j else None, f=f))
        seen.add(f)
        archive.extend(r.encode())
    assert len(seen) == u*u and len(archive) <= 1 << (h//2)
    return dict(h=h, u=u, family_m=m(2 << (4*h)), calls=len(seen), samples=samples,
                archive_bits=len(archive), total_counts=cost)


def triple(bit, idx):
    patterns = list(range(1, 8)) + [1, 2, 4]
    return [[(3*idx+i+1) * (-1 if bit ^ (mask >> i & 1) else 1)
             for i in range(3)] for mask in patterns]


def balanced():
    # Verify unique witnesses, histogram collision and a tiny online game.
    words = {}
    for key in product((0, 1), repeat=3):
        f = cnf([c for i, bit in enumerate(key) for c in triple(bit, i)])
        a = ''.join(str(b)*3 for b in key)
        assert answers(f) == [a] and len(f) == 135*9+285*3
        words[f] = a
    assert len(set(map(feature, words))) == 1
    history, logs = [], []
    for _ in range(6):
        pre = predict(history)
        old = history[-1][1] if history else ''
        for f, a in words.items():
            if f in dict(history):
                continue
            ds = [distance(normalize(w, len(a)), a) for w in (pre, old)]
            if min(ds) >= 2:
                break
        else:
            raise AssertionError("no choice")
        logs.append(dict(assignment=a, majority_distance=ds[0], feature_distance=ds[1],
                         prior_scans=int(bool(history)), n=len(f)))
        history.append((f, a))
    # Check all radius-2 balls in the nine-bit toy instance.
    ball = max(sum(distance(''.join(p), w) <= 2 for w in words.values())
               for p in product('01', repeat=9))
    assert ball <= sum(comb(3, i) for i in range(2))
    h, c = 280, 2
    u = 1 << (h//7)
    M = (c+8)*h
    n = 135*M*M+285*M
    assert n < u and u*u*(2*n+6*M+2) <= 1 << (h//2)
    volume = sum(comb(M, i) for i in range(h//2+1))
    assert (u**c * 2**h + u*u)*volume < 2**M
    return dict(histograms=1, checked_keys=len(words), trials=logs, max_ball=ball,
                arithmetic_only=dict(h=h, c=c, M=M, u=u, n=n))


def covering():
    # Radius three on five triples. See generation.md for reduction to radius one.
    masks = [sum(1 << j for j in range(32) if (i ^ j).bit_count() <= 1)
             for i in range(32)]
    def covers(ids):
        union = masks[0]
        for i in ids:
            union |= masks[i]
        return union.bit_count() == 32
    assert not any(covers(ids) for ids in combinations(range(1, 32), 5))
    seven = [0, 1, 2, 15, 23, 27, 28]
    assert covers(seven[1:])
    return dict(six_sets_tested=comb(31, 5), seven=seven)


if __name__ == '__main__':
    print(json.dumps(dict(real_archive_only=diagnostic(), short_mock=short_mock(),
                          balanced=balanced(), covering=covering()), indent=2))
