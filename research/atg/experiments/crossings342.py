"""Finite controls for R342's timestamped crossing certificate.
Toy deterministic native rows with clipped physical walls, finite work/control,
halt-after-move, and saturated output. Independent global and local replayers.
Not an implementation of the full CNF parser/monitor or an EF proof writer.
"""
import itertools
import random
from dataclasses import dataclass
from collections import defaultdict

@dataclass(frozen=True)
class Rec:
    t: int
    state: int
    work: int
    out: tuple
    halted: bool = False

INIT = Rec(0, 0, 0, ())

def row_step(rows, sym, rec, i, n):
    d, q, w, emit, halt = rows[rec.state, sym, rec.work]
    dest = max(0, min(n + 1, i + d))
    after = Rec(rec.t + 1, q, w,
                (rec.out + (emit,))[:3] if emit >= 0 else rec.out,
                halt)
    return dest, after

def direct(rows, word):
    raw = (-1,) + word + (2,)
    n, i, rec = len(word), 0, INIT
    lists = [[] for _ in range(n + 1)]
    while not rec.halted and rec.t < (n + 2)**2:
        dest, after = row_step(rows, raw[i], rec, i, n)
        if dest != i:
            lists[min(dest, i)].append((dest-i, after))
        i, rec = dest, after
    return lists, rec, i

def replay(rows, word, lists, c):
    n = len(word)
    raw = (-1,) + word + (2,)
    Q = (n+2)**2
    if len(lists) != n+1:
        return None
    for seq in lists:
        if len(seq) > c or any(
            d != (-1)**k or not 0 < r.t <= Q
            for k,(d,r) in enumerate(seq)
        ) or any(a[1].t >= b[1].t for a,b in zip(seq,seq[1:])):
            return None
    terminal = None
    for i, sym in enumerate(raw):
        left = lists[i-1] if i else ()
        right = lists[i] if i <= n else ()
        events = [(r.t, d == 1, d, r) for d,r in left] + [
            (r.t, d == -1, d,r) for d,r in right]
        events.sort(key=lambda v:v[0])
        if len(set(t for t,*_ in events)) != len(events):
            return None
        if not i:
            events.insert(0,(0,True,0,INIT))
        k = 0
        while k < len(events):
            _, incoming, _, rec = events[k]
            if not incoming:
                return None
            k += 1
            while True:
                if rec.halted or rec.t == Q:
                    if k != len(events) or terminal is not None:
                        return None
                    terminal = (rec,i)
                    break
                dest, after = row_step(rows,sym,rec,i,n)
                if dest != i:
                    if k == len(events) or events[k] != (
                         after.t,False,dest-i,after):
                        return None
                    k += 1
                    break
                if k < len(events) and after.t >= events[k][0]:
                    return None
                rec = after
    return terminal

def random_rows(rng):
    return {(q,s,w):(rng.choice((-1,0,1)),rng.randrange(3),
            rng.randrange(2),rng.choice((-1,0,1)),rng.randrange(8)==0)
            for q in range(3) for s in (-1,0,1,2) for w in range(2)}

def two_sweep_rows():
    # State 0 moves right to right wall; transition there to phase 1 by stay.
    # State 1 moves left to origin; halt there. Work records remain meaningful.
    return {(q,s,w): (
          (0,1,1-w,-1,False) if q==0 and s==2 else
          (1,0,1-w,s if s in (0,1) else -1,False) if q==0 else
          (0,1,w,-1,True) if s==-1 else (-1,1,1-w,-1,False))
          for q in range(2) for s in (-1,0,1,2) for w in range(2)}

def main():
    rng = random.Random(342)
    genuine = rejected_cap = mutations = 0
    for rows in [two_sweep_rows()] + [random_rows(rng) for _ in range(150)]:
        for n in range(5):
            for word in itertools.product(range(2),repeat=n):
                lists, rec, i = direct(rows,word)
                cap = max(map(len, lists),default=0)
                assert replay(rows,word,lists,cap) == (rec,i)
                genuine += 1
                if cap:
                    assert replay(rows,word,lists,cap-1) is None
                    rejected_cap += 1
                for j, seq in enumerate(lists):
                    if not seq:
                        continue
                    # Replace the first record's work bit. A distinct record
                    # cannot be part of the same unique deterministic run.
                    bad = [v.copy() for v in lists]
                    d,r = seq[0]
                    bad[j][0] = (d,Rec(r.t,r.state,1-r.work,r.out,r.halted))
                    assert replay(rows,word,bad,cap) is None
                    mutations += 1
    rows = two_sweep_rows()
    for n in range(8):
        word=(0,)*n
        lists,r,i=direct(rows,word)
        assert all(len(s)==2 for s in lists)
        assert replay(rows,word,lists,2)==(r,i)
        assert replay(rows,word,lists,1) is None
    print(f"crossings342: {genuine} honest reconstructions; {rejected_cap} cap rejections; {mutations} corrupted boundary rejections; 8 full two-direction sweeps")

if __name__ == '__main__':
    main()
