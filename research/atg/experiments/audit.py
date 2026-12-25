"""Small exact controls for PI-1, PI-2 and PI-5. No asymptotic inference."""
import itertools as it
import json
from math import isqrt

def pack(word):
    prev=0
    bits=""
    for index,tag in enumerate(word+"T",1):
        if tag=="0": continue
        raw=bin(index-prev)[2:]
        bits+="0"*(len(raw)-1)+raw+str(int(tag=="1"))
        prev=index
    return bits

def unpack(bits):
    pos=0
    word=""
    while True:
        j=bits.index("1",pos)
        r=2*j-pos+1
        word+="0"*(int(bits[j:r],2)-1)
        if bits[r]=="0":
            return word
        word+="1"
        pos=r+1

def streams():
    count=largest=0
    for n in range(16):
        for v in it.product("01",repeat=n):
            word=''.join(v)
            weight=sum(i for i,a in enumerate(word,1) if a=="1")
            # shortest one-positive-occurrence-per-one encoding with max
            # variable present (a negative last literal if it is a zero).
            if n and word[-1]=="0": weight+=n
            code=pack(word)
            assert unpack(code)==word
            assert len(code)**2<=100*(weight+1)
            count+=1
            largest=max(largest,len(code))
    return dict(round_trips=count,largest_code=largest)

def triples():
    # test all support systems through 4 sites that omit singletons
    masks=[i for i in range(16) if i.bit_count()>=2]
    parts=[(a,b,15^a^b) for a in range(1,16) for b in range(a+1,16)
           if not(a&b) and (15^a^b)>b]
    assert len(parts)==6
    seen=set()
    grouped={}
    for values in it.product(range(2),repeat=len(masks)):
        edges=[i for i,x in zip(masks,values) if x]
        cut=tuple(sum(bool(i&s and i&(15^s)) for i in edges) for s in range(16))
        hits=tuple(sum(bool(i&a and i&b and i&c) for i in edges) for a,b,c in parts)
        for (a,b,c),g in zip(parts,hits):
            p=sum(bool(i&a and i&b and not i&c) for i in edges)
            assert cut[a]+cut[b]-cut[c]==2*p+g
        pair=(cut,hits)
        assert pair not in seen
        seen.add(pair)
        grouped.setdefault(cut,[]).append(hits)
    comparisons=0
    for group in grouped.values():
        for a,b in it.permutations(group,2):
            assert any(x!=y for x,y in zip(a,b))
            comparisons+=1
    return dict(systems=len(seen),cut_classes=len(grouped),ordered_collisions=comparisons)

def symbols(w,a):
    seq=tuple(w[i:i+a] for i in range(0,len(w),a))
    return seq+(("",) if len(w)%a==0 else ())

def dispatch():
    count=0
    for width in [1,2,3,4,5]:
        words=[format(i,'b')[1:] for i in range(1,1024)]
        seq=[symbols(x,width) for x in words]
        def build(indices,pos):
            if len(indices)==1:
                return indices[0]
            j=pos
            while len({seq[i][j] for i in indices})==1: j+=1
            children={}
            for i in indices: children.setdefault(seq[i][j],[]).append(i)
            return j-pos,{k:build(ids,j+1) for k,ids in children.items()}
        for ids in [list(range(len(words))),list(range(12,990,29)),[0,2,4,7,15,31,63,255,511]]:
            tree=build(ids,0)
            for i in ids:
                node=tree
                j=0
                while type(node)==tuple:
                    skip,children=node
                    j+=skip
                    node=children[seq[i][j]]
                    j+=1
                assert node==i and j<=len(words[i])//width+1
                count+=1
    return dict(lookups=count,widths=5)

if __name__=='__main__':
    assert __debug__
    print(json.dumps(dict(answers=streams(),geometry=triples(),dispatch=dispatch()),indent=2))
