from random import Random
R=Random(1737)
total=0; switches=0; changed=0
for experiment in range(800):
    ranks=4
    tables={}
    # Synthetic actual keys are tuples (rank, integer); fixed truth is per key.
    def truth(key): return (key[1]*17+key[0]*3+experiment)%7<3
    counter=0
    def populate(start):
        global counter
        for rank in range(start,ranks+1):
            lower=tuple((key,answer) for j in range(1,rank) for key,answer in tables[j].items())
            # Lower tables alter actual higher raw keys, never depend on higher state.
            h=sum(k[1]*13+a[1]*7 for k,a in lower)+rank*101
            keys=[(rank,(h+i*i+3*i)%997) for i in range(4)]
            keys.append(keys[0])  # actual duplicate alias
            old=tables.get(rank,{})
            new={}
            for key in keys:
                if key in old and old[key][0]=='P':
                    new[key]=old[key]
                elif key not in new:
                    counter+=1
                    new[key]=('N',counter)
            tables[rank]=new
    def potential(): return tuple(sum(a[0]=='P' for a in tables[j].values()) for j in range(1,ranks+1))
    populate(1)
    while True:
        pairs=[(key,a) for tab in tables.values() for key,a in tab.items()]
        # A low raw query is selected by a higher response word, not fixed.
        for j in range(1,ranks+1):
            menu=list(tables[j]); assert menu
            i=sum(a[1] for key,a in pairs if key[0]>j)%len(menu)
            q=menu[i]; assert tables[j][q] in [a for k,a in pairs if k==q]
        conflict=[key for key,a in pairs if a[0]=='N' and truth(key)]
        if not conflict: break
        key=R.choice(conflict); rank=key[0]
        before=potential(); oldkeys={j:set(tables[j]) for j in tables}
        lower={j:dict(tables[j]) for j in range(1,rank)}
        tables[rank][key]=('P',R.randrange(1000000))
        for j in range(rank+1,ranks+1): tables.pop(j)
        populate(rank)
        assert set(tables[rank])==oldkeys[rank]
        assert all(tables[j]==lower[j] for j in lower)
        assert potential()>before
        changed+=sum(set(tables[j])!=oldkeys[j] for j in range(rank+1,ranks+1))
        switches+=1
    assert all(a[0]=='P' or not truth(key) for tab in tables.values() for key,a in tab.items())
    total+=1
assert changed>0
# Exact syntactic injection into CNF strings with inert tautological padded clauses.
for n in range(1,13):
    def raw(v):
        return ((1,),(-1,))+tuple((-(2+2*i+((v>>i)&1)),2+2*i+((v>>i)&1)) for i in range(n))
    assert len({raw(v) for v in range(1<<n)})==1<<n
print(f'PASS {total} adaptive menu runs; {switches} strict rank switches; {changed} mutated higher menus; 12 raw injection sizes')
