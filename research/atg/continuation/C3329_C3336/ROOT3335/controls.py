from fallback import *
T=Table()
print('fixed bounded exhaustive native table',T.q,len(T.dst),T.nbits,T.digest,flush=True)
forms=[(),(0,),(1,0,1),(0,0,0),(0,0,1),tuple(N.encode_formula([[]]))]
for clauses in ([[(0,0)]],[[(0,1)]],[[(1,1)]],[[(0,0)],[(0,1)]],
                [[(0,0)],[(1,1)]],[[(2,0)]], [[(0,0),(0,1)]],
                [[(2,1)],[(0,0)]], [[(0,1)],[(1,0)],[(2,1)]]):
    forms.append(tuple(N.encode_formula(clauses)))
counts={};checks=0;maxt=0
for F in forms:
    caps=[0,1,2,3,4,5,6,7,8,10,15]
    if len(F)<=6:caps.extend([(1<<(len(F)+1))-2,(1<<(len(F)+1))-1,(1<<(len(F)+1))+1])
    for s in sorted(set(caps)):
        got,a,t=stage(F,s,T);want,b=spec(F,s)
        assert (got,a)==(want,b),(F,s,got,a,want,b)
        if got=='YES':assert N.raw_verify(F,a)
        if got=='EXHAUSTED':assert len(F)<=6 and not any(N.raw_verify(F,a) for a in candidates(len(F),(1<<(len(F)+1))-1))
        maxt=max(maxt,t);checks+=1;counts[got]=counts.get(got,0)+1
print('actual bounded exhaustive controls',checks,counts,'max physical elapsed',maxt,flush=True)
# Entire alphabet prefix up to five raw body bits: no valid nonempty
# formula below six bits, so malformed global negative is exact.
shortchecks=0;shortfalse=0;shortyes=0
for n in range(6):
    for F in product((0,1),repeat=n):
        s=(1<<(n+1))-1
        v,a,t=stage(F,s,T);want,b=spec(F,s)
        assert (v,a)==(want,b),(F,s,v,a,want,b)
        if v=='EXHAUSTED':shortfalse+=1
        if v=='YES':shortyes+=1
        shortchecks+=1
print('all short raw bodies through five bits',shortchecks,
      'exhausted negatives',shortfalse,'validated positives',shortyes,flush=True)
