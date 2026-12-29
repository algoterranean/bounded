from stages import *
# Reuse exact structured observer helpers from Z2339 without executing its controls.
p=cont/'C2337_C2344/Z2339/check.py'
body=p.read_text()
# Import ROOT2335 grammar definitions in this current file's path.
p2=cont/'C2329_C2336/ROOT2335/control.py'
exec(p2.read_text().split('# Actual native constant public projection')[0])
exec(body[body.index('def projected_row'):body.index('def source(target)')])

# Finite actual program-label calibration: compare fixed raw key bits;
# real private branches emit only tested V/negative decisions on fixtures.
# Deliberately write and move work tapes even on MISS to test cleanup.
def match_source(patterns):
    mx=max(map(len,patterns));names=tuple((j,mask) for j in range(mx+1) for mask in range(1<<len(patterns)))
    initial=(0,(1<<len(patterns))-1)
    names=(initial,)+tuple(s for s in names if s!=initial)
    pats=list(patterns.items())
    def step(st,a,w):
        j,mask=st
        if j==0:
            # Genuine simulation must start with clean spare + scratch.
            if w!=(0,0):return MISS,w,1,(1,1)
            return (1,mask),(2,1),2,(2,2)
        bit=a-1
        mask2=0
        for b,(pat,d) in enumerate(pats):
            if mask>>b&1 and j<=len(pat) and pat[j-1]==bit:
                if j==len(pat):return d,(1,2),1,(2,2)
                mask2|=1<<b
        if not mask2:return MISS,(2,2),1,(2,2)
        return (j+1,mask2),(1,1),2,(2,2)
    return names,step
# First stage verifies one width-one forced unit pattern; second stage
# verifies another or one forced small contradiction pattern. Controls use
# literal known exact keys, no assertion matcher sound on arbitrary longer F.
f1=tuple(N.encode_formula([[(0,1)]]));f0=tuple(N.encode_formula([[(0,0)]]));fn=tuple(N.encode_formula([[]]))
# Need B>=raw+1 to check final bit; k1=1 would time out if consumes entire raw.
# Stage1/2 compare a decisive prefix for the actual supplied calibration keys;
# raw Val independently verified. m=15 unit positive controls, m=6 NO.
s1=match_source({f1[:6]:Y})
s2=match_source({f0[:6]:Y,fn[:5]:NO})
ks=(1,1)
E,ep,u,ids=compile_stages(ks,(s1,s2));q=ep[0];d=len(Q.unmark(u))
ops=bits=qc=0
for raw,expected,stop,w,full in ((f1,True,0,(1,),True),(f0,True,1,(0,),False),(fn,False,1,None,True)):
    F=Q.mark(raw);m=len(raw);z,pre,yes,idx,T=native(E,ep,u,ids,F,ks,full,w)
    assert yes==expected and idx==stop
    if full:
        assert Q.qcheck(E,u,F,bytearray(),z,ep)
        if yes:assert Q.val(F,Q.mark(w))
        g=both(q,m,d,T,pre,yes,w or ())
        proj=project_actual(E,u,F,z);assert expand(g)==proj
        for p in (4,8,9):
            x,c=evalgram(g,p);assert x==prodword(proj,p);ops+=c;bits+=len(z)
        qc+=1
        print('actual stage-clock genuine Q',idx,yes,T,len(z),flush=True)
    else:print('actual stage-clock terminal',idx,yes,T,flush=True)
print('actual stage projection evaluations',qc*3,'grammar multiplies',ops,'direct bits',bits,flush=True)
