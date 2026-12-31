"""Actual blank-init positive-only stage enumerator, physical 5-work table.
Enumerates every expanded binary word by numeric index; does not trust malformed
program descriptions. Reuses A3326 physical interpreter/actual Val scanner.
"""
from pathlib import Path
import sys,itertools,functools
R=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(R/'C3321_C3328/A3326'))
import interp as I
N=I.N
YES,NO=I.YES,I.NO
START=('init0',)
def symbol(st,a,w):
    W=list(w);M=[1]*5;im=1
    def ret(d):return d,tuple(W)+(im,)+tuple(M)
    def move(t,d):M[t]=d
    def write(t,b):W[t]=b
    k=st[0]
    # Actual universal interpreter, modified stage reject to physical reset.
    if k=='run':
        z=st[1]
        if z==('rewstart',):M[3]=0;return ret(('run',('rewcode',)))
        d,acts=I.symbolic(z,a,w)
        if d==YES:return YES,acts
        if d==NO:
            # Timeout scratch head on clock-left sentinel, code at start.
            timeout=z==('clock',) and w[4]==2
            return ('r_clockleft',True) if timeout else ('r_findstate',),acts
        if d==('rewcode',) and z[0]=='low':
            d=('rewstart',) # actual code end may be right sentinel2
        return ('run',d),acts
    # Blank initialization: switches to stage s=1 and index prep.
    if k=='init0':
        for t in (3,4):write(t,2)
        move(4,2);return ret(('init1',))
    if k=='init1':write(4,1);move(4,2);return ret(('init2',))
    if k=='init2':write(4,2);move(4,0);return ret(('backmeta',))
    if k=='backmeta':
        if w[4]==2:move(4,2);return ret(('prep0',))
        move(4,0);return ret(st)
    # Candidate e = consumed prefix of s stage slots after consuming one.
    # Binary e accumulated little endian on tape0, unary s copy tape1.
    if k=='prep0':
        write(0,2);move(0,2);write(1,2);move(1,2);return ret(('prep1',))
    if k=='prep1':write(0,0);move(0,2);return ret(('prep2',))
    if k=='prep2':write(0,2);move(0,0);return ret(('scanmeta',False))
    if k=='scanmeta':
        chosen=st[1]
        if w[4]==2:
            write(1,2)
            # e bits head is at LSB. If no candidate remaining, grow stage.
            if not chosen:write(4,1);move(4,2);return ret(('growsep',))
            return ret(('eend',))
        write(1,1);move(1,2)
        if w[4]==0 or not chosen:
            if w[4]==1:write(4,0);chosen=True
            move(4,2);return ret(('inc',chosen))
        move(4,2);return ret(st)
    if k=='inc':
        chosen=st[1]
        if w[0]==1:write(0,0);move(0,2);return ret(st)
        if w[0]==0:write(0,1);move(0,0);return ret(('incback',chosen))
        write(0,1);move(0,2);return ret(('incend',chosen))
    if k=='incend':write(0,2);move(0,0);return ret(('incback',st[1]))
    if k=='incback':
        if w[0]==2:move(0,2);return ret(('scanmeta',st[1]))
        move(0,0);return ret(st)
    # At exhausted stage, grow s one slot, restore all stage marks.
    if k=='growsep':write(4,2);move(4,0);return ret(('growback',))
    if k=='growback':
        if w[4]==2:move(4,2);return ret(('clear0right','grow'))
        write(4,1);move(4,0);return ret(st)
    # Copy binary e minus leading marker in correct MSB order, code tape.
    if k=='eend':
        if w[0]==2:
            move(0,0);move(3,2);return ret(('eskip',))
        move(0,2);return ret(st)
    if k=='eskip':
        # MSB1 is numeric marker, not payload. e≥1.
        assert w[0] in (0,1,2) # finite impossible scans included
        move(0,0);return ret(('ecopy',))
    if k=='ecopy':
        if w[0]==2:
            write(3,2);move(3,0);return ret(('clear0right','candidate'))
        write(3,w[0]);move(3,2);move(0,0);return ret(st)
    # Clear tape0 binary scratch preserving left sentinel until return.
    if k=='clear0right':
        # In candidate mode head at left sentinel; grow mode at LSB.
        if st[1]=='candidate':move(0,2);return ret(('clear0bits',st[1]))
        return ret(('clear0bits',st[1]))
    if k=='clear0bits':
        if w[0]==2:write(0,0);move(0,0);return ret(('clear0back',st[1]))
        write(0,0);move(0,2);return ret(st)
    if k=='clear0back':
        if w[0]==2:
            write(0,0)
            if st[1]=='grow':return ret(('clear1end','grow'))
            # tape1 at end marker; tape4 at separatorC, code near right end
            return ret(('codeback',))
        write(0,0);move(0,0);return ret(st)
    if k=='codeback':
        if w[3]==2:
            move(1,0);move(4,2);return ret(('copycapback',))
        move(3,0);return ret(st)
    if k=='copycapback':
        if w[1]==2:move(1,2);return ret(('copycap',))
        move(1,0);return ret(st)
    if k=='copycap':
        if w[1]==2:
            write(4,2);move(4,2);return ret(('statezero',))
        write(4,1);move(4,2);move(1,2);return ret(st)
    if k=='statezero':
        write(4,0);move(4,0);return ret(('clear1end','candidate'))
    if k=='clear1end':write(1,0);move(1,0);return ret(('clear1back',st[1]))
    if k=='clear1back':
        if w[1]==2:
            write(1,0)
            if st[1]=='grow':return ret(('prep0',))
            write(2,2);move(2,2);return ret(('run',I.START))
        write(1,0);move(1,0);return ret(st)
    # Reset state unary and find middle sentinelC. For timeout already at
    # clock-left sentinel, move right to state separator first.
    if k=='r_clockleft':move(4,2);return ret(('r_clockright',))
    if k=='r_clockright':
        if w[4]==2:move(4,2);return ret(('r_erase_state',True))
        move(4,2);return ret(st)
    if k=='r_findstate':
        if w[4]==2:move(4,2);return ret(('r_erase_state',False))
        move(4,0);return ret(st)
    if k=='r_erase_state':
        if w[4]==0:move(4,0);return ret(('r_stateback',st[1]))
        write(4,0);move(4,2);return ret(st)
    if k=='r_stateback':
        if w[4]==2:move(4,0);return ret(('r_clockback',st[1]))
        move(4,0);return ret(st)
    if k=='r_clockback':
        if w[4]==2:
            # At separatorC. Reset source tapes with s+2 left moves,
            # s+2 right-clearing and s+2 left-clearing, stage slots count.
            for t in (0,1,2):write(t,0);move(t,0)
            move(4,0);return ret(('r_left',st[1]))
        move(4,0);return ret(st)
    if k in ('r_left','r_right','r_last'):
        timeout=st[1];dest=0 if k!='r_right' else 2
        for t in (0,1,2):write(t,0);move(t,dest)
        if w[4]!=2:move(4,dest);return ret(st)
        # one extra step at boundary, then traverse stage slots in reverse.
        if k=='r_left':move(4,2);return ret(('r_right',timeout))
        if k=='r_right':move(4,0);return ret(('r_last',timeout))
        # left sweep reached left sentinel; extra moves ensure head0.
        move(4,2);return ret(('r_codeleft',timeout))
    if k=='r_codeleft':
        if st[1]:
            # timeout leaves code sentinel at start
            move(3,2);return ret(('r_codeclear',))
        move(3,0);return ret(('r_codeback',))
    if k=='r_codeback':
        if w[3]==2:move(3,2);return ret(('r_codeclear',))
        move(3,0);return ret(st)
    if k=='r_codeclear':
        if w[3]==2:write(3,0);move(3,0);return ret(('r_codecleanback',))
        write(3,0);move(3,2);return ret(st)
    if k=='r_codecleanback':
        if w[3]==2:return ret(('r_inputback',))
        move(3,0);return ret(st)
    if k=='r_inputback':
        if a==0:return ret(('prep0',))
        im=0;return ret(st)
    raise ValueError(st)

@functools.lru_cache(None)
def states():
    S=[START];seen={START}
    for st in S:
        for a,w in itertools.product(range(4),itertools.product(range(3),repeat=5)):
            d,_=symbol(st,a,w)
            if not isinstance(d,str)and d not in seen:S.append(d);seen.add(d)
    return tuple(S)
class Loop:
    def __init__(self):self.states=states();self.q=len(self.states);self.ids={x:i for i,x in enumerate(self.states)}
    def row(self,z,a,w):
        d,acts=symbol(self.states[z],a,w)
        assert d!=NO
        return N.Row(self.q if d==YES else self.ids[d],acts)
