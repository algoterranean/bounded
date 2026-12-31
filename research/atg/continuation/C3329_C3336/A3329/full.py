"""Combine A3329 blank candidate enumeration with ROOT3335 bounded
exhaustive fallback at the beginning of each physical stage.
"""
from loader import *
sys.path.insert(0,str(R/'C3329_C3336/ROOT3335'))
import fallback as B
def full_symbol(st,a,w):
    k=st[0];W=list(w);M=[1]*5;im=1
    def ret(d):return d,tuple(W)+(im,)+tuple(M)
    if k=='init0':
        W[4]=2;M[4]=2;return ret(('init1',))
    if k=='init2':
        W[4]=2;return ret(('fb',B.START))
    if k=='clear1back' and st[1]=='grow' and w[1]==2:
        W[1]=0;W[3]=0;return ret(('f_before',))
    if k=='f_before':
        if w[4]==2:return ret(('fb',B.START))
        M[4]=2;return ret(st)
    if k=='fb':
        d,acts=B.symbolic(st[1],a,w)
        if d==YES:return YES,acts
        if d==NO:return ('fb_status',),acts
        return ('fb',d),acts
    if k=='fb_status':
        if w[0]==1:return ret(NO) # actual exhaustive completion only
        # On continue, candidate head at right sentinel, stage head at left.
        W[2]=0;M[2]=0;M[4]=2;return ret(('fb_clear2',))
    if k=='fb_clear2':
        if w[2]==2:W[2]=0;return ret(('fb_find3',))
        W[2]=0;M[2]=0;return ret(st)
    if k=='fb_find3':
        if w[3]==2:M[3]=2;return ret(('fb_clear3',))
        M[3]=0;return ret(st)
    if k=='fb_clear3':
        if w[3]==2:W[3]=0;M[3]=0;return ret(('fb_back3',))
        W[3]=0;M[3]=2;return ret(st)
    if k=='fb_back3':
        if w[3]==2:return ret(('fb_restore',)) # sentinel becomes code start
        M[3]=0;return ret(st)
    if k=='fb_restore':
        if w[4]==2:M[4]=0;return ret(('fb_backmeta',))
        W[4]=1;M[4]=2;return ret(st)
    if k=='fb_backmeta':
        if w[4]==2:M[4]=2;return ret(('fb_inputback',))
        M[4]=0;return ret(st)
    if k=='fb_inputback':
        if a==0:return ret(('prep0',))
        im=0;return ret(st)
    return symbol(st,a,w)
@functools.lru_cache(None)
def full_states():
    S=[START];seen={START}
    for st in S:
        for a,w in itertools.product(range(4),itertools.product(range(3),repeat=5)):
            d,_=full_symbol(st,a,w)
            if not isinstance(d,str)and d not in seen:S.append(d);seen.add(d)
    return tuple(S)
class Full:
    def __init__(self):self.states=full_states();self.q=len(self.states);self.ids={x:i for i,x in enumerate(self.states)}
    def row(self,z,a,w):
        d,acts=full_symbol(self.states[z],a,w)
        return N.Row(self.q if d==YES else self.q+1 if d==NO else self.ids[d],acts)
