"""Independent v1 interpreter derived from the TeX specification, p.3."""
from itertools import product

def verify(formula, answer):
    if set(formula+answer)-set("01") or len(formula)%3:
        return False
    words = [int(formula[i:i+3], 2) for i in range(0,len(formula),3)]
    maximum = 0
    pos = 0
    while pos < len(words):
        if words[pos] != 0:
            return False
        pos += 1
        true = False
        while pos<len(words) and words[pos] in (2,3):
            value = "1" if words[pos]==2 else "0"
            pos += 1
            start = pos
            while pos < len(words) and words[pos]==4:
                pos += 1
            index = pos-start
            if not 1<=index<=len(answer) or pos==len(words) or words[pos]!=5:
                return False
            pos += 1
            maximum = max(maximum,index)
            true |= answer[index-1]==value
        if not true or pos==len(words) or words[pos]!=1:
            return False
        pos += 1
    return maximum==len(answer)

def unpack(pair):
    n = pair.find("0")
    if n<0 or len(pair)<2*n+1 or pair[:n]!="1"*n:
        return None
    return pair[n+1:2*n+1],pair[2*n+1:]

def encode(q, fn):
    def bits(x, width=2):
        return format(x, f"0{width}b")
    def row(*scan):
        dest,*fields = fn(*scan)
        return bits(dest,(q+1).bit_length())+"".join(map(bits,fields))
    return "1"*q+"0"+"".join(row(*key) for key in product(range(q),"^01$","_01","_01"))

def decode(code):
    q = code.find("0")
    if q < 1 or set(code)-set("01"):
        return
    width = (q+1).bit_length()+12
    if len(code)!=q+1+q*36*width:
        return
    table = {}
    for j,key in enumerate(product(range(q),"^01$","_01","_01")):
        pos = q+1+j*width
        row = int(code[pos:pos+width],2)
        dest = row>>12
        fields = [(row>>shift)&3 for shift in (10,8,6,4,2,0)]
        if dest>q+1 or 3 in fields:
            return
        table[key] = (dest,*fields)
    return q, table

def run(code,f,log=None):
    source = "^"+f+"$"
    compiled = decode(code)
    if compiled is None:
        return "invalid","",0
    q, table = compiled
    a,b = {},{}
    state=i=x=y=0
    output=[]
    for t in range(1,(len(f)+2)**2+1):
        key = state,source[i],a.get(x,"_"),b.get(y,"_")
        act = table[key]
        if log is not None:
            log.append((t,(i,x,y),key,act))
        state,l,r,h,u,v,z = act
        a[x],b[y] = "_01"[l],"_01"[r]
        i = max(0,min(len(f)+1,i+h-1))
        x,y = max(0,x+u-1),max(0,y+v-1)
        if z:
            output.append("01"[z-1])
        if state>=q:
            return ("accept" if state==q else "reject"),"".join(output),t
    return "timeout","".join(output),t

def success(code,f):
    kind,a,_ = run(code,f)
    return kind=="accept" and verify(f,a)

def failure(code,pair):
    p = unpack(pair)
    return p is not None and verify(*p) and not success(code,p[0])

unit="000010100101001"
negative="000011100101001"

if __name__=="__main__":
    for bit in (0,1):
        code=encode(1,lambda *args:(1,0,0,1,1,1,1+bit))
        assert len(code)==506
        assert success(code,unit)==bool(bit) and success(code,negative)!=bool(bit)
        assert not success(code,"")
        assert failure(code,"1"*15+"0"+unit+"1")!=bool(bit)
    for size in (4,5):
        chain=encode(size,lambda s,*scan:(s+1,0,0,1,1,1,0))
        assert success(chain,"")== (size==4)
    assert failure("","0") and not failure("","10")
    print("independent controls passed")
