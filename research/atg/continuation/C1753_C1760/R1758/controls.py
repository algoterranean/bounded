from itertools import product

def words(n):
    return map(''.join, product('01', repeat=n))

def enc(x):
    return '1'*len(x) + '0' + x

def dec(y):
    i=y.find('0')
    return y[i+1:] if i>=0 and 2*i+1==len(y) else None

# Toy oracle language that queries x, reverse(x), and a shorter prefix.
# Every dependency length <= len(x). The truth function is arbitrary but fixed.
def U(o,x):
    return (o[x] or o[x[::-1]]) ^ o[x[:len(x)//2]]

# Freeze a prior prefix, then code answers at increasing lengths; verify all
# saved answers by final actual oracle, not just intermediate symbolic values.
o={x: (sum(map(int,x))%2==0) for n in range(2) for x in words(n)}
old=o.copy(); m,M=2,4
for l in range(2,2*M+2):
    for y in words(l):
        x=dec(y)
        o[y]=U(o,x) if x is not None and m<=len(x)<=M else False
assert all(o[x]==v for x,v in old.items())
checks=0
for n in range(m,M+1):
    for x in words(n):
        assert dec(enc(x))==x and len(enc(x))>len(x)
        assert o[enc(x)]==U(o,x)
        checks+=1
# Exact finite endpoint/power inequalities for synchronized advice.
for t in range(2,8):
    r=t
    for m in range(2,5):
        lo,hi=m,m**t
        # Endpoints suffice by monotonicity of each n^d.
        for d in range(1,r+1):
            assert m<=lo**d<=hi**d<=m**(t*r)
            checks+=1
print('passed',checks,'oracle coding and window-power checks')
