"""Read-only exact certificate checker. No dependency on the solver.
It integrates each hat by tensor-product cell expansion instead of using the
solver's global truncated representation. Tests edges by filling the columns
of a zero-sum matrix with prescribed row multisets.
"""
from fractions import Fraction as F
from itertools import combinations_with_replacement
from math import factorial, comb, prod
from functools import cache
from collections import Counter
import json
import sys

if not __debug__:
    raise SystemExit("run without -O")


@cache
def cell_integral(n, k, q):
    """Integral of k distinct coordinates over [0,1]^n cut by sum <= q."""
    if q <= 0:
        return F(0)
    if q >= n:
        return F(1, 2**k)
    # Inclusion-exclusion: move a of the k named and b unnamed variables by 1.
    z = F(0)
    for a in range(k+1):
        for b in range(n-k+1):
            t = q-a-b
            if t<=0:
                continue
            for j in range(a+1):
                h = n+k-a+j
                z += F((-1)**(a+b)*comb(k,a)*comb(n-k,b)*comb(a,j)*t**h,factorial(h))
    return z


def exact_weights(d,U,L):
    def orbit_weight(o):
        # Positive orthant cells. In each direction use t on [r-1,r]
        # or 1-t on [r,r+1]. The sum of integer lower endpoints equals
        # sum(o) minus the number k of first choices.
        z = o.count(0)
        top = o.count(U)
        free = d-z-top
        ans = F(0)
        for k in range(top,top+free+1):
            q = L-sum(o)+k
            if q<=0:
                continue
            c = comb(free,k-top)
            ans += c*sum((-1)**j*comb(d-k,j)*cell_integral(d,k+j,q)
                         for j in range(d-k+1))
        return ans*(2**d)*(factorial(d)//prod(factorial(m) for m in Counter(o).values()))
    W = {o:orbit_weight(o) for o in combinations_with_replacement(range(U+1),d)}
    assert all(t>=0 for t in W.values())
    assert sum(W.values()) == (2**d)*U**d * cell_integral(d,0,F(L,U))
    return {o:w for o,w in W.items() if w}


def can_fill(a,b,c):
    @cache
    def dfs(i,u,v):
        if not u:
            return not v and i==len(a)
        for y in set(u):
            for z in (a[i]+y,abs(a[i]-y)):
                if z in v:
                    ur=list(u)
                    vr=list(v)
                    ur.remove(y)
                    vr.remove(z)
                    if dfs(i+1,tuple(ur),tuple(vr)):
                        return True
        return False
    return dfs(0,b,c)


def check(doc):
    d,U,L = (doc[k] for k in ('d','U','L'))
    assert all(type(v) is int and v>0 for v in (d,U,L))
    W = exact_weights(d,U,L)
    S = list(W)
    assert doc['orbits']==[list(o) for o in S]
    assert all(type(x) is int and x>0 for x in doc['weights'])
    assert len(doc['weights'])==len(S)
    m = sum(doc['weights'])
    volume = sum(W.values())
    assert all(a*volume==b*m for a,b in zip(doc['weights'],W.values()))
    assert ('flow' in doc) != ('separator' in doc)
    if 'flow' in doc:
        cnt=[0]*len(S)
        for row in doc['flow']:
            i,j,k,v=row
            assert all(type(x) is int for x in row)
            assert 0<=i<=j<=k<len(S) and v>0
            assert can_fill(S[i],S[j],S[k])
            for a in i,j,k:
                cnt[a]+=v
        assert all(a*volume==b*sum(cnt) for a,b in zip(cnt,W.values()))
        return 'grid',len(doc['flow'])
    h = doc['separator']
    assert len(h)==len(S) and all(type(x) is int for x in h)
    assert sum(a*b for a,b in zip(h,W.values()))<0
    for i,j,k in combinations_with_replacement(range(len(S)),3):
        if h[i]+h[j]+h[k]<0:
            assert not can_fill(S[i],S[j],S[k])
    return 'obstruction',0


def main():
    docs=set()
    num=0
    for file in sys.argv[1:]:
        with open(file,encoding='utf8') as f:
            for line in f:
                d=json.loads(line)
                key=d['d'],d['U'],d['L']
                assert key not in docs
                docs.add(key)
                kind,n=check(d)
                num+=n
                print(key,kind,n)
    assert docs
    print("cases",len(docs),"flow rows",num)

if __name__=='__main__':
    main()
