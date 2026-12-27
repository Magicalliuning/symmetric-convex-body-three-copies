"""Zero-float, orbit-compressed grid test for K = {|x_i| <= U, sum |x_i| <= L}.
Run with the Python standard library only. Output either a grid coupling or a
separating integer function. Neither a single grid nor any finite list of
positive grid results proves the universal continuum statement.
"""
from itertools import permutations, combinations_with_replacement
from collections import Counter
from math import comb, factorial, gcd
import argparse, json


def hat(r, U):
    # Coefficients (shift k, degree p, coefficient a) of a*(x-k)_+^p.
    # p=0 denotes the step function. Variable x is a magnitude >= 0.
    if r == 0:
        return ((0,0,2), (0,1,-2), (1,1,2))
    if r == U:
        return ((U-1,1,1), (U,1,-1), (U,0,-1))
    return ((r-1,1,1), (r,1,-2), (r+1,1,1))


def weights(d, U, L):
    """All orbit weights multiplied by (2d)!; integers including multiplicity."""
    fac = factorial(2*d)
    scale = {p: fac // factorial(d+p) for p in range(d+1)}
    W = {}
    for z in combinations_with_replacement(range(U+1),d):
        if sum(max(0, r-1) for r in z) >= L:
            continue
        coeff = {(0,0): 1}
        for r in z:
            out = Counter()
            for (t,j), v in coeff.items():
                if not v:
                    continue
                for k,p,a in hat(r, U):
                    if t+k < L:
                        out[t+k,j+p] += v*a
            coeff = out
        w = sum(v * (L-k)**(d+p) * scale[p] for (k,p), v in coeff.items())
        mult = factorial(d)
        for count in Counter(z).values():
            mult //= factorial(count)
        mult *= 2**(d-z.count(0))
        assert w > 0
        W[z] = mult*w
    v = sum((-1)**j * comb(d,j)*max(L-j*U,0)**d for j in range(d+1))
    assert sum(W.values()) == 2**d * scale[0]*v
    g = gcd(*W.values())
    return list(W), [v//g for v in W.values()]


def edges(orbit,d,U,L):
    """Quotient hypergraph of all zero-sum triples in the positive support.
    At each dimension one of the three magnitudes must equal the sum of the
    other two. Row permutations are removed only after a whole prefix.
    """
    one = sorted({p for a in range(U+1) for b in range(a,U+1-a)
                  for p in permutations((a,b,a+b))})
    prev = {((),(),())}
    for _ in range(d):
        ext = {}
        out = set()
        for triple in prev:
            for row in triple:
                if row not in ext:
                    b = sum(max(0,x-1) for x in row)
                    ext[row] = [tuple(sorted(row+(r,))) if b+max(0,r-1)<L else None
                                for r in range(U+1)]
            a, b, c = map(ext.get, triple)
            for i,j,k in one:
                if a[i] is not None and b[j] is not None and c[k] is not None:
                    out.add(tuple(sorted((a[i],b[j],c[k]))))
        prev = out
    ids = {z:i for i,z in enumerate(orbit)}
    E = sorted(tuple(ids[z] for z in triple) for triple in prev)
    visited = set(E)
    assert all((0,i,i) in visited for i in range(len(orbit)))
    return [e for e in E if e[0] != 0]

def packing(W, E, max_pivots):
    """Allow singleton slacks and pack nonzero triples with integral pivots.
    Row i is weighted by W[i+1].  A is determinant times the inverse basis
    with the last column already applied to W.  The objective coefficient
    is 1 per triple and 0 per slack.  Every pivot below is fraction free.
    """
    n = len(W)-1
    A = [[int(i==j) for j in range(n)]+[W[i+1]] for i in range(n)]
    D = 1
    cols = [(i,) for i in range(n)] + [tuple(j-1 for j in e) for e in E]
    B = list(range(n))
    target = sum(W)-3*W[0]
    visited = set()
    bland = False
    for it in range(max_pivots+1):
        if tuple(B) in visited:
            bland = True
        visited.add(tuple(B))
        active = [A[i] for i,bi in enumerate(B) if bi>=n]
        y = [sum(v) for v in zip(*active)] if active else [0]*(n+1)
        if 3*y[-1] >= target*D:
            flow = {}
            for i,k in enumerate(B):
                t = A[i][-1]
                if t and k>=n:
                    flow[E[k-n]] = 6*t
                elif t:
                    flow[0,k+1,k+1] = 3*t
            excess = 3*y[-1]-target*D
            if excess:
                flow[0,0,0] = excess
            # Multiplying by 6D gives incidence vector 6D W.
            return it, flow, None
        if bland:
            ent = next((i for i,p in enumerate(y[:-1]) if p<0),None)
            if ent is None:
                ent = next((i for i,(a,b,c) in enumerate(cols[n:],n)
                            if y[a]+y[b]+y[c]<D),None)
        else:
            score, ent = 0,None
            for i,p in enumerate(y[:-1]):
                if -p > score:
                    score, ent = -p,i
            for i,(a,b,c) in enumerate(cols[n:],n):
                gain = D-y[a]-y[b]-y[c]
                if gain>score:
                    score,ent = gain,i
        if ent is None:
            return it,None,[2*D]+[3*v-D for v in y[:-1]]
        col = cols[ent]
        P = [sum(row[z] for z in col) for row in A]
        r = None
        for i,p in enumerate(P):
            if p<=0:
                continue
            if r is None:
                r=i
            else:
                cmp = A[i][-1]*P[r]-A[r][-1]*p
                if cmp < 0 or (cmp==0 and B[i]<B[r]):
                    r=i
        assert r is not None
        pr = P[r]
        pivot = A[r]
        for i,p in enumerate(P):
            if i != r:
                if p:
                    A[i] = [(pr*x-p*z)//D for x,z in zip(A[i],pivot)]
                elif pr!=D:
                    A[i] = [(pr*x)//D for x in A[i]]
        B[r] = ent
        D = pr
    raise RuntimeError("pivot bound reached")


def solve(d, U, L, limit):
    assert d>=1 and U>=1 and 1<=L<=d*U
    O,W = weights(d,U,L)
    E = edges(O,d,U,L)
    it, flow, h = packing(W,E,limit)
    ans = dict(d=d,U=U,L=L,orbits=[list(z) for z in O],weights=W,nonzero_edges=len(E))
    if flow is not None:
        g = gcd(*flow.values())
        incidence = [0]*len(W)
        for e,t in flow.items():
            assert t>0 and (e in E or (e[0]==0 and e[1]==e[2]))
            for i in e:
                incidence[i] += t
        assert all(incidence[i]*W[0] == incidence[0]*w for i,w in enumerate(W))
        ans['flow'] = [list(e)+[t//g] for e,t in sorted(flow.items())]
        result = "feasible "+str(len(flow))
    else:
        assert all(h[a]+h[b]+h[c]>=0 for a,b,c in E)
        assert all(h[0]+2*u>=0 for u in h)
        assert sum(w*u for w,u in zip(W,h))<0
        ans['separator'] = h
        result = "INFEASIBLE"
    print(d,U,L,len(O),len(E),it,result,flush=True)
    return ans


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('bodies',nargs='+',help='d,U,L or d,U,low-high')
    ap.add_argument('--out',required=True)
    ap.add_argument('--max-pivots',type=int,default=10000)
    args=ap.parse_args()
    print("d U L orbits edges pivots result flow_size")
    with open(args.out,'x',encoding='utf8') as f:
        for b in args.bodies:
            ds,us,ls=b.split(',')
            rng=list(map(int,ls.split('-')))
            for L in range(rng[0],rng[-1]+1):
                result=solve(int(ds),int(us),L,args.max_pivots)
                print(json.dumps(result,separators=(',',':')),file=f,flush=True)
                if 'separator' in result:
                    return

if __name__=='__main__':
    main()
