"""Verify a continuous coupling on {|x_i|<=1, sum |x_i|<=L}.
No LP, no auxiliary tables, integers only; see SIMPLICES.md for the proof.
"""
from collections import Counter
from functools import cache
from itertools import permutations
from math import factorial, comb
import json
import sys


def require(test, msg):
    if not test:
        raise ValueError(msg)


def unique(items):
    d = dict(items)
    require(len(d)==len(items), "duplicate JSON key")
    return d


def verify(doc):
    require(type(doc) is dict and set(doc)=={'d','L','triples'},'bad schema')
    d,L=doc['d'],doc['L']
    require(type(d) is int and type(L) is int and d>0 and 1<=L<=d,'dimensions')
    N=d+1
    @cache
    def tag(rows):
        # A matrix up to permuting its d rows and N vertices.
        # First take the unordered collection of its column vectors.
        cols=[tuple((r>>j)&1 for r in rows) for j in range(N)]
        # Reorder the rows by their weights; only ties need permutation.
        by_size={}
        for i,r in enumerate(rows):
            by_size.setdefault(r.bit_count(),[]).append(i)
        orders=[()]
        for k in sorted(by_size):
            orders=[x+z for x in orders for z in permutations(by_size[k])]
        return min(tuple(sorted(sum(v[i]<<b for b,i in enumerate(p)) for v in cols))
                   for p in orders)
    count=Counter()
    for p in permutations(range(1,N)):
        # p[j-1] = increasing rank of the fractional part of prefix j.
        floor=[0,0]
        for i in range(1,d):
            floor.append(floor[-1]+int(p[i-1]>p[i]))
        if floor[d]>=L:
            continue
        rows=[0]*d
        for k in range(N):
            sums=[0]+[floor[j]+int(p[j-1]>k) for j in range(1,N)]
            require(sums[-1]<=L,'vertex outside body')
            for i in range(d):
                diff=sums[i+1]-sums[i]
                require(diff in (0,1),'invalid increment')
                rows[i]+=diff<<k
        count[tag(tuple(sorted(rows)))]+=1
    total=sum(count.values())
    require(total==sum((-1)**j*comb(d,j)*(L-j)**d for j in range(L+1)),
            'triangulation volume')
    occ=Counter()
    mass=0
    require(type(doc['triples']) is list and doc['triples'],'empty flow')
    for k,line in enumerate(doc['triples'],1):
        require(type(line) is list and len(line)==4, f'row {k} format')
        q,*triple=line
        require(type(q) is int and q>0, f'row {k} weight')
        mass+=q
        for rows in triple:
            require(type(rows) is list and len(rows)==d and
                    all(type(r) is int and 0<r<(1<<N)-1 for r in rows), f'row {k} masks')
            t=tag(tuple(sorted(rows)))
            require(t in count, f'row {k} not a cell in the decomposition up to symmetry')
            occ[t]+=q
        for i,ms in enumerate(zip(*triple),1):
            # One mask is precisely the disjoint union of the other two.
            require(any((a&b)==0 and (a|b)==c for a,b,c in permutations(ms)),
                    f'row {k} coordinate {i} has no common signs')
    require(all(occ[k]*total==3*mass*v for k,v in count.items()),'unbalanced type masses')
    print(f'd={d} L={L} cells={total} types={len(count)} triples={len(doc["triples"])} mass={mass}')


if __name__=='__main__':
    require(len(sys.argv)>1,'supply certificate file(s)')
    for name in sys.argv[1:]:
        with open(name,encoding='utf8') as f:
            verify(json.load(f,object_pairs_hook=unique))
