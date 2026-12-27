"""Guarded driver for the reviewed solver and verifier.

    python3 -I -B grid_driver.py verify grid13.jsonl orbits_extra.jsonl
    python3 -I -B grid_driver.py make --out fresh.jsonl 5,2,1-10

Preserves the original source files and rejects disabled assertions, duplicate
keys, non-integer numbers, missing fields and malformed certificates. The
original independent verifier redoes the integrations and triple realizations.
"""
import json
from math import gcd
from pathlib import Path
import runpy
import sys

if not __debug__:
    raise SystemExit('Refusing to run with disabled assertions (-O or -OO)')

ROOT = Path(__file__).resolve().parent


def invalid_number(s):
    raise ValueError('non-integer value in certificate')


def unique_keys(pairs):
    ans = {}
    for k,v in pairs:
        if k in ans:
            raise ValueError('duplicate JSON field')
        ans[k] = v
    return ans


def require(b, message):
    if not b:
        raise ValueError(message)


def validate(doc):
    require(type(doc) is dict,'case must be an object')
    fields = {'d','U','L','orbits','weights','nonzero_edges'}
    require(set(doc) in (fields | {'flow'},fields | {'separator'}), 'unexpected schema')
    d,U,L = (doc[k] for k in ('d','U','L'))
    require(all(type(i) is int and i>0 for i in (d,U,L)) and L<=d*U, 'invalid d, U or L')
    require(type(doc['nonzero_edges']) is int and doc['nonzero_edges']>=0, 'bad edge count')
    O=doc['orbits']
    require(type(O) is list and len(O)>0, 'missing orbit data')
    for i,o in enumerate(O):
        require(type(o) is list and len(o)==d and all(type(x) is int and 0<=x<=U for x in o)
                and sorted(o)==o and (not i or O[i-1]<o), f'bad orbit at index {i}')
    W=doc['weights']
    require(type(W) is list and len(W)==len(O) and all(type(w) is int and w>0 for w in W)
            and gcd(*W)==1, 'weights must be positive, integral, primitive and complete')
    if 'flow' in doc:
        rows = doc['flow']
        require(type(rows) is list and len(rows)>0,'empty flow')
        seen=set()
        for i,e in enumerate(rows):
            require(type(e) is list and len(e)==4 and all(type(x) is int for x in e)
                    and 0<=e[0]<=e[1]<=e[2]<len(O) and e[3]>0, f'bad flow at row {i}')
            key=tuple(e[:3])
            require(key not in seen, f'duplicate triple at row {i}')
            seen.add(key)
    else:
        H=doc['separator']
        require(type(H) is list and len(H)==len(O) and all(type(t) is int for t in H),
                'incomplete or invalid separator')
    return d,U,L


def verify(files):
    check=runpy.run_path(str(ROOT/'verify_orbit.py'))['check']
    require(files,'no data files supplied')
    seen=set()
    rows=obstructions=0
    for file in files:
        with open(file,encoding='utf8') as f:
            line_no=0
            for line_no,line in enumerate(f,1):
                try:
                    doc=json.loads(line,object_pairs_hook=unique_keys,parse_float=invalid_number,
                                   parse_constant=invalid_number)
                    key=validate(doc)
                    require(key not in seen, 'duplicate body')
                    seen.add(key)
                    kind,n=check(doc)
                    rows+=n
                    obstructions+=int(kind=='obstruction')
                except AssertionError as e:
                    tb=e.__traceback__
                    while tb.tb_next:
                        tb=tb.tb_next
                    raise ValueError(f'{file}:{line_no} failed exact check in '
                                     f'verify_orbit.py line {tb.tb_lineno}') from e
                except (ValueError,TypeError,KeyError,IndexError) as e:
                    raise ValueError(f'{file}:{line_no} {e}') from e
            require(line_no>0, f'{file} contains no data')
    print('cases',len(seen),'flow rows',rows,'obstructions',obstructions)


def main():
    if len(sys.argv)<3 or sys.argv[1] not in ('make','verify'):
        raise SystemExit('use make --out NEWFILE d,U,L ... or verify FILE ...')
    if sys.argv[1]=='make':
        del sys.argv[1]
        require('--out' in sys.argv and sys.argv.index('--out')+1<len(sys.argv),
                'supply the output path as --out NEWFILE')
        dest=sys.argv[sys.argv.index('--out')+1]
        require(sys.argv.count('--out')==1 and not any(x.startswith('--out=') for x in sys.argv),
                'ambiguous output path')
        runpy.run_path(str(ROOT/'orbit_grid.py'),run_name='__main__')
        verify([dest])
    else:
        verify(sys.argv[2:])

if __name__=='__main__':
    main()
