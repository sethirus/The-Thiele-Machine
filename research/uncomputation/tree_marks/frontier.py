from load import *
import sys
D=load()
def front(rows,key):
    out=[];last=None
    for e in sorted(rows):
        v=rows[e][key]
        if v!=last and v<INF: out.append((e,v)); last=v
    return out
def fmt(fr): return ', '.join(f'{e}:{v}' for e,v in fr)
for h in sorted(set(k[0] for k in D)):
    N=2**(h+1)-1
    print(f'## h={h} N={N} (reach floor 2N-S, clean floor {2*N-1})')
    for S in sorted(s for (hh,s) in D if hh==h):
        rows=D[(h,S)]
        if not rows: continue
        emax=max(rows); r=rows[emax]
        doneR = r['reach']==2*N-S; doneC = r['clean']==2*N-1
        print(f'S={S:2d} reach[{fmt(front(rows,"reach"))}]{"" if doneR else " (incomplete)"}  clean[{fmt(front(rows,"clean"))}]{"" if doneC else " (search stopped at e=%d)"%emax}')
