from load import *
import sys
D=load()
def Rk(h,S,k,e):
    if S < (h+2 if h else 1) or k < 1: return INF
    v=R(D,h,S,k,e)
    if v is None: raise ValueError((h,S,k,e))
    return v
def split(h,S,e):
    best=INF;arg=None
    for e1 in range(e+1):
        e2=e-e1
        for j in range(1,S):
            a=Rk(h-1,S,j,e1); b=Rk(h-1,S-j,S-j-1,e2)
            if a+b+1<best: best=a+b+1; arg=(e1,e2,j)
    return best,arg
bad=0
for (h,S) in sorted(D):
    if h<2: continue
    rows=D[(h,S)]
    for e in sorted(rows):
        act=rows[e]['reach']
        p,arg=split(h,S,e)
        tag='OK' if p==act else ('LOWER?!' if p<act else 'split>')
        if tag!='OK' or '-v' in sys.argv: print(h,S,e,'act',act,'split',p,arg,tag)
