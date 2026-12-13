import sys
exec(open('testclean.py').read().split("H=[int(x)")[0])
def crossed(h,S,e):
    k=h-1; best=INF
    for e1 in range(e):
        a=Cv(k,S,e1); b=Mv(k,S-1,S-1,S-2,e-1-e1)
        if b is None: return None
        best=min(best,a+b+2)
    return best
for (h,S) in sorted(D):
    if h<3: continue
    for e in sorted(D[(h,S)]):
        if e==0: continue
        act=D[(h,S)][e]['clean']; c=crossed(h,S,e)
        print(h,S,e,act,c,'OK' if c==act else 'DIFF') if (c!=act or h==6) else None
