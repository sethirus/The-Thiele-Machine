# Proved lower bound for reach: Y_e(h,S) >= PsiR = min over (P,F), |P|<=e, |K(r) u F|<=S of
#   sum_{u in P u F, u != r} (1 + |K(u)\{u}\F| - S)^+
from load import *
def psir(h,S,E):
    BIG=10**9
    # leaf: free (d=1,f=0,s=0) or final (d=0,f=1,s=0) [term for leaf u in F: (1+0-S)^+=0]
    L={(0,1,0):0,(0,0,1):0}
    for k in range(1,h):
        new={}
        items=list(L.items())
        for (m1,d1,f1),s1 in items:
            for (m2,d2,f2),s2 in items:
                m=m1+m2
                if m>E: continue
                f=f1+f2
                if f>S: continue
                inner=d1+d2  # |K(u)\{u}\F|
                cand=[((m,1+inner,f),s1+s2)]                      # free-lifted
                if m+1<=E: cand.append(((m+1,1,f),s1+s2+max(0,1+inner-S)))  # paid
                if f+1<=S: cand.append(((m,0,f+1),s1+s2+max(0,1+inner-S)))  # final
                for key,v in cand:
                    if new.get(key,BIG)>v: new[key]=v
        # prune dominated (m,d,f) with larger s: keep all (small)
        L=new
    res=[BIG]*(E+1)
    items=list(L.items())
    for (m1,d1,f1),s1 in items:
        for (m2,d2,f2),s2 in items:
            m=m1+m2
            if m>E: continue
            if 1+d1+d2+f1+f2>S: continue
            res[m]=min(res[m],s1+s2)
    for e in range(1,E+1): res[e]=min(res[e],res[e-1])
    return res
if __name__=='__main__':
    D=load(); tot=tight=bad=0
    for (h,S) in sorted(D):
        rows=D[(h,S)]; N=2**(h+1)-1; E=max(rows)
        if S>=2**(h+1)-1: continue
        ps=psir(h,S,E); line=[]
        for e in sorted(rows):
            r=rows[e]['reach']
            if r>=INF: line.append('-'); continue
            Y=(r-(2*N-S))//2; tot+=1
            if Y<ps[e]: bad+=1
            if Y==ps[e]: tight+=1
            line.append(f'{Y}{"*" if Y==ps[e] else "("+str(ps[e])+")"}')
        if any(c!='0*' for c in line): print(h,S,' '.join(line))
    print('tot',tot,'tight',tight,'violations',bad)
