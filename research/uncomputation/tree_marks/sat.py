# single-placement clean plays model: DP over (marks, g, peak)
import itertools
def pareto(ts):
    ts=sorted(set(ts))
    out=[]
    for t in ts:
        if not any(o[0]<=t[0] and o[1]<=t[1] and o[2]<=t[2] for o in out): out.append(t)
    return out
def run(H,EMAX=200):
    L=[(0,1,1)]
    for k in range(1,H+1):
        new=[]
        for (m1,g1,p1) in L:
            for (m2,g2,p2) in L:
                if m1+m2>EMAX: continue
                pk=min(max(p1,g1+p2,g1+g2+1),max(p2,g2+p1,g1+g2+1))
                if k<H:
                    new.append((m1+m2,g1+g2+1,pk)); new.append((m1+m2+1,1,pk))
                else:
                    new.append((m1+m2,0,pk))
        L=pareto(new)
    best={}
    for m,g,p in L:
        best[m]=min(best.get(m,9999),p)
    # min peak with <= e marks
    res=[];cur=9999
    for e in range(max(best)+1):
        cur=min(cur,best.get(e,9999)); res.append(cur)
    return res
for H in range(1,8):
    r=run(H)
    # Fc(S) = least e with peak<=S
    N=2**(H+1)-1
    F={S:min(e for e,p in enumerate(r) if p<=S) for S in range(H+2,N+1)}
    print(H, 'minpeak by e:', r[:16])
    print('   Fc:', [(S,F[S]) for S in range(H+2,min(N,40)+1)])
