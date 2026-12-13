def pareto(ts):
    ts=sorted(set(ts)); out=[]
    for t in ts:
        if not any(all(o[i]<=t[i] for i in range(len(t))) for o in out): out.append(t)
    return out
def run(H,PK=200):
    # tuples (m,g,f,pk)
    L=[(0,1,1,1),(0,1,0,1)]
    for k in range(1,H+1):
        new=[]
        for (m1,g1,f1,p1) in L:
            for (m2,g2,f2,p2) in L:
                pk=min(max(p1,g1+p2,g1+g2+1),max(p2,g2+p1,g1+g2+1))
                if pk>PK: continue
                if k<H:
                    new.append((m1+m2,1+g1+g2,f1+f2,pk))      # free-lifted
                    new.append((m1+m2+1,1+f1+f2,f1+f2,pk))    # paid
                    new.append((m1+m2,1+f1+f2,f1+f2+1,pk))    # final
                else:
                    new.append((m1+m2,0,0,pk))
        L=pareto(new)
    best={}
    for m,g,f,p in L: best[p]=min(best.get(p,999),m)
    return best
for H in range(2,8):
    b=run(H)
    N=2**(H+1)-1
    out=[]
    for S in range(H+2,min(N,40)+1):
        m=min([v for p,v in b.items() if p<=S] or [None])
        out.append((S,m))
        if m==0: break
    print(H,out)
