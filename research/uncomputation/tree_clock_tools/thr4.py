import itertools, sys
from liu import canon, liu_merge
H=int(sys.argv[1]); CAP=int(sys.argv[2])
def pts(p):
    out=[0]
    for h,v in p: out+=[h,v]
    return out
def below(P,Q):
    # can P's point sequence be scheduled always <= Q's (lattice path)
    x,y=pts(P),pts(Q); n,m=len(x),len(y)
    R=[[False]*m for _ in range(n)]
    for i in range(n):
        for j in range(m):
            if x[i]>y[j]: continue
            if i==0 and j==0: R[i][j]=True; continue
            R[i][j]=(i>0 and R[i-1][j]) or (j>0 and R[i][j-1]) or (i>0 and j>0 and R[i-1][j-1])
    return R[n-1][m-1]
def prune(S):
    S=sorted(S,key=lambda t:(max(pts(t[0])),len(t[0])))
    keep=[]
    for s in S:
        if any(k[1]<=s[1] and below(k[0],s[0]) for k in keep): continue
        keep=[k for k in keep if not (s[1]<=k[1] and below(s[0],k[0]))]+[s]
    return keep
F={0:[(((1,1),),1)]}; X={0:[(((1,1),),0)]}
for k in range(1,H+1):
    ch=[(p,p[-1][1],r) for (p,r) in F[k-1]]+[(p,p[-1][1],r) for (p,r) in X[k-1]]
    nf=set(); nx=set()
    for (p1,a1,r1),(p2,a2,r2) in itertools.combinations_with_replacement(ch,2):
        m=liu_merge(list(p1),list(p2))
        top=a1+a2+1
        if max(m+[top])>CAP: continue
        nf.add((tuple(canon(m+[top,1+r1+r2])),1+r1+r2)); nx.add((tuple(canon(m+[top])),r1+r2))
    F[k]=prune(nf); X[k]=prune(nx)
    best=min([max(max(liu_merge(list(p1),list(p2))),p1[-1][1]+p2[-1][1]+1) for (p1,_) in F[k-1] for (p2,_) in F[k-1]] or [99])
    tc=min([max(max(liu_merge(list(p1),list(p2))),p1[-1][1]+p2[-1][1])+1 for (p1,_) in F[k-1] for (p2,_) in F[k-1]] or [99]); print(k,"reach-thr",best,"clean-thr",tc,len(F[k]),len(X[k]),flush=True)
    if '-v' in sys.argv:
        for p,r in sorted(F[k],key=lambda t:max(pts(t[0]))): print("  F",pts(p))
        for p,r in sorted(X[k],key=lambda t:max(pts(t[0]))): print("  X",pts(p),"res",r)
