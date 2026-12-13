# Independent recomputation of the place-each-node-once thresholds in the "burst" model:
# kept nodes K (never lifted); every other node is placed in a burst just before its nearest kept ancestor
# and lifted right after it.  Subtree state: (canonical profile of kept-node processing, f = pending region size).
# Profiles merged by Liu's rule; Pareto pruning by the lattice-path order.
import sys, itertools
def canon(xs):
    n=len(xs); segs=[]; i=0
    while True:
        m=max(xs[i:]); ih=max(k for k in range(i,n) if xs[k]==m)
        v=min(xs[ih:]); iv=max(k for k in range(ih,n) if xs[k]==v)
        segs.append((m,v)); i=iv
        if iv==n-1: break
    return tuple(segs)
def pts(P): return [0]+[z for s in P for z in s]
def merge(A,B):
    i=j=0; va=vb=0; out=[0]
    while i<len(A) or j<len(B):
        if j>=len(B) or (i<len(A) and A[i][0]-A[i][1]>=B[j][0]-B[j][1]):
            out+=[A[i][0]+vb,A[i][1]+vb]; va=A[i][1]; i+=1
        else:
            out+=[B[j][0]+va,B[j][1]+va]; vb=B[j][1]; j+=1
    return out
def below(x,y):
    n,m=len(x),len(y); R=[[False]*m for _ in range(n)]
    for i in range(n):
        for j in range(m):
            if x[i]>y[j]: continue
            if i==0 and j==0: R[i][j]=True; continue
            R[i][j]=(i>0 and R[i-1][j]) or (j>0 and R[i][j-1]) or (i>0 and j>0 and R[i-1][j-1])
    return R[n-1][m-1]
def prune(items,cap):
    items=[it for it in items if max(pts(it[0]))<=cap]
    items=sorted(set(items),key=lambda t:(max(pts(t[0])),t[1],len(t[0])))
    keep=[]
    for s in items:
        if any(k[1]<=s[1] and below(pts(k[0]),pts(s[0])) for k in keep): continue
        keep=[k for k in keep if not (s[1]<=k[1] and below(pts(s[0]),pts(k[0])))]+[s]
    return keep
H=int(sys.argv[1]); CAP=int(sys.argv[2])
EMPTY=((0,0),)   # profile of a subtree with no kept node: flat 0
# leaf: kept -> profile 0,1,1 f=0 ; region -> profile flat, f=1
S={0:prune([(((1,1),),0),(EMPTY,1)],CAP)}
for k in range(1,H+1):
    res=[]
    for (p1,f1),(p2,f2) in itertools.combinations_with_replacement(S[k-1],2):
        m=merge(p1,p2); end=m[-1]
        res.append((canon(m+[end+f1+f2+1,end+1]),0))   # node kept: burst its region, place, lift region
        res.append((canon(m),f1+f2+1))                # node in region of a kept ancestor
    # thresholds for height k: root kept, children regions burst at root (they stay: final board)
    reach=min(max(max(merge(p1,p2)),merge(p1,p2)[-1]+f1+f2+1) for (p1,f1) in S[k-1] for (p2,f2) in S[k-1])
    S[k]=prune(res,CAP)
    clean=1+min(max(max(merge(p1,p2)),merge(p1,p2)[-1]+f1+f2) for (p1,f1) in S[k-1] for (p2,f2) in S[k-1])
    print(k,"reach-thr",reach,"clean-thr",clean,"states",len(S[k]),flush=True)
