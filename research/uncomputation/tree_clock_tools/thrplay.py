# Build explicit recompute-free reach plays from the Liu-merge model and verify them by simulation.
import itertools, sys
H=int(sys.argv[1]); CAP=int(sys.argv[2])
def levels(moves):
    L=[0]
    for m in moves: L.append(L[-1]+(1 if m[0]=='+' else -1))
    return L
def segs_idx(xs):
    # canonical hill-valley with indices of valleys
    n=len(xs); out=[]; i=0
    while True:
        m=max(xs[i:]); ih=max(k for k in range(i,n) if xs[k]==m)
        v=min(xs[ih:]); iv=max(k for k in range(ih,n) if xs[k]==v)
        out.append((m,v,iv)); i=iv
        if iv==n-1: break
    return out
def merge(m1,m2):
    x1,x2=levels(m1),levels(m2); s1,s2=segs_idx(x1),segs_idx(x2)
    i=j=0; p1=p2=0; out=[]
    while i<len(s1) or j<len(s2):
        if j>=len(s2) or (i<len(s1) and s1[i][0]-s1[i][1]>=s2[j][0]-s2[j][1]):
            out+=m1[p1:s1[i][2]]; p1=s1[i][2]; i+=1
        else:
            out+=m2[p2:s2[j][2]]; p2=s2[j][2]; j+=1
    out+=m1[p1:]+m2[p2:]
    return out
def pts(moves):
    return [p for s in segs_idx(levels(moves)) for p in s[:2]]
def below(P,Q):
    x,y=[0]+P,[0]+Q; n,m=len(x),len(y)
    R=[[False]*m for _ in range(n)]
    for i in range(n):
        for j in range(m):
            if x[i]>y[j]: continue
            if i==0 and j==0: R[i][j]=True; continue
            R[i][j]=(i>0 and R[i-1][j]) or (j>0 and R[i][j-1]) or (i>0 and j>0 and R[i-1][j-1])
    return R[n-1][m-1]
def prune(S):
    # S: list of (moves_before_parent, shed_moves_after_parent) ; key profile = pts(moves), residual
    items=[(pts(a),len([1 for m in a if m[0]=='+'])-len([1 for m in a if m[0]=='-'])-len(b),a,b) for a,b in S]
    items.sort(key=lambda t:(max(t[0]),len(t[0])))
    keep=[]
    for it in items:
        if any(k[1]<=it[1] and below(k[0],it[0]) for k in keep): continue
        keep=[k for k in keep if not (it[1]<=k[1] and below(it[0],k[0]))]+[it]
    return [(k[2],k[3]) for k in keep]
def pre(p,moves): return [m[0]+p+m[1:] for m in moves]
# F play: (moves incl. own shedding, []) ; X play: (moves up to own placement, shed moves after parent placed)
F={0:[(['+'],[])]}; X={0:[(['+'],['-'])]}
for k in range(1,H+1):
    ch=[('F',a,b) for a,b in F[k-1]]+[('X',a,b) for a,b in X[k-1]]
    nf=[]; nx=[]
    for c1,c2 in itertools.product(ch,ch):
        m=merge(pre('L',c1[1]),pre('R',c2[1]))
        if max(levels(m))+1>CAP: continue
        shed=pre('L',c1[2])+pre('R',c2[2])
        nf.append((m+['+']+shed,[])); nx.append((m+['+'],['-']+shed))
    F[k]=prune(nf); X[k]=prune(nx)
    print(k,len(F[k]),len(X[k]),flush=True)
# reach at height H+1 from two F children
best=None
for (a1,_),(a2,_) in itertools.product(F[H],F[H]):
    m=merge(pre('L',a1),pre('R',a2))+['+']
    pk=max(levels(m))
    if best is None or pk<best[0]: best=(pk,m)
pk,m=best
# simulate on height H+1
h=H+1; nodes=[]
def allnodes(p,d):
    nodes.append(p)
    if d<h: allnodes(p+'L',d+1); allnodes(p+'R',d+1)
allnodes('',0); N=len(nodes)
held=set(); placed=set(); peak=0
for mv in m:
    s,v=mv[0],mv[1:]
    if len(v)<h: assert v+'L' in held and v+'R' in held, mv
    if s=='+':
        assert v not in held and v not in placed; held.add(v); placed.add(v)
    else:
        assert v in held; held.remove(v)
    peak=max(peak,len(held))
assert m[-1]=='+' and placed==set(nodes)
print("height",h,"N",N,"peak",peak,"moves",len(m),"2N-peak",2*N-peak,"final",len(held))
open(f'rfplay_h{h}.txt','w').write(' '.join(x if x!='+' else '+*' for x in m)+'\n')
