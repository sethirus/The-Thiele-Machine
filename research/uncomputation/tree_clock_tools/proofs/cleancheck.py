# Mechanical check of the clean (freezing) reduction on sampled optimal clean plays.
import sys, random
from collections import deque
H=int(sys.argv[1]); S=int(sys.argv[2]); NS=int(sys.argv[3]); random.seed(2)
N=(1<<(H+1))-1; needs=[0]*N
def br(h,r):
    if h==0: return
    l=r+1; rr=r+(1<<h); needs[r]=(1<<l)|(1<<rr); br(h-1,l); br(h-1,rr)
br(H,0); half=1<<H
LM=((1<<half)-1)&~1; RM=((1<<N)-1)&~LM&~1; mask=[LM,RM]; rootof=[1,half]
side=lambda n: 2 if n==0 else (0 if n<half else 1)
pc=lambda b: bin(b).count('1')
def nbrs(b):
    full=pc(b)>=S
    for n in range(N):
        if (b&needs[n])!=needs[n]: continue
        if full and not (b>>n)&1: continue
        yield b^(1<<n), n
def bfs(starts):
    d={s:0 for s in starts}; q=deque(starts)
    while q:
        b=q.popleft()
        for c,n in nbrs(b):
            if c not in d: d[c]=d[b]+1; q.append(c)
    return d
d0=bfs([0]); dg=bfs([1]); OPT=dg[0]; print("OPT",OPT)
def legal(moves,room,start=0,end=None):
    b=start
    for n in moves:
        if (b&needs[n])!=needs[n]: return False
        if not (b>>n)&1 and pc(b)>=room: return False
        b^=1<<n
    return end is None or b==end
def boards(mv,start=0):
    bs=[start]
    for n in mv: bs.append(bs[-1]^(1<<n))
    return bs
def sample():
    b=0; mv=[]
    while b!=1:
        cs=[(c,n) for c,n in nbrs(b) if c in dg and d0.get(c)==d0[b]+1 and d0[c]+dg[c]==OPT]
        c,n=random.choice(cs); mv.append(n); b=c
    return mv
def switches(mv):
    last=None;k=0
    for n in mv:
        s=side(n)
        if s==2: continue
        if last is not None and s!=last: k+=1
        last=s
    return k
def fact0(mv):
    bs=boards(mv)
    for X in (0,1):
        st=False
        for b in bs:
            if b&mask[X]: st=True
            elif st: return False
    return True
def norm_p2r(mv,room):  # returns (Yfirst, list Y-concat, X-concat, deleted E_Y) or error
    bs=boards(mv); first=side(mv[0]); Rs=1-first
    t1=next(t for t,b in enumerate(bs) if pc(b&mask[Rs])==room-1)
    if pc(bs[t1]&mask[first])!=1: return "t1"
    seg=mv[:t1]; mv=[m for m in seg if side(m)==first]+[m for m in seg if side(m)==Rs]+mv[t1:]
    s=t1; A=first
    while True:
        bs=boards(mv); a=bs[s]&mask[A]; B=1-A
        if a==(1<<rootof[A]):
            EY=[m for m in mv[s:] if side(m)==A]; kept=mv[:s]+[m for m in mv[s:] if side(m)!=A]
            return (A,[m for m in kept if side(m)==A],[m for m in kept if side(m)==B],EY)
        q=next(t for t in range(s+1,len(bs)) if bs[t]>>rootof[A]&1)
        ps=[t for t in range(s+1,q+1) if pc(bs[t]&mask[A])==room-1]
        if not ps: return "no-p"
        p=ps[0]
        if pc(bs[p]&mask[B])!=1: return "p-not-single"
        seg=mv[s:p]; mv=mv[:s]+[m for m in seg if side(m)==B]+[m for m in seg if side(m)==A]+mv[p:]
        if not legal(mv,room): return "swap-illegal"
        s=p; A=B
st={}
for i in range(NS):
    mv=sample(); roots=[i for i,m in enumerate(mv) if m==0]
    if len(roots)!=1: st["multi-root"]=st.get("multi-root",0)+1; continue
    T=roots[0]; P1=mv[:T]; P2r=mv[T+1:][::-1]
    if not (fact0(P1) and fact0(P2r)): st["fact0"]=st.get("fact0",0)+1; continue
    r=norm_p2r(P2r,S-1)
    if isinstance(r,str): st[r]=st.get(r,0)+1; continue
    Y,Yc,Xc,EY=r; X=1-Y
    P1Y=[m for m in P1 if side(m)==Y]; P1X=[m for m in P1 if side(m)==X]
    bs=boards(P1); xmax=max(pc(b&mask[X]) for b in bs)
    tag="P1 first=%s"%("Y" if side(P1[0])==Y else "X")
    if xmax>=S: st["BAD "+tag]=st.get("BAD "+tag,0)+1; continue
    newP1=P1Y+EY[::-1]+P1X; newP2r=Yc+Xc
    Q=newP1+[0]+newP2r[::-1]
    ok=legal(Q,S,0,1) and len(Q)==OPT and switches(Q)<=2
    key=tag+(" ok" if ok else " FAIL")+" |EY|>0" *(len(EY)>0)
    st[key]=st.get(key,0)+1
print(st)
