# Mechanical check of the one-switch normalization on optimal reach plays.
import sys, random
from collections import deque
H=int(sys.argv[1]); S=int(sys.argv[2]); NS=int(sys.argv[3]); random.seed(1)
N=(1<<(H+1))-1; needs=[0]*N; par=[-1]*N
def br(h,r):
    if h==0: return
    l=r+1; rr=r+(1<<h); needs[r]=(1<<l)|(1<<rr); par[l]=r; par[rr]=r; br(h-1,l); br(h-1,rr)
br(H,0); half=1<<H
LM=((1<<half)-1)&~1; RM=((1<<N)-1)&~LM&~1
side=lambda n: 2 if n==0 else (0 if n<half else 1)
mask=[LM,RM]; rootof=[1,half]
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
d0=bfs([0]); goals=[b for b in d0 if b&1]; dg=bfs(goals); OPT=dg[0]
print("OPT",OPT)
def legal(moves):
    b=0
    for i,n in enumerate(moves):
        if (b&needs[n])!=needs[n]: return False
        if not (b>>n)&1 and pc(b)>=S: return False
        b^=1<<n
        if b&1 and i!=len(moves)-1: return False
    return b&1==1
def boards(moves):
    bs=[0]
    for n in moves: bs.append(bs[-1]^(1<<n))
    return bs
def sample():
    b=0; mv=[]
    while not b&1:
        cs=[(c,n) for c,n in nbrs(b) if c in dg and d0.get(c)==d0[b]+1 and d0[c]+dg[c]==OPT]
        c,n=random.choice(cs); mv.append(n); b=c
    return mv
def switches(moves):
    last=None; k=0
    for n in moves:
        s=side(n)
        if s==2: continue
        if last is not None and s!=last: k+=1
        last=s
    return k
stats={}
def normalize(mv):
    bs=boards(mv); n=len(mv)
    for X in (0,1):  # fact 0
        started=False
        for b in bs[:-1]:
            if b&mask[X]: started=True
            elif started: return "fact0-violated"
    first=0 if [m for m in mv if side(m)==0][0]==[m for m in mv if side(m)!=2][0] else 1
    Rs=1-first
    t1=next(t for t,b in enumerate(bs) if pc(b&mask[Rs])==S-1)
    if pc(bs[t1]&mask[first])!=1: return "t1-not-singleton"
    u=bs[t1]&mask[first]
    seg=mv[:t1]; mv=[m for m in seg if side(m)==first]+[m for m in seg if side(m)==Rs]+mv[t1:]
    if not legal(mv): return "illegal-after-step1"
    s=t1; A=first
    while True:
        bs=boards(mv); a=bs[s]&mask[A]; B=1-A
        assert pc(a)==1
        if a==(1<<rootof[A]):
            rest=[m for m in mv[s:] if side(m)==A]
            if rest: return "freeze-would-shorten"
            F=A; break
        # find p
        q=next(t for t in range(s+1,len(bs)) if bs[t]>>rootof[A]&1)
        ps=[t for t in range(s+1,q+1) if pc(bs[t]&mask[A])==S-1]
        if not ps: return "no-p"
        p=ps[0]
        if pc(bs[p]&mask[B])!=1: return "p-not-singleton"
        seg=mv[s:p]; mv=mv[:s]+[m for m in seg if side(m)==B]+[m for m in seg if side(m)==A]+mv[p:]
        if not legal(mv) or len(mv)!=OPT: return "swap-illegal"
        s=p; A=B
    if F==first:
        one=[m for m in mv if side(m)==F]+[m for m in mv if side(m)==1-F]+[0]
        one=[m for m in one[:-1] if m!=0]+[0]
        if not legal(one) or len(one)!=OPT or switches(one)>1: return "regroup-failed"
        return "F=first-ok u=%s"%("root" if u==(1<<rootof[first]) else "nonroot")
    return "F=second (R frozen at its root) u=%s"%("root" if u==(1<<rootof[first]) else "nonroot")
for i in range(NS):
  if 0: pass
  else:
    r=normalize(sample()); stats[r]=stats.get(r,0)+1
print(stats)
# --- general mode: random non-optimal plays with fact 0, budget OPT+DELTA
DELTA=int(sys.argv[4]) if len(sys.argv)>4 else 0
def rsample(budget):
    b=0; mv=[]
    while not b&1:
        rem=budget-len(mv)
        cs=[(c,n) for c,n in nbrs(b) if c in dg and dg[c]<=rem-1 and (not c&1 or True)]
        c,n=random.choice(cs); mv.append(n); b=c
    return mv
def fact0(mv):
    bs=boards(mv)
    for X in (0,1):
        started=False
        for b in bs[:-1]:
            if b&mask[X]: started=True
            elif started: return False
    return True
def gnormalize(mv):
    L0=len(mv); bs=boards(mv)
    first=side([m for m in mv if side(m)!=2][0]); Rs=1-first
    t1=next(t for t,b in enumerate(bs) if pc(b&mask[Rs])==S-1)
    if pc(bs[t1]&mask[first])!=1: return "t1-not-singleton"
    seg=mv[:t1]; mv=[m for m in seg if side(m)==first]+[m for m in seg if side(m)==Rs]+mv[t1:]
    if not legal(mv): return "illegal1"
    s=t1; A=first; nsw=0
    while True:
        bs=boards(mv); a=bs[s]&mask[A]; B=1-A
        if pc(a)!=1: return "not-singleton"
        if a==(1<<rootof[A]):
            mv=mv[:s]+[m for m in mv[s:] if side(m)!=A]
            if not legal(mv) or len(mv)>L0: return "freeze-illegal"
            F=A; break
        q=next(t for t in range(s+1,len(bs)) if bs[t]>>rootof[A]&1)
        ps=[t for t in range(s+1,q+1) if pc(bs[t]&mask[A])==S-1]
        if not ps: return "no-p"
        p=ps[0]
        if pc(bs[p]&mask[B])!=1: return "p-not-singleton"
        seg=mv[s:p]; mv=mv[:s]+[m for m in seg if side(m)==B]+[m for m in seg if side(m)==A]+mv[p:]
        if not legal(mv): return "swap-illegal"
        s=p; A=B; nsw+=1
    if F==first:
        one=[m for m in mv if side(m)==F]+[m for m in mv if side(m)==1-F]
        one=[m for m in one if m!=0]+[0]
        if not legal(one) or len(one)>L0 or switches(one)>1: return "regroup-failed"
        return "F=first ok, swaps=%d"%min(nsw,3)
    return "F=second, swaps=%d"%min(nsw,3)
if DELTA>0:
    st={}; tried=0
    while sum(st.values())<NS and tried<50*NS:
        tried+=1; mv=rsample(OPT+DELTA)
        if not fact0(mv): continue
        r=gnormalize(mv); st[r]=st.get(r,0)+1
    print("general DELTA",DELTA,st)
