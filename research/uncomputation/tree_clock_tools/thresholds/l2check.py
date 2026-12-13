# Check (L2): Liu's merge of canonical forms is below (in the lattice-path order) every interleaving.
import random, sys, itertools
import os; sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
from liu import canon, liu_merge
def below(x,y):
    n,m=len(x),len(y); R=[[False]*m for _ in range(n)]
    for i in range(n):
        for j in range(m):
            if x[i]>y[j]: continue
            if i==0 and j==0: R[i][j]=True; continue
            R[i][j]=(i>0 and R[i-1][j]) or (j>0 and R[i][j-1]) or (i>0 and j>0 and R[i-1][j-1])
    return R[n-1][m-1]
def interleavings(x,y):
    n,m=len(x)-1,len(y)-1
    for c in itertools.combinations(range(n+m),n):
        i=j=0; out=[x[0]+y[0]]; cs=set(c)
        for t in range(n+m):
            if t in cs: i+=1
            else: j+=1
            out.append(x[i]+y[j])
        yield out
random.seed(int(sys.argv[1]) if len(sys.argv)>1 else 1)
bad=0; T=int(sys.argv[2]) if len(sys.argv)>2 else 400
for t in range(T):
    def rs():
        L=random.randint(1,6); xs=[0]
        for _ in range(L): xs.append(max(0,xs[-1]+random.choice([-2,-1,1,1,2,3])))
        return xs
    x,y=rs(),rs()
    L=liu_merge(canon(x),canon(y))
    for I in interleavings(x,y):
        if not below(L,I): bad+=1; print("FAIL",x,y,L,I); break
    if bad: break
print("checked",T,"pairs; failures",bad)
