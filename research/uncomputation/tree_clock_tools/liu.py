import random, functools
def canon(xs):
    # xs: levels list starting at 0 (x0=0 included). returns list of (H,V)
    n=len(xs); segs=[]; i=0
    while True:
        # hill: max over xs[i:], last occurrence
        m=max(xs[i:]); ih=max(k for k in range(i,n) if xs[k]==m)
        v=min(xs[ih:]); iv=max(k for k in range(ih,n) if xs[k]==v)
        segs.append((m,v)); i=iv
        if iv==n-1: break
    return segs
def liu_merge(A,B):
    # A,B lists of (H,V); return merged level sequence of significant points
    i=j=0; va=vb=0; out=[0]
    while i<len(A) or j<len(B):
        if j>=len(B) or (i<len(A) and A[i][0]-A[i][1] >= B[j][0]-B[j][1]):
            out+= [A[i][0]+vb, A[i][1]+vb]; va=A[i][1]; i+=1
        else:
            out+= [B[j][0]+va, B[j][1]+va]; vb=B[j][1]; j+=1
    return out
def exact_peak(xs,ys):
    n,m=len(xs),len(ys)
    INF=10**9
    D=[[INF]*m for _ in range(n)]
    for i in range(n):
        for j in range(m):
            c=xs[i]+ys[j]
            if i==0 and j==0: D[i][j]=c; continue
            best=INF
            if i>0: best=min(best,D[i-1][j])
            if j>0: best=min(best,D[i][j-1])
            D[i][j]=max(c,best)
    return D[n-1][m-1]
if __name__=='__main__':
    random.seed(1)
    for t in range(3000):
        def rs():
            L=random.randint(1,8); xs=[0]
            for _ in range(L): xs.append(max(0,xs[-1]+random.choice([-2,-1,1,2,3])))
            return xs
        xs,ys=rs(),rs()
        p=max(liu_merge(canon(xs),canon(ys)))
        q=exact_peak(xs,ys)
        if p!=q: print("MISMATCH",xs,ys,p,q); break
    else: print("liu ok")
