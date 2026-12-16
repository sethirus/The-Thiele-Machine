from load import *
D=load()
def Rk(h,S,k,e):
    if S < (h+2 if h else 1) or k < 1: return INF
    if h==0: return 1
    v=R(D,h,S,k,e)
    if v is None: raise ValueError((h,S,k,e))
    return v
tot=0;ok1=0
for (h,S) in sorted(D):
    if h<2: continue
    for e in sorted(D[(h,S)]):
        act=D[(h,S)][e]['reach']
        best=INF; best1=INF
        for e1 in range(e+1):
            for j in range(1,S):
                v=Rk(h-1,S,j,e1)+Rk(h-1,S-j,S-j-1,e-e1)+1
                best=min(best,v)
                if j==1: best1=min(best1,v)
        tot+=1; ok1+= best1==act
        if best1!=act: print(h,S,e,'act',act,'j1',best1,'any j',best)
print(tot,ok1)
