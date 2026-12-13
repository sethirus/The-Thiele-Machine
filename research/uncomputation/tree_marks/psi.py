# Proved lower bound: X_e(h,S) >= Psi_e(h,S) = min over paid sets P (|P|<=e) of sum_{u in P+root} (|K(u)|-S)^+
import functools
from load import *
def psi_table(h,S,E):
    INF=10**9
    # level k: dict (m,d) -> min sum
    L={(0,1):0}
    for k in range(1,h):
        new={}
        for (m1,d1),s1 in L.items():
            for (m2,d2),s2 in L.items():
                m=m1+m2
                if m>E: continue
                # v not in P
                key=(m,1+d1+d2); v=s1+s2
                if new.get(key,INF)>v: new[key]=v
                # v in P
                if m+1<=E:
                    key=(m+1,1); v=s1+s2+max(0,1+d1+d2-S)
                    if new.get(key,INF)>v: new[key]=v
        L=new
    res=[INF]*(E+1)
    for (m1,d1),s1 in L.items():
        for (m2,d2),s2 in L.items():
            m=m1+m2
            if m>E: continue
            v=s1+s2+max(0,1+d1+d2-S)
            res[m]=min(res[m],v)
    for e in range(1,E+1): res[e]=min(res[e],res[e-1])
    return res
if __name__=='__main__':
    D=load()
    tight=0;tot=0;bad=0
    for (h,S) in sorted(D):
        rows=D[(h,S)]; N=2**(h+1)-1
        if not rows: continue
        E=max(rows)
        ps=psi_table(h,S,E)
        line=[]
        for e in sorted(rows):
            c=rows[e]['clean']
            if c>=INF: line.append('-'); continue
            X=(c-(2*N-1))//2; tot+=1
            if X<ps[e]: bad+=1
            if X==ps[e]: tight+=1
            line.append(f'{X}{"*" if X==ps[e] else "("+str(ps[e])+")"}')
        print(h,S,' '.join(line))
    print('tot',tot,'tight',tight,'violations',bad)
