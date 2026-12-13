from psi import psi_table
exec(open('testclean.py').read().split("H=[int(x)")[0])
h=5;N=63
for S in range(8,34):
    E=10
    ps=psi_table(h,S,E)
    out=[]
    for e in range(0,E+1):
        if e==0:
            cr=None
        else:
            cr=INF; miss=False
            for e1 in range(e):
                a=Cv(4,S,e1); b=Mv(4,S-1,S-1,S-2,e-1-e1)
                if a is None or b is None: miss=True; break
                cr=min(cr,a+b+2)
            if miss: cr=None
        lo=2*N-1+2*ps[e]
        act=None
        if (h,S) in D and e in D[(h,S)]: act=D[(h,S)][e]['clean']
        tag=''
        if cr is not None and cr==lo: tag='='
        out.append(f'{e}:[{lo},{cr if cr is not None else "?"}]{tag}{"" if act is None else "x"+str(act)}')
        if ps[e]==0: break
    print(S,' '.join(out))
