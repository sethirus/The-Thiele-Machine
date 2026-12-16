from psi import psi_table
from blocks import D, crossed
h=5;N=63
for S in range(8,34):
    E=10
    ps=psi_table(h,S,E)
    out=[]
    for e in range(0,E+1):
        if e==0:
            cr=None
        else:
            cr=crossed(h,S,e)
        lo=2*N-1+2*ps[e]
        act=None
        if (h,S) in D and e in D[(h,S)]: act=D[(h,S)][e]['clean']
        tag=''
        if cr is not None and cr==lo: tag='='
        out.append(f'{e}:[{lo},{cr if cr is not None else "?"}]{tag}{"" if act is None else "x"+str(act)}')
        if ps[e]==0: break
    print(S,' '.join(out))
