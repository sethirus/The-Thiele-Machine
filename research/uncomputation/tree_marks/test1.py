from load import *
D=load()
for (h,S) in sorted(D):
    if h<3: continue
    rows=D[(h,S)]
    if 1 not in rows: continue
    act=rows[1]['clean']
    a=C(D,h-1,S); b=R(D,h-1,S-1,S-2)
    if a is None or b is None: print(h,S,'missing'); continue
    pred=a+2*b+2
    print(h,S,'clean1',act,'pred',pred,'OK' if act==min(pred,INF) else 'DIFF', ' clean0',rows[0]['clean'])
