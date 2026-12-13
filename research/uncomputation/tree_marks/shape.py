from load import *
D=load()
viol=[];par=[]
for (h,S),rows in sorted(D.items()):
    for key in ['reach','clean']:
        vals=[rows[e][key] for e in sorted(rows)]
        fin=[v for v in vals if v<INF]
        d=[fin[i]-fin[i+1] for i in range(len(fin)-1)]
        if any(d[i+1]>d[i] for i in range(len(d)-1)): viol.append((h,S,key))
        if key=='reach':
            if any((v-S)%2 for v in fin): par.append((h,S,fin))
        if any(x%2 for x in d): par.append(('odd marginal',h,S,key,fin))
print('convexity violations:',sorted(set(v for v in viol if len(v)==3)))
print('parity exceptions:',par)
