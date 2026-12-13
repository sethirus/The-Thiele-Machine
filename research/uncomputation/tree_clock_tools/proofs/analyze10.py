import sys
rows=[]
for l in open(sys.argv[1]):
    if l.startswith(('k=','room')): print(l.strip()); continue
    p=l.split(); rows.append((int(p[-2]),int(p[-1]),' '.join(p[:-2])))
print("|W6|",len(rows),"min d9",min(r[0] for r in rows),"min d10",min(r[1] for r in rows))
G=min(r[0]+r[1] for r in rows); print("G = M(6,10,9,9) =",G)
for r in sorted(rows,key=lambda r:r[0]+r[1])[:5]: print("  ",r)
print("C(7,11) = C(6,11) + 1001 + 1 + G =", "C(6,11) +",1002+G, "; with C(6,11)<=787: <=",787+1002+G)
print("N1 at k=6 sufficient check (crude): 797 + 1001 - 787 =",797+1001-787,">= G:",797+1001-787>=G)
