# Canonical boards (up to the subtree swaps) of a height-K tree with 1..m pennies, as comma-separated paths with prefix P.
# usage: python3 gentargets.py K m [P]   e.g. gentargets.py 5 4 L  (boards of the left subtree of a height-6 tree)
# canonical boards of T_K with 1..m pennies, written as paths (prefix p), one per line
import itertools, sys
K=int(sys.argv[1]); m=int(sys.argv[2]); pre=sys.argv[3] if len(sys.argv)>3 else ""
nodes=[]
def rec(h,p):
    nodes.append(p)
    if h: rec(h-1,p+"L"); rec(h-1,p+"R")
rec(K,"")
def canon(S,h,p):
    if h==0: return (p in S,)
    a=canon(S,h-1,p+"L"); b=canon(S,h-1,p+"R")
    return (p in S,)+tuple(sorted([a,b]))
seen={}
for k in range(1,m+1):
    for c in itertools.combinations(nodes,k):
        key=canon(set(c),K,"")
        if key not in seen: seen[key]=c
for c in seen.values():
    print(",".join((pre+x) if (pre+x) else "*" for x in c))
