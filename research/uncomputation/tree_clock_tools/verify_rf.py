import sys
h=int(sys.argv[2]); S=int(sys.argv[3])
m=open(sys.argv[1]).read().split()
m=[x if x!='+*' else '+' for x in m]
# skip latest lifts while final < S
def sim(m):
    held=set(); placed=set(); peak=0
    for mv in m:
        s,v=mv[0],mv[1:]
        if len(v)<h: assert v+'L' in held and v+'R' in held, mv
        if s=='+': assert v not in placed; held.add(v); placed.add(v)
        else: assert v in held; held.remove(v)
        peak=max(peak,len(held))
    return peak,len(held),len(placed)
peak,fin,np_=sim(m)
while fin<S:
    i=max(k for k,x in enumerate(m) if x[0]=='-'); m=m[:i]+m[i+1:]
    peak,fin,np_=sim(m)
print("height",h,"N",np_,"peak",peak,"final",fin,"moves",len(m),"2N-S",2*np_-S, "root last", m[-1]=='+')
