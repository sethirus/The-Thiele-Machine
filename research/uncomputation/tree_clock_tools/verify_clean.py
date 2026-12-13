import sys
fn,h,S=sys.argv[1],int(sys.argv[2]),int(sys.argv[3])   # S = clean room; reach play file at room S-1
m=[x if x!='+*' else '+' for x in open(fn).read().split()]
assert m[-1]=='+'; Q=m[:-1]
def sim(seq,room,start=()):
    held=set(start); peak=len(held)
    for mv in seq:
        s,v=mv[0],mv[1:]
        if len(v)<h: assert v+'L' in held and v+'R' in held, mv
        if s=='+': assert v not in held and len(held)<room, mv; held.add(v)
        else: assert v in held; held.remove(v)
        peak=max(peak,len(held))
    return held,peak
held,pk=sim(Q,S-1)
while len(held)<S-1:
    i=max(k for k,x in enumerate(Q) if x[0]=='-'); Q=Q[:i]+Q[i+1:]; held,pk=sim(Q,S-1)
rev=[('-' if x[0]=='+' else '+')+x[1:] for x in reversed(Q)]
play=Q+['+']+rev
held,pk=sim(play,S)
N=2**(h+1)-1
print("height",h,"room",S,"moves",len(play),"4N-1-2S",4*N-1-2*S,"final",sorted(held),"peak",pk)
