import re,glob
INF=10**9
def load(dirn='out4'):
    D={}
    for f in glob.glob(f'{dirn}/h*_S*.txt'):
        m=re.search(r'h(\d+)_S(\d+)',f); h,S=int(m.group(1)),int(m.group(2))
        rows={}
        for line in open(f):
            m=re.match(r'e=(\d+) reach=(\S+) clean=(\S+)',line)
            if m:
                e=int(m.group(1)); rows.setdefault(e,{})
                rows[e]['reach']=INF if m.group(2)=='-' else int(m.group(2))
                rows[e]['clean']=INF if m.group(3)=='-' else int(m.group(3))
            m=re.match(r'\s+reachk e=(\d+):(.*)',line)
            if m:
                e=int(m.group(1)); rows[e]['rk']=[INF]+[INF if x=='-' else int(x) for x in m.group(2).split()]
        D[(h,S)]=rows
    return D
def get(D,h,S,e,key,k=None):
    """value with <= e marks; rows stop when floor reached -> extend with last row"""
    if (h,S) not in D: return None
    rows=D[(h,S)]
    if not rows: return None
    emax=max(rows)
    r=rows[min(e,emax)]
    # Only extend a measured minimum if it already meets the counting
    # floor for this particular endpoint (including a smaller load cap).
    if e > emax:
        size = (2 << h) - 1
        room = 1 if key == 'clean' else k if key == 'rk' else S
        value = r['rk'][k] if key == 'rk' else r[key]
        if value != 2*size-room:
            return None
    if key=='rk': return r['rk'][k] if 'rk' in r else None
    return r[key]
def C(D,h,S,e=0):
    N=2**(h+1)-1
    if h==0: return 1 if S>=1 else INF
    if S>=N: return 2*N-1 if e>=0 else None
    return get(D,h,S,e,'clean')
def R(D,h,S,k,e=0):
    N=2**(h+1)-1
    if h==0: return 1 if S>=1 and k>=1 else INF
    if S>=N:
        # all fits
        return 2*N-min(k,S,N) if k>=1 else INF
    return get(D,h,S,e,'rk',min(k,S))
